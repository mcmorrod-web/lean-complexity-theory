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
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Yao's Weak-to-Strong One-Way Function Amplification (`[PROVED]`, `[OPEN]`)

This file formalizes Andrew Chi-Chih Yao's (1982) classic hardness amplification theorem
for one-way functions against uniform probabilistic polynomial-time Turing machines
(`Turing.TM2ComputableInPolyTime`): every weak one-way function `f` (whose inversion failure
probability is at least `1 / n^c`) can be amplified into a strong one-way function `g`
(whose inversion success probability is strictly below `1 / n^k` for every `k` and all
sufficiently large `n`).

## Construction and Proof Architecture

1. **Direct-Product Construction (`YaoOWF`)**:
   - Given `f : List Bool → List Bool` and hardness exponent `c : ℕ`, define block length
     `ℓ = ℓOf c n` (the largest `ℓ` with `2 * ℓ^(c + 2) ≤ n`) and repetition count
     `t = 2 * ℓ^(c + 1)`.
   - The amplified function `gFn f c x` partitions the prefix of `x` into `t` independent
     `ℓ`-bit blocks `x₁, …, x_t`, outputs unary `1^n 0`, followed by self-delimiting
     encodings `encBits (f x_j)` for `0 ≤ j < t`, followed by the unused suffix `x.drop (t * ℓ)`.
   - Unambiguous block recovery (`gFn_eq_implies_blocks_eq`): any preimage `x'` with
     `gFn f c x' = gFn f c x` satisfies `x'.length = x.length` and
     `f (block ℓ j x') = f (block ℓ j x)` for every `j < t`.

2. **Uniform Probabilistic Security Reduction (`YaoOWF.yao_security`)**:
   - Given any uniform probabilistic polynomial-time inverter `(A, coinsA)` for `gFn f c`
     and exponent `k : ℕ`, construct the explicit uniform inverter `invertFn f c A coinsA k`
     that iterates over input lengths `n ∈ [blockCap c ℓ, blockCap c (ℓ + 1))`, block
     positions `j < t`, and `sTrials c k ℓ` random embedding trials.
   - Using an exact finite-counting good/bad input partition and rational Bernoulli bounds,
     if `A` inverts `gFn f c` with probability at least `1 / n^k`, then `invertFn` fails to
     invert `f` with probability strictly less than `1 / ℓ^c`, contradicting weak one-wayness.

3. **Structured Multi-Stack Compiler to `FinTM2` (`YaoSProg`, `SProgLib`, `YaoGPoly`, `YaoInvPoly`)**:
   - Compiles structured multi-stack programs (`SProg`) with subroutine calls to two oracle
     `FinTM2` machines into a single concrete `Turing.FinTM2` with explicit polynomial step bounds.
   - Proves `gFn_polyTime` (polynomial-time computability of `gFn f c` from `f`) and
     `invertFn_polyTime` (polynomial-time computability of `invertFn f c A coinsA k` from `f`
     and `A`).
   - Combines both to establish `yao_weak_to_strong_owf : ∀ f c, IsWeakOWF f c → ∃ g, IsStrongOWF g`.

## Epistemic Status and Scope

- **`[PROVED]`**: Yao's weak-to-strong one-way function amplification theorem
  (`yao_weak_to_strong_owf`), the polynomial-time compilation of both `gFn` and `invertFn`
  in Mathlib's `TM2ComputableInPolyTime` model, the full finite-probability security
  reduction (`yao_security`), and concrete evaluation witnesses for `gFn`.
- **`[OPEN]`**: The existence of any weak (or strong) one-way function remains a major open
  problem in complexity theory and cryptography; it implies `P ≠ NP` only conditionally.
  Nothing in this file assumes or proves that one-way functions exist.

## References

- Andrew Chi-Chih Yao. *Theory and Applications of Trapdoor Functions*. In Proceedings of
  the 23rd Annual IEEE Symposium on Foundations of Computer Science (FOCS), pages 80–91, 1982.
- Oded Goldreich. *Foundations of Cryptography, Volume 1: Basic Tools*. Cambridge University
  Press, 2001 (Section 2.3: Weak One-Way Functions).
-/

@[expose] public section

namespace ComplexityTheory.YaoOWFAmplification

/-- Encoding of an inverter input `(n, y, r) : ℕ × List Bool × List Bool` as a tape over
`Option Bool`: unary security parameter `1^n`, delimiter `none`, target image `y`,
delimiter `none`, and random coin string `r`. -/
def enc (p : ℕ × List Bool × List Bool) : List (Option Bool) :=
  List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some

/-- A function `f : List Bool → List Bool` is a **weak one-way function** with inverse-polynomial
hardness exponent `c : ℕ` if `f` is computable in deterministic polynomial time and every
uniform probabilistic polynomial-time inverter `(invert, coins)` fails to invert `f(x)` on a
uniform `n`-bit input `x` with probability at least `1 / n^c` for all sufficiently large `n`. -/
def IsWeakOWF (f : List Bool → List Bool) (c : ℕ) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
  ∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime enc id invert) →
    ∃ N : ℕ, ∀ n ≥ N,
      1 / (n : ℚ) ^ c ≤
        ((Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
          let y := f (List.ofFn z.1)
          f (invert (n, y, List.ofFn z.2)) ≠ y).card : ℚ) / (2 : ℚ) ^ (n + coins.eval n)

/-- A function `g : List Bool → List Bool` is a **strong one-way function** if `g` is computable
in deterministic polynomial time and every uniform probabilistic polynomial-time inverter
`(invert, coins)` succeeds in inverting `g(x)` on a uniform `n`-bit input `x` with probability
strictly less than `1 / n^k` for every exponent `k` and all sufficiently large `n`. -/
def IsStrongOWF (g : List Bool → List Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime id id g) ∧
  ∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime enc id invert) →
    ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      ((Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
        let y := g (List.ofFn z.1)
        g (invert (n, y, List.ofFn z.2)) = y).card : ℚ) / (2 : ℚ) ^ (n + coins.eval n) <
        1 / (n : ℚ) ^ k

namespace YaoOWF

open Turing StateTransition

/-! ## Section 1: Parameters, `encBits`, `gFn`, and Preimage Extraction -/

def tOf (c ℓ : ℕ) : ℕ := 2 * ℓ ^ (c + 1)

def blockCap (c ℓ : ℕ) : ℕ := ℓ * tOf c ℓ

lemma blockCap_eq (c ℓ : ℕ) : blockCap c ℓ = 2 * ℓ ^ (c + 2) := by
  unfold blockCap tOf
  ring

lemma blockCap_zero (c : ℕ) : blockCap c 0 = 0 := by
  simp [blockCap, tOf]

lemma blockCap_mono (c : ℕ) {a b : ℕ} (h : a ≤ b) : blockCap c a ≤ blockCap c b := by
  rw [blockCap_eq, blockCap_eq]
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h (c + 2))

lemma blockCap_strictMono (c : ℕ) {a b : ℕ} (h : a < b) : blockCap c a < blockCap c b := by
  rw [blockCap_eq, blockCap_eq]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by omega)) (by omega)

lemma le_blockCap (c ℓ : ℕ) : ℓ ≤ blockCap c ℓ := by
  cases ℓ with
  | zero => simp [blockCap_zero]
  | succ m =>
      rw [blockCap_eq]
      have h1 : m + 1 ≤ (m + 1) ^ (c + 2) := by
        calc m + 1 = (m + 1) ^ 1 := (pow_one _).symm
          _ ≤ (m + 1) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega

def ℓOfAux (c n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if blockCap c (k + 1) ≤ n then k + 1 else ℓOfAux c n k

def ℓOf (c n : ℕ) : ℕ := ℓOfAux c n n

lemma blockCap_ℓOfAux_le (c n : ℕ) : ∀ k, blockCap c (ℓOfAux c n k) ≤ n
  | 0 => by simp [ℓOfAux, blockCap_zero]
  | k + 1 => by
      simp only [ℓOfAux]
      split_ifs with h
      · exact h
      · exact blockCap_ℓOfAux_le c n k

lemma le_ℓOfAux_of_blockCap_le (c n : ℕ) :
    ∀ k j, j ≤ k → blockCap c j ≤ n → j ≤ ℓOfAux c n k
  | 0, j, hjk, _ => by omega
  | k + 1, j, hjk, hcap => by
      simp only [ℓOfAux]
      split_ifs with h
      · exact hjk
      · have hne : j ≠ k + 1 := by
          intro heq
          subst heq
          exact h hcap
        exact le_ℓOfAux_of_blockCap_le c n k j (by omega) hcap

lemma blockCap_ℓOf_le (c n : ℕ) : blockCap c (ℓOf c n) ≤ n :=
  blockCap_ℓOfAux_le c n n

lemma le_ℓOf_of_blockCap_le (c n j : ℕ) (h : blockCap c j ≤ n) : j ≤ ℓOf c n :=
  le_ℓOfAux_of_blockCap_le c n n j (le_trans (le_blockCap c j) h) h

lemma lt_blockCap_ℓOf_succ (c n : ℕ) : n < blockCap c (ℓOf c n + 1) := by
  by_contra h
  push Not at h
  have := le_ℓOf_of_blockCap_le c n (ℓOf c n + 1) h
  omega

lemma ℓOf_eq_of_bounds (c n ℓ : ℕ) (hlo : blockCap c ℓ ≤ n) (hhi : n < blockCap c (ℓ + 1)) :
    ℓOf c n = ℓ := by
  have h1 : ℓ ≤ ℓOf c n := le_ℓOf_of_blockCap_le c n ℓ hlo
  have h2 : ℓOf c n < ℓ + 1 := by
    by_contra h
    push Not at h
    have := blockCap_mono c h
    have := blockCap_ℓOf_le c n
    omega
  omega

def encBits (s : List Bool) : List Bool :=
  s.flatMap (fun b => [true, b]) ++ [false, false]

lemma encBits_nil : encBits [] = [false, false] := rfl

lemma encBits_cons (b : Bool) (s : List Bool) :
    encBits (b :: s) = true :: b :: encBits s := rfl

lemma encBits_prefix_inj :
    ∀ u v r₁ r₂ : List Bool,
      encBits u ++ r₁ = encBits v ++ r₂ → u = v ∧ r₁ = r₂
  | [], [], r₁, r₂, h => by
      simp [encBits_nil] at h
      exact ⟨rfl, h⟩
  | [], b :: v, r₁, r₂, h => by
      simp [encBits_nil, encBits_cons] at h
  | b :: u, [], r₁, r₂, h => by
      simp [encBits_nil, encBits_cons] at h
  | b₁ :: u, b₂ :: v, r₁, r₂, h => by
      simp only [encBits_cons, List.cons_append, List.cons.injEq] at h
      rcases h with ⟨_, rfl, hrest⟩
      rcases encBits_prefix_inj u v r₁ r₂ hrest with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

lemma flatMap_encBits_inj :
    ∀ (L₁ L₂ : List (List Bool)) (r₁ r₂ : List Bool),
      L₁.length = L₂.length →
      L₁.flatMap encBits ++ r₁ = L₂.flatMap encBits ++ r₂ →
      L₁ = L₂ ∧ r₁ = r₂
  | [], [], r₁, r₂, _, h => by
      simp at h
      exact ⟨rfl, h⟩
  | a :: L₁, b :: L₂, r₁, r₂, hlen, h => by
      simp only [List.flatMap_cons, List.append_assoc] at h
      rcases encBits_prefix_inj a b (L₁.flatMap encBits ++ r₁) (L₂.flatMap encBits ++ r₂) h with
        ⟨rfl, hrest⟩
      rcases flatMap_encBits_inj L₁ L₂ r₁ r₂ (by simpa using hlen) hrest with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

lemma replicate_true_false_inj :
    ∀ (n₁ n₂ : ℕ) (r₁ r₂ : List Bool),
      List.replicate n₁ true ++ false :: r₁ = List.replicate n₂ true ++ false :: r₂ →
      n₁ = n₂ ∧ r₁ = r₂
  | 0, 0, r₁, r₂, h => by simpa using h
  | 0, n₂ + 1, r₁, r₂, h => by simp [List.replicate_succ] at h
  | n₁ + 1, 0, r₁, r₂, h => by simp [List.replicate_succ] at h
  | n₁ + 1, n₂ + 1, r₁, r₂, h => by
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
      rcases replicate_true_false_inj n₁ n₂ r₁ r₂ h.2 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

def block (ℓ j : ℕ) (x : List Bool) : List Bool :=
  (x.drop (j * ℓ)).take ℓ

def gFn (f : List Bool → List Bool) (c : ℕ) (x : List Bool) : List Bool :=
  let n := x.length
  let ℓ := ℓOf c n
  if ℓ = 0 then []
  else
    let t := tOf c ℓ
    List.replicate n true ++ [false] ++
      (List.range t).flatMap (fun j => encBits (f (block ℓ j x))) ++
      x.drop (t * ℓ)

lemma gFn_eq_implies_blocks_eq (f : List Bool → List Bool) (c : ℕ)
    {x x' : List Bool} (hℓ : 0 < ℓOf c x.length) (heq : gFn f c x' = gFn f c x) :
    x'.length = x.length ∧
      ∀ j < tOf c (ℓOf c x.length),
        f (block (ℓOf c x.length) j x') = f (block (ℓOf c x.length) j x) := by
  unfold gFn at heq
  have hℓne : ℓOf c x.length ≠ 0 := Nat.ne_of_gt hℓ
  simp only [hℓne, ↓reduceIte] at heq
  have hℓ'ne : ℓOf c x'.length ≠ 0 := by
    intro h0
    simp only [h0, ↓reduceIte] at heq
    have : (List.replicate x.length true ++ [false] ++
        (List.range (tOf c (ℓOf c x.length))).flatMap
          (fun j => encBits (f (block (ℓOf c x.length) j x))) ++
        x.drop (tOf c (ℓOf c x.length) * ℓOf c x.length)).length = 0 := by
      rw [← heq]; simp
    simp at this
  simp only [hℓ'ne, ↓reduceIte] at heq
  have hpref :
      List.replicate x'.length true ++ false ::
        ((List.range (tOf c (ℓOf c x'.length))).flatMap
            (fun j => encBits (f (block (ℓOf c x'.length) j x'))) ++
          x'.drop (tOf c (ℓOf c x'.length) * ℓOf c x'.length)) =
      List.replicate x.length true ++ false ::
        ((List.range (tOf c (ℓOf c x.length))).flatMap
            (fun j => encBits (f (block (ℓOf c x.length) j x))) ++
          x.drop (tOf c (ℓOf c x.length) * ℓOf c x.length)) := by
    simpa [List.append_assoc] using heq
  rcases replicate_true_false_inj _ _ _ _ hpref with ⟨hlen, hbody⟩
  refine ⟨hlen, ?_⟩
  rw [hlen] at hbody
  set ℓ := ℓOf c x.length
  set t := tOf c ℓ
  have hL :
      ((List.range t).map (fun j => f (block ℓ j x'))).flatMap encBits ++
        x'.drop (t * ℓ) =
      ((List.range t).map (fun j => f (block ℓ j x))).flatMap encBits ++
        x.drop (t * ℓ) := by
    simpa [List.flatMap_map] using hbody
  rcases flatMap_encBits_inj _ _ _ _ (by simp) hL with ⟨hmaps, _⟩
  intro j hj
  have hget := congrArg (fun L => L[j]?) hmaps
  simpa [hj] using hget

/-! ## Section 2: Rational Bernoulli & Exponential-Beats-Polynomial Lemmas -/

lemma one_add_inv_pow_ge_two (M : ℕ) (hM : 0 < M) :
    (2 : ℚ) ≤ (1 + 1 / (M : ℚ)) ^ M := by
  have haux : ∀ k : ℕ, 1 + (k : ℚ) / (M : ℚ) ≤ (1 + 1 / (M : ℚ)) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ]
        have hpos : (0 : ℚ) ≤ 1 + 1 / (M : ℚ) := by positivity
        have hmul : (1 + (k : ℚ) / (M : ℚ)) * (1 + 1 / (M : ℚ)) ≤
            (1 + 1 / (M : ℚ)) ^ k * (1 + 1 / (M : ℚ)) :=
          mul_le_mul_of_nonneg_right ih hpos
        have hkm : (0 : ℚ) ≤ (k : ℚ) / (M : ℚ) * (1 / (M : ℚ)) := by positivity
        push_cast
        linarith [show (1 + (k : ℚ) / (M : ℚ)) * (1 + 1 / (M : ℚ)) =
          1 + ((k : ℚ) + 1) / (M : ℚ) + (k : ℚ) / (M : ℚ) * (1 / (M : ℚ)) by ring]
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have h := haux M
  rw [div_self hM0] at h
  linarith

lemma one_sub_inv_pow_le_half (M : ℕ) (hM : 0 < M) :
    (1 - 1 / (M : ℚ)) ^ M ≤ 1 / 2 := by
  have hM1 : (1 : ℚ) ≤ M := by exact_mod_cast hM
  have hnonneg : (0 : ℚ) ≤ 1 - 1 / (M : ℚ) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hM1
  have hprod : (1 - 1 / (M : ℚ)) * (1 + 1 / (M : ℚ)) ≤ 1 := by
    have hsq : (0 : ℚ) ≤ (1 / (M : ℚ)) ^ 2 := sq_nonneg _
    nlinarith
  have hpow : ((1 - 1 / (M : ℚ)) * (1 + 1 / (M : ℚ))) ^ M ≤ 1 := by
    calc ((1 - 1 / (M : ℚ)) * (1 + 1 / (M : ℚ))) ^ M
        ≤ 1 ^ M := pow_le_pow_left₀ (by positivity) hprod M
      _ = 1 := one_pow M
  rw [mul_pow] at hpow
  have h2 := one_add_inv_pow_ge_two M hM
  have h2mul : (1 - 1 / (M : ℚ)) ^ M * 2 ≤ (1 - 1 / (M : ℚ)) ^ M * (1 + 1 / (M : ℚ)) ^ M :=
    mul_le_mul_of_nonneg_left h2 (pow_nonneg hnonneg M)
  linarith

lemma one_sub_inv_pow_mul_le_half_pow (M ℓ : ℕ) (hM : 0 < M) :
    (1 - 1 / (M : ℚ)) ^ (M * ℓ) ≤ (1 / 2 : ℚ) ^ ℓ := by
  rw [pow_mul]
  have hM1 : (1 : ℚ) ≤ M := by exact_mod_cast hM
  have hnonneg : (0 : ℚ) ≤ 1 - 1 / (M : ℚ) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hM1
  exact pow_le_pow_left₀ (pow_nonneg hnonneg M) (one_sub_inv_pow_le_half M hM) ℓ

lemma succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      omega

lemma exists_pow_lt_two_pow (d : ℕ) : ∃ L : ℕ, ∀ ℓ ≥ L, (ℓ + 1) ^ d < 2 ^ ℓ := by
  refine ⟨(d + 1) * ((d + 1) ^ d + 1), fun ℓ hℓ => ?_⟩
  set q := ℓ / (d + 1)
  have hq_ge : (d + 1) ^ d + 1 ≤ q := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    linarith
  have hℓ_le : ℓ + 1 ≤ (d + 1) * (q + 1) := by
    have hdiv : (d + 1) * q + ℓ % (d + 1) = ℓ := Nat.div_add_mod ℓ (d + 1)
    have hmod : ℓ % (d + 1) < d + 1 := Nat.mod_lt ℓ (by omega)
    nlinarith
  have hq_mul : (d + 1) * q ≤ ℓ := Nat.mul_div_le ℓ (d + 1)
  calc (ℓ + 1) ^ d
      ≤ ((d + 1) * (q + 1)) ^ d := Nat.pow_le_pow_left hℓ_le d
    _ = (d + 1) ^ d * (q + 1) ^ d := Nat.mul_pow _ _ _
    _ < (q + 1) * (q + 1) ^ d := by
        exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    _ = (q + 1) ^ (d + 1) := by rw [pow_succ']
    _ ≤ (2 ^ q) ^ (d + 1) := Nat.pow_le_pow_left (succ_le_two_pow q) (d + 1)
    _ = 2 ^ (q * (d + 1)) := by rw [← pow_mul]
    _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) (by linarith)

lemma exists_const_mul_pow_lt_two_pow (C D : ℕ) :
    ∃ L : ℕ, ∀ ℓ ≥ L, C * (ℓ + 1) ^ D < 2 ^ ℓ := by
  obtain ⟨L0, hL0⟩ := exists_pow_lt_two_pow (C + D)
  refine ⟨max L0 1, fun ℓ hℓ => ?_⟩
  have hℓ1 : 1 ≤ ℓ := le_trans (le_max_right _ _) hℓ
  have hℓ0 : L0 ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have hC : C ≤ (ℓ + 1) ^ C := by
    calc C ≤ C + 1 := Nat.le_succ C
      _ ≤ 2 ^ C := succ_le_two_pow C
      _ ≤ (ℓ + 1) ^ C := Nat.pow_le_pow_left (by omega) C
  calc C * (ℓ + 1) ^ D
      ≤ (ℓ + 1) ^ C * (ℓ + 1) ^ D := Nat.mul_le_mul_right _ hC
    _ = (ℓ + 1) ^ (C + D) := (pow_add _ _ _).symm
    _ < 2 ^ ℓ := hL0 ℓ hℓ0

/-! ## Section 3: Exact Functional Definition of `invertFn` and `coinsFPoly` -/

def nMax (c ℓ : ℕ) : ℕ := blockCap c (ℓ + 1)

def mTrials (c k ℓ : ℕ) : ℕ := 2 * tOf c ℓ * (nMax c ℓ) ^ k

def sTrials (c k ℓ : ℕ) : ℕ := mTrials c k ℓ * ℓ

noncomputable def tPoly (c : ℕ) : Polynomial ℕ := Polynomial.C 2 * Polynomial.X ^ (c + 1)

noncomputable def blockCapPoly (c : ℕ) : Polynomial ℕ := Polynomial.X * tPoly c

noncomputable def nMaxPoly (c : ℕ) : Polynomial ℕ := (blockCapPoly c).comp (Polynomial.X + 1)

noncomputable def mTrialsPoly (c k : ℕ) : Polynomial ℕ :=
  Polynomial.C 2 * tPoly c * (nMaxPoly c) ^ k

noncomputable def sTrialsPoly (c k : ℕ) : Polynomial ℕ := mTrialsPoly c k * Polynomial.X

noncomputable def trialBitsPoly (c : ℕ) (coinsA : Polynomial ℕ) : Polynomial ℕ :=
  nMaxPoly c + coinsA.comp (nMaxPoly c)

noncomputable def coinsFPoly (c k : ℕ) (coinsA : Polynomial ℕ) : Polynomial ℕ :=
  tPoly c * sTrialsPoly c k * trialBitsPoly c coinsA

lemma eval_tPoly (c ℓ : ℕ) : (tPoly c).eval ℓ = tOf c ℓ := by
  simp [tPoly, tOf]

lemma eval_blockCapPoly (c ℓ : ℕ) : (blockCapPoly c).eval ℓ = blockCap c ℓ := by
  simp [blockCapPoly, blockCap, eval_tPoly]

lemma eval_nMaxPoly (c ℓ : ℕ) : (nMaxPoly c).eval ℓ = nMax c ℓ := by
  simp [nMaxPoly, nMax, Polynomial.eval_comp, eval_blockCapPoly]

lemma eval_mTrialsPoly (c k ℓ : ℕ) : (mTrialsPoly c k).eval ℓ = mTrials c k ℓ := by
  simp [mTrialsPoly, mTrials, eval_tPoly, eval_nMaxPoly]

lemma eval_sTrialsPoly (c k ℓ : ℕ) : (sTrialsPoly c k).eval ℓ = sTrials c k ℓ := by
  simp [sTrialsPoly, sTrials, eval_mTrialsPoly]

lemma eval_coinsFPoly (c k : ℕ) (coinsA : Polynomial ℕ) (ℓ : ℕ) :
    (coinsFPoly c k coinsA).eval ℓ =
      tOf c ℓ * sTrials c k ℓ * (nMax c ℓ + coinsA.eval (nMax c ℓ)) := by
  simp [coinsFPoly, trialBitsPoly, Polynomial.eval_comp,
    eval_tPoly, eval_sTrialsPoly, eval_nMaxPoly]

lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [Polynomial.eval_add]
      exact Nat.add_le_add ihp ihq
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

def trialQuery (f : List Bool → List Bool) (ℓ t n d j : ℕ) (y rCur : List Bool) : List Bool :=
  List.replicate n true ++ [false] ++
    (List.range t).flatMap (fun m => encBits (if m = j then y else f (block ℓ m rCur))) ++
    (rCur.drop (t * ℓ)).take d

def runTrialsS (f : List Bool → List Bool) (A : ℕ × List Bool × List Bool → List Bool)
    (ℓ t n d cA j : ℕ) (y : List Bool) :
    ℕ → List Bool → List Bool → List Bool × List Bool
  | 0, rCur, best => (rCur, best)
  | s + 1, rCur, best =>
      let Y := trialQuery f ℓ t n d j y rCur
      let rA := (rCur.drop (t * ℓ + d)).take cA
      let cand := block ℓ j (A (n, Y, rA))
      let best' := if f cand == y then cand else best
      runTrialsS f A ℓ t n d cA j y s (rCur.drop (t * ℓ + d + cA)) best'

def runTrialsJ (f : List Bool → List Bool) (A : ℕ × List Bool × List Bool → List Bool)
    (ℓ t n d cA S : ℕ) (y : List Bool) :
    ℕ → ℕ → List Bool → List Bool → List Bool × List Bool
  | 0, _, rCur, best => (rCur, best)
  | rem + 1, j, rCur, best =>
      let (rCur', best') := runTrialsS f A ℓ t n d cA j y S rCur best
      runTrialsJ f A ℓ t n d cA S y rem (j + 1) rCur' best'

def runTrialsN (f : List Bool → List Bool) (A : ℕ × List Bool × List Bool → List Bool)
    (coinsA : Polynomial ℕ) (ℓ t nLo S : ℕ) (y r : List Bool) :
    ℕ → ℕ → List Bool → List Bool
  | 0, _, best => best
  | rem + 1, d, best =>
      let n := nLo + d
      let cA := coinsA.eval n
      let (_, best') := runTrialsJ f A ℓ t n d cA S y t 0 r best
      runTrialsN f A coinsA ℓ t nLo S y r rem (d + 1) best'

def invertFn (f : List Bool → List Bool) (c : ℕ)
    (A : ℕ × List Bool × List Bool → List Bool) (coinsA : Polynomial ℕ) (k : ℕ)
    (p : ℕ × List Bool × List Bool) : List Bool :=
  let ℓ := p.1
  let y := p.2.1
  let r := p.2.2
  if ℓ = 0 then []
  else
    let t := tOf c ℓ
    let nLo := blockCap c ℓ
    let nHi := blockCap c (ℓ + 1)
    let S := sTrials c k ℓ
    runTrialsN f A coinsA ℓ t nLo S y r (nHi - nLo) 0 []

lemma runTrialsS_preserves_valid (f : List Bool → List Bool)
    (A : ℕ × List Bool × List Bool → List Bool) (ℓ t n d cA j : ℕ) (y : List Bool) :
    ∀ s rCur best, f best = y → f (runTrialsS f A ℓ t n d cA j y s rCur best).2 = y
  | 0, _, best, h => h
  | s + 1, rCur, best, h => by
      simp only [runTrialsS]
      apply runTrialsS_preserves_valid
      split_ifs with hc
      · exact beq_iff_eq.mp hc
      · exact h

lemma runTrialsS_fst (f : List Bool → List Bool)
    (A : ℕ × List Bool × List Bool → List Bool) (ℓ t n d cA j : ℕ) (y : List Bool) :
    ∀ s rCur best,
      (runTrialsS f A ℓ t n d cA j y s rCur best).1 = rCur.drop (s * (t * ℓ + d + cA))
  | 0, rCur, best => by simp [runTrialsS]
  | s + 1, rCur, best => by
      simp only [runTrialsS]
      rw [runTrialsS_fst, List.drop_drop]
      congr 1
      ring

lemma runTrialsS_succeeds_of_step (f : List Bool → List Bool)
    (A : ℕ × List Bool × List Bool → List Bool) (ℓ t n d cA j : ℕ) (y : List Bool) :
    ∀ s sIdx rCur best,
      sIdx < s →
      (let rSlice := rCur.drop (sIdx * (t * ℓ + d + cA))
       let Y := trialQuery f ℓ t n d j y rSlice
       let rA := (rSlice.drop (t * ℓ + d)).take cA
       f (block ℓ j (A (n, Y, rA))) = y) →
      f (runTrialsS f A ℓ t n d cA j y s rCur best).2 = y
  | 0, _, _, _, hs, _ => by omega
  | s + 1, 0, rCur, best, _, hok => by
      simp only [Nat.zero_mul, List.drop_zero] at hok
      simp only [runTrialsS]
      apply runTrialsS_preserves_valid
      simp [hok]
  | s + 1, sIdx + 1, rCur, best, hs, hok => by
      simp only [runTrialsS]
      apply runTrialsS_succeeds_of_step f A ℓ t n d cA j y s sIdx _ _ (by omega)
      simpa only [List.drop_drop, Nat.succ_mul, Nat.add_comm] using hok

lemma runTrialsJ_preserves_valid (f : List Bool → List Bool)
    (A : ℕ × List Bool × List Bool → List Bool) (ℓ t n d cA S : ℕ) (y : List Bool) :
    ∀ rem j rCur best, f best = y → f (runTrialsJ f A ℓ t n d cA S y rem j rCur best).2 = y
  | 0, _, _, best, h => h
  | rem + 1, j, rCur, best, h => by
      simp only [runTrialsJ]
      exact runTrialsJ_preserves_valid f A ℓ t n d cA S y rem (j + 1) _ _
        (runTrialsS_preserves_valid f A ℓ t n d cA j y S rCur best h)

lemma runTrialsJ_succeeds_of_step (f : List Bool → List Bool)
    (A : ℕ × List Bool × List Bool → List Bool) (ℓ t n d cA S : ℕ) (y : List Bool) :
    ∀ rem j0 jOff sIdx rCur best,
      jOff < rem → sIdx < S →
      (let rSlice := rCur.drop ((jOff * S + sIdx) * (t * ℓ + d + cA))
       let Y := trialQuery f ℓ t n d (j0 + jOff) y rSlice
       let rA := (rSlice.drop (t * ℓ + d)).take cA
       f (block ℓ (j0 + jOff) (A (n, Y, rA))) = y) →
      f (runTrialsJ f A ℓ t n d cA S y rem j0 rCur best).2 = y
  | 0, _, _, _, _, _, hj, _, _ => by omega
  | rem + 1, j0, 0, sIdx, rCur, best, _, hs, hok => by
      simp only [Nat.add_zero, Nat.zero_mul, Nat.zero_add] at hok
      simp only [runTrialsJ]
      apply runTrialsJ_preserves_valid
      exact runTrialsS_succeeds_of_step f A ℓ t n d cA j0 y S sIdx rCur best hs hok
  | rem + 1, j0, jOff + 1, sIdx, rCur, best, hj, hs, hok => by
      simp only [runTrialsJ]
      have hfst := runTrialsS_fst f A ℓ t n d cA j0 y S rCur best
      rw [hfst]
      have hidx : j0 + (jOff + 1) = (j0 + 1) + jOff := by omega
      rw [hidx] at hok
      apply runTrialsJ_succeeds_of_step f A ℓ t n d cA S y rem (j0 + 1) jOff sIdx _ _
        (by omega) hs
      rw [List.drop_drop]
      have hmul : S * (t * ℓ + d + cA) + (jOff * S + sIdx) * (t * ℓ + d + cA) =
          ((jOff + 1) * S + sIdx) * (t * ℓ + d + cA) := by ring
      simpa only [hmul] using hok

lemma runTrialsN_preserves_valid (f : List Bool → List Bool)
    (A : ℕ × List Bool × List Bool → List Bool) (coinsA : Polynomial ℕ)
    (ℓ t nLo S : ℕ) (y r : List Bool) :
    ∀ rem d best, f best = y → f (runTrialsN f A coinsA ℓ t nLo S y r rem d best) = y
  | 0, _, best, h => h
  | rem + 1, d, best, h => by
      simp only [runTrialsN]
      exact runTrialsN_preserves_valid f A coinsA ℓ t nLo S y r rem (d + 1) _
        (runTrialsJ_preserves_valid f A ℓ t (nLo + d) d (coinsA.eval (nLo + d)) S y t 0 r best h)

lemma runTrialsN_succeeds_of_step (f : List Bool → List Bool)
    (A : ℕ × List Bool × List Bool → List Bool) (coinsA : Polynomial ℕ)
    (ℓ t nLo S : ℕ) (y r : List Bool) :
    ∀ rem d0 dOff j sIdx best,
      dOff < rem → j < t → sIdx < S →
      (let d := d0 + dOff
       let n := nLo + d
       let cA := coinsA.eval n
       let rSlice := r.drop ((j * S + sIdx) * (t * ℓ + d + cA))
       let Y := trialQuery f ℓ t n d j y rSlice
       let rA := (rSlice.drop (t * ℓ + d)).take cA
       f (block ℓ j (A (n, Y, rA))) = y) →
      f (runTrialsN f A coinsA ℓ t nLo S y r rem d0 best) = y
  | 0, _, _, _, _, _, hd, _, _, _ => by omega
  | rem + 1, d0, 0, j, sIdx, best, _, hj, hs, hok => by
      simp only [Nat.add_zero] at hok
      simp only [runTrialsN]
      apply runTrialsN_preserves_valid
      have h := runTrialsJ_succeeds_of_step f A ℓ t (nLo + d0) d0 (coinsA.eval (nLo + d0)) S y
        t 0 j sIdx r best hj hs
      simp only [Nat.zero_add] at h
      exact h hok
  | rem + 1, d0, dOff + 1, j, sIdx, best, hd, hj, hs, hok => by
      simp only [runTrialsN]
      apply runTrialsN_succeeds_of_step f A coinsA ℓ t nLo S y r rem (d0 + 1) dOff j sIdx _
        (by omega) hj hs
      have hidx : d0 + (dOff + 1) = (d0 + 1) + dOff := by omega
      simpa only [hidx] using hok

lemma invertFn_succeeds_of_trial (f : List Bool → List Bool) (c : ℕ)
    (A : ℕ × List Bool × List Bool → List Bool) (coinsA : Polynomial ℕ) (k : ℕ)
    {ℓ n j sIdx : ℕ} {y r : List Bool}
    (hℓ : 0 < ℓ) (hlo : blockCap c ℓ ≤ n) (hhi : n < blockCap c (ℓ + 1))
    (hj : j < tOf c ℓ) (hs : sIdx < sTrials c k ℓ)
    (hok :
      let t := tOf c ℓ
      let d := n - blockCap c ℓ
      let cA := coinsA.eval n
      let rSlice := r.drop ((j * sTrials c k ℓ + sIdx) * (n + cA))
      let Y := trialQuery f ℓ t n d j y rSlice
      let rA := (rSlice.drop n).take cA
      f (block ℓ j (A (n, Y, rA))) = y) :
    f (invertFn f c A coinsA k (ℓ, y, r)) = y := by
  unfold invertFn
  have hℓne : ℓ ≠ 0 := Nat.ne_of_gt hℓ
  simp only [hℓne, ↓reduceIte]
  have hd : n - blockCap c ℓ < blockCap c (ℓ + 1) - blockCap c ℓ := by omega
  have hnd : blockCap c ℓ + (n - blockCap c ℓ) = n := by omega
  have htd : tOf c ℓ * ℓ + (n - blockCap c ℓ) = n := by
    have : tOf c ℓ * ℓ = blockCap c ℓ := by unfold blockCap; ring
    omega
  apply runTrialsN_succeeds_of_step f A coinsA ℓ (tOf c ℓ) (blockCap c ℓ) (sTrials c k ℓ) y r
    (blockCap c (ℓ + 1) - blockCap c ℓ) 0 (n - blockCap c ℓ) j sIdx [] hd hj hs
  simpa only [Nat.zero_add, hnd, htd] using hok

/-! ## Section 4: Yao Probabilistic Amplification Theorem -/

section YaoProb

/-- Bijection between `Fin (a + b) → Bool` and `(Fin a → Bool) × (Fin b → Bool)`. -/
def splitFinAdd (a b : ℕ) : (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) where
  toFun v := (fun i => v ⟨i.1, by omega⟩, fun j => v ⟨a + j.1, by omega⟩)
  invFun p i := if h : i.1 < a then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - a, by omega⟩
  left_inv v := by
    funext i
    dsimp only
    split_ifs with h
    · rfl
    · congr 1; ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨u, w⟩
    ext i
    · simp [i.2]
    · have h : ¬ (a + i.1 < a) := by omega
      simp [h]

lemma list_ofFn_splitFinAdd {a b : ℕ} (v : Fin (a + b) → Bool) :
    List.ofFn v = List.ofFn (splitFinAdd a b v).1 ++ List.ofFn (splitFinAdd a b v).2 := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with h
    · rfl
    · simp only [splitFinAdd, Equiv.coe_fn_mk]
      congr 1; ext; dsimp; omega

/-- Bijection between `Fin (t * ℓ) → Bool` and `Fin t → (Fin ℓ → Bool)`. -/
def splitFinMul (t ℓ : ℕ) : (Fin (t * ℓ) → Bool) ≃ (Fin t → Fin ℓ → Bool) where
  toFun v j i := v ⟨j.1 * ℓ + i.1, by
    have h1 : (j.1 + 1) * ℓ ≤ t * ℓ := Nat.mul_le_mul_right ℓ j.2
    nlinarith [i.2]⟩
  invFun M idx :=
    have hℓpos : 0 < ℓ := by
      by_contra h0
      have : ℓ = 0 := by omega
      subst this
      exact Nat.not_lt_zero _ idx.2
    M ⟨idx.1 / ℓ, (Nat.div_lt_iff_lt_mul hℓpos).mpr idx.2⟩
      ⟨idx.1 % ℓ, Nat.mod_lt _ hℓpos⟩
  left_inv v := by
    funext idx
    have hℓpos : 0 < ℓ := by
      by_contra h0
      have : ℓ = 0 := by omega
      subst this
      exact Nat.not_lt_zero _ idx.2
    dsimp only
    congr 1; ext; dsimp
    have hdm := Nat.div_add_mod idx.1 ℓ
    linarith [Nat.mul_comm ℓ (idx.1 / ℓ)]
  right_inv M := by
    funext j i
    have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero (by intro h; subst h; exact Nat.not_lt_zero _ i.2)
    dsimp only
    have hdiv : (j.1 * ℓ + i.1) / ℓ = j.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hℓpos, Nat.div_eq_of_lt i.2,
        Nat.zero_add]
    have hmod : (j.1 * ℓ + i.1) % ℓ = i.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
    congr 1
    · ext; exact hdiv
    · ext; exact hmod

/-- Decomposition of `Fin n → Bool` into `t` blocks of length `ℓ` and remainder `n - t * ℓ`. -/
def splitInput (t ℓ n : ℕ) (hle : t * ℓ ≤ n) :
    (Fin n → Bool) ≃ (Fin t → Fin ℓ → Bool) × (Fin (n - t * ℓ) → Bool) where
  toFun v :=
    (fun j i => v ⟨j.1 * ℓ + i.1, by
        have h1 : j.1 * ℓ + ℓ ≤ t * ℓ := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right ℓ j.2
        omega⟩,
     fun r => v ⟨t * ℓ + r.1, by omega⟩)
  invFun p idx :=
    if h : idx.1 < t * ℓ then
      have hℓpos : 0 < ℓ := by
        by_contra h0
        have : ℓ = 0 := by omega
        subst this; simp at h
      p.1 ⟨idx.1 / ℓ, (Nat.div_lt_iff_lt_mul hℓpos).mpr h⟩
          ⟨idx.1 % ℓ, Nat.mod_lt _ hℓpos⟩
    else
      p.2 ⟨idx.1 - t * ℓ, by omega⟩
  left_inv v := by
    funext idx
    dsimp only
    split_ifs with h
    · have hℓpos : 0 < ℓ := by
        by_contra h0
        have hℓ0 : ℓ = 0 := by omega
        rw [hℓ0] at h
        simp at h
      congr 1; ext; dsimp
      have hdm := Nat.div_add_mod idx.1 ℓ
      linarith [Nat.mul_comm ℓ (idx.1 / ℓ)]
    · congr 1; ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨bs, rem⟩
    apply Prod.ext
    · funext j i
      have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero (by intro h; subst h; exact Nat.not_lt_zero _ i.2)
      have hlt : j.1 * ℓ + i.1 < t * ℓ := by
        have h1 : j.1 * ℓ + ℓ ≤ t * ℓ := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right ℓ j.2
        omega
      dsimp only
      simp only [hlt, ↓reduceDIte]
      have hdiv : (j.1 * ℓ + i.1) / ℓ = j.1 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hℓpos,
          Nat.div_eq_of_lt i.2, Nat.zero_add]
      have hmod : (j.1 * ℓ + i.1) % ℓ = i.1 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
      congr 1
      · ext; exact hdiv
      · ext; exact hmod
    · funext r
      have hnot : ¬ (t * ℓ + r.1 < t * ℓ) := by omega
      dsimp only
      simp only [hnot, ↓reduceDIte]
      congr 1; ext; dsimp; omega

lemma block_splitInput_symm {t ℓ n : ℕ} (hle : t * ℓ ≤ n)
    (bs : Fin t → Fin ℓ → Bool) (rem : Fin (n - t * ℓ) → Bool) (j : Fin t) :
    block ℓ j.1 (List.ofFn ((splitInput t ℓ n hle).symm (bs, rem))) = List.ofFn (bs j) := by
  unfold block
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    have h1 : j.1 * ℓ + ℓ ≤ t * ℓ := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right ℓ j.2
    omega
  · intro i hi1 hi2
    have hi : i < ℓ := by simpa using hi2
    have hℓpos : 0 < ℓ := by omega
    have h1 : j.1 * ℓ + ℓ ≤ t * ℓ := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right ℓ j.2
    have hlt : j.1 * ℓ + i < t * ℓ := by omega
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, splitInput,
      Equiv.coe_fn_symm_mk, hlt, ↓reduceDIte]
    have hdiv : (j.1 * ℓ + i) / ℓ = j.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hℓpos,
        Nat.div_eq_of_lt hi, Nat.zero_add]
    have hmod : (j.1 * ℓ + i) % ℓ = i := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    congr 1
    · ext; exact hdiv
    · ext; exact hmod

lemma drop_splitInput_symm {t ℓ n : ℕ} (hle : t * ℓ ≤ n)
    (bs : Fin t → Fin ℓ → Bool) (rem : Fin (n - t * ℓ) → Bool) :
    (List.ofFn ((splitInput t ℓ n hle).symm (bs, rem))).drop (t * ℓ) = List.ofFn rem := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hnot : ¬ (t * ℓ + i < t * ℓ) := by omega
    simp only [List.getElem_drop, List.getElem_ofFn, splitInput, Equiv.coe_fn_symm_mk,
      hnot, ↓reduceDIte]
    congr 1; ext; dsimp; omega

lemma trialQuery_eq_gFn (f : List Bool → List Bool) (c ℓ n : ℕ)
    (hℓ : 0 < ℓ) (hlo : blockCap c ℓ ≤ n) (hhi : n < blockCap c (ℓ + 1))
    (bs : Fin (tOf c ℓ) → Fin ℓ → Bool) (rem : Fin (n - tOf c ℓ * ℓ) → Bool)
    (j : Fin (tOf c ℓ)) (x₀ : Fin ℓ → Bool) (tail : List Bool) :
    let t := tOf c ℓ
    have hle : t * ℓ ≤ n := by unfold blockCap at hlo; linarith [Nat.mul_comm t ℓ]
    let x := List.ofFn ((splitInput t ℓ n hle).symm (Function.update bs j x₀, rem))
    let rSlice := List.ofFn ((splitInput t ℓ n hle).symm (bs, rem)) ++ tail
    trialQuery f ℓ t n (n - blockCap c ℓ) j.1 (f (List.ofFn x₀)) rSlice = gFn f c x := by
  intro t hle x rSlice
  have hℓn : ℓOf c n = ℓ := ℓOf_eq_of_bounds c n ℓ hlo hhi
  have hℓne : ℓ ≠ 0 := Nat.ne_of_gt hℓ
  have hxlen : x.length = n := by simp [x]
  have hteq : t * ℓ = blockCap c ℓ := by unfold blockCap; ring
  have hrem_eq : (rSlice.drop (t * ℓ)).take (n - blockCap c ℓ) = x.drop (t * ℓ) := by
    rw [← hteq]
    simp only [rSlice, x]
    rw [List.drop_append_of_le_length (by simp; omega)]
    rw [drop_splitInput_symm hle bs rem, drop_splitInput_symm hle (Function.update bs j x₀) rem]
    rw [List.take_append_of_le_length (by simp)]
    simp
  have hblocks_eq :
      (List.range t).flatMap
        (fun m => encBits (if m = j.1 then f (List.ofFn x₀) else f (block ℓ m rSlice))) =
      (List.range t).flatMap (fun m => encBits (f (block ℓ m x))) := by
    apply List.flatMap_congr
    intro m hm_mem
    have hm : m < t := List.mem_range.mp hm_mem
    have hbm_x : block ℓ m x = List.ofFn (Function.update bs j x₀ ⟨m, hm⟩) :=
      block_splitInput_symm hle (Function.update bs j x₀) rem ⟨m, hm⟩
    by_cases hmj : m = j.1
    · have hfin : (⟨m, hm⟩ : Fin t) = j := Fin.ext hmj
      rw [hbm_x, hfin, Function.update_self]
      simp [hmj]
    · have hfin : (⟨m, hm⟩ : Fin t) ≠ j := fun h => hmj (congrArg Fin.val h)
      have hbm_r : block ℓ m rSlice = List.ofFn (bs ⟨m, hm⟩) := by
        unfold block
        simp only [rSlice]
        have hm1 : m * ℓ + ℓ ≤ t * ℓ := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right ℓ hm
        rw [List.drop_append_of_le_length (by simp; omega)]
        rw [List.take_append_of_le_length (by simp; omega)]
        exact block_splitInput_symm hle bs rem ⟨m, hm⟩
      simp only [hmj, ↓reduceIte, hbm_x, hbm_r, Function.update_of_ne hfin]
  unfold trialQuery gFn
  simp only [hxlen, hℓn, hℓne, ↓reduceIte, t]
  rw [hblocks_eq, hrem_eq]

/-- Replace block `j` in a decomposed sample `(bs, rem, rA)` with `x₀`. -/
def replaceBlock {t ℓ d cA : ℕ} (j : Fin t) (x₀ : Fin ℓ → Bool)
    (u : (Fin t → Fin ℓ → Bool) × (Fin d → Bool) × (Fin cA → Bool)) :
    (Fin t → Fin ℓ → Bool) × (Fin d → Bool) × (Fin cA → Bool) :=
  (Function.update u.1 j x₀, u.2.1, u.2.2)

/-- Involution swapping `x₀` with block `j` of `u`. -/
def swapBlock {t ℓ d cA : ℕ} (j : Fin t) :
    ((Fin ℓ → Bool) × ((Fin t → Fin ℓ → Bool) × (Fin d → Bool) × (Fin cA → Bool))) ≃
    ((Fin ℓ → Bool) × ((Fin t → Fin ℓ → Bool) × (Fin d → Bool) × (Fin cA → Bool))) where
  toFun p := (p.2.1 j, replaceBlock j p.1 p.2)
  invFun p := (p.2.1 j, replaceBlock j p.1 p.2)
  left_inv p := by
    rcases p with ⟨x₀, bs, rem, rA⟩
    simp [replaceBlock]
  right_inv p := by
    rcases p with ⟨x₀, bs, rem, rA⟩
    simp [replaceBlock]

lemma sum_filter_replaceBlock {t ℓ d cA : ℕ} (j : Fin t)
    (P : (Fin t → Fin ℓ → Bool) × (Fin d → Bool) × (Fin cA → Bool) → Prop)
    [DecidablePred P] (S : Finset (Fin ℓ → Bool)) :
    ∑ x₀ ∈ S, (Finset.univ.filter fun u => P (replaceBlock j x₀ u)).card =
      2 ^ ℓ * (Finset.univ.filter fun u => P u ∧ u.1 j ∈ S).card := by
  have h1 :
      ∑ x₀ ∈ S, (Finset.univ.filter fun u => P (replaceBlock j x₀ u)).card =
        (Finset.univ.filter fun p : (Fin ℓ → Bool) ×
            ((Fin t → Fin ℓ → Bool) × (Fin d → Bool) × (Fin cA → Bool)) =>
          p.1 ∈ S ∧ P (replaceBlock j p.1 p.2)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hinner :
        ∀ x₀ : Fin ℓ → Bool,
          (∑ u, if x₀ ∈ S ∧ P (replaceBlock j x₀ u) then 1 else 0) =
            if x₀ ∈ S then (Finset.univ.filter fun u => P (replaceBlock j x₀ u)).card else 0 := by
      intro x₀
      by_cases hx₀ : x₀ ∈ S
      · simp only [hx₀, true_and, ↓reduceIte]
        rw [Finset.card_filter]
      · simp [hx₀]
    simp_rw [hinner]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x₀; simp
  rw [h1]
  have h2 :
      (Finset.univ.filter fun p : (Fin ℓ → Bool) ×
          ((Fin t → Fin ℓ → Bool) × (Fin d → Bool) × (Fin cA → Bool)) =>
        p.1 ∈ S ∧ P (replaceBlock j p.1 p.2)).card =
      (Finset.univ.filter fun p : (Fin ℓ → Bool) ×
          ((Fin t → Fin ℓ → Bool) × (Fin d → Bool) × (Fin cA → Bool)) =>
        p.2.1 j ∈ S ∧ P p.2).card := by
    refine Finset.card_bij (fun p _ => swapBlock j p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa [swapBlock, replaceBlock] using hp
    · intro p₁ _ p₂ _ h
      exact (swapBlock j).injective h
    · intro q hq
      refine ⟨swapBlock j q, ?_, (swapBlock j).apply_symm_apply q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rcases q with ⟨x₀, bs, rem, rA⟩
      simpa [swapBlock, replaceBlock] using hq
  rw [h2]
  have h3 :
      (Finset.univ.filter fun p : (Fin ℓ → Bool) ×
          ((Fin t → Fin ℓ → Bool) × (Fin d → Bool) × (Fin cA → Bool)) =>
        p.2.1 j ∈ S ∧ P p.2) =
      Finset.univ ×ˢ (Finset.univ.filter fun u => P u ∧ u.1 j ∈ S) := by
    ext ⟨x₀, u⟩
    simp [and_comm]
  rw [h3, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

lemma card_filter_all_in_finset {t ℓ d cA : ℕ} (G : Finset (Fin ℓ → Bool)) :
    (Finset.univ.filter fun u : (Fin t → Fin ℓ → Bool) × (Fin d → Bool) × (Fin cA → Bool) =>
      ∀ j : Fin t, u.1 j ∈ G).card =
      G.card ^ t * 2 ^ (d + cA) := by
  have heq :
      (Finset.univ.filter fun u : (Fin t → Fin ℓ → Bool) × (Fin d → Bool) × (Fin cA → Bool) =>
        ∀ j : Fin t, u.1 j ∈ G) =
      (Fintype.piFinset fun _ : Fin t => G) ×ˢ Finset.univ := by
    ext ⟨bs, rem, rA⟩
    simp [Fintype.mem_piFinset]
  rw [heq, Finset.card_product, Fintype.card_piFinset_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_fin, ← pow_add]

lemma card_filter_split_good_bad {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β] {t : ℕ}
    (coord : α → Fin t → β) (P : α → Prop) [DecidablePred P]
    (G B : Finset β) (hcov : ∀ b : β, b ∈ G ∨ b ∈ B) :
    (Finset.univ.filter P).card ≤
      (Finset.univ.filter fun u : α => ∀ j : Fin t, coord u j ∈ G).card +
      ∑ j : Fin t, (Finset.univ.filter fun u : α => P u ∧ coord u j ∈ B).card := by
  have hsub :
      Finset.univ.filter P ⊆
        (Finset.univ.filter fun u => ∀ j : Fin t, coord u j ∈ G) ∪
        Finset.univ.biUnion (fun j : Fin t =>
          Finset.univ.filter fun u => P u ∧ coord u j ∈ B) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    by_cases hall : ∀ j : Fin t, coord u j ∈ G
    · exact Or.inl hall
    · push Not at hall
      rcases hall with ⟨j, hj⟩
      exact Or.inr ⟨j, hu, (hcov (coord u j)).resolve_left hj⟩
  calc (Finset.univ.filter P).card
      ≤ ((Finset.univ.filter fun u => ∀ j : Fin t, coord u j ∈ G) ∪
          Finset.univ.biUnion (fun j : Fin t =>
            Finset.univ.filter fun u => P u ∧ coord u j ∈ B)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun u => ∀ j : Fin t, coord u j ∈ G).card +
        (Finset.univ.biUnion (fun j : Fin t =>
          Finset.univ.filter fun u => P u ∧ coord u j ∈ B)).card :=
        Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left Finset.card_biUnion_le _

/-- Decompose `Fin total → Bool` into `prefix` bits, `S` chunks of `chunk` bits, and `suffix` bits. -/
def splitWindow (pref S chunk suff total : ℕ) (h : pref + S * chunk + suff = total) :
    (Fin total → Bool) ≃
      (Fin pref → Bool) × (Fin S → Fin chunk → Bool) × (Fin suff → Bool) where
  toFun v :=
    (fun i => v ⟨i.1, by omega⟩,
     fun s i => v ⟨pref + s.1 * chunk + i.1, by
        have h1 : s.1 * chunk + chunk ≤ S * chunk := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right chunk s.2
        omega⟩,
     fun i => v ⟨pref + S * chunk + i.1, by omega⟩)
  invFun p idx :=
    if h1 : idx.1 < pref then
      p.1 ⟨idx.1, h1⟩
    else if h2 : idx.1 < pref + S * chunk then
      have hc : 0 < chunk := by
        by_contra h0
        have hcz : chunk = 0 := by omega
        subst hcz
        simp only [Nat.mul_zero, Nat.add_zero] at h2
        exact h1 h2
      p.2.1 ⟨(idx.1 - pref) / chunk, (Nat.div_lt_iff_lt_mul hc).mpr (by omega)⟩
            ⟨(idx.1 - pref) % chunk, Nat.mod_lt _ hc⟩
    else
      p.2.2 ⟨idx.1 - (pref + S * chunk), by omega⟩
  left_inv v := by
    funext idx
    dsimp only
    split_ifs with h1 h2
    · rfl
    · have hc : 0 < chunk := by
        by_contra h0
        have hcz : chunk = 0 := by omega
        subst hcz
        simp only [Nat.mul_zero, Nat.add_zero] at h2
        exact h1 h2
      congr 1; ext; dsimp
      have hdm := Nat.div_add_mod (idx.1 - pref) chunk
      have hsub : pref + (idx.1 - pref) = idx.1 := by omega
      linarith [Nat.mul_comm chunk ((idx.1 - pref) / chunk)]
    · congr 1; ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨a, mid, b⟩
    apply Prod.ext
    · funext i; dsimp only; simp [i.2]
    · apply Prod.ext
      · funext s i
        have hc : 0 < chunk := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Nat.not_lt_zero _ i.2)
        have h1 : s.1 * chunk + chunk ≤ S * chunk := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right chunk s.2
        have hnot1 : ¬ (pref + s.1 * chunk + i.1 < pref) := by omega
        have hlt2 : pref + s.1 * chunk + i.1 < pref + S * chunk := by omega
        dsimp only
        simp only [hnot1, ↓reduceDIte, hlt2]
        have hsub : pref + s.1 * chunk + i.1 - pref = s.1 * chunk + i.1 := by omega
        have hdiv : (s.1 * chunk + i.1) / chunk = s.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hc,
            Nat.div_eq_of_lt i.2, Nat.zero_add]
        have hmod : (s.1 * chunk + i.1) % chunk = i.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
        congr 1
        · ext; dsimp; rw [hsub, hdiv]
        · ext; dsimp; rw [hsub, hmod]
      · funext i
        have hnot1 : ¬ (pref + S * chunk + i.1 < pref) := by omega
        have hnot2 : ¬ (pref + S * chunk + i.1 < pref + S * chunk) := by omega
        dsimp only
        simp only [hnot1, ↓reduceDIte, hnot2]
        congr 1; ext; dsimp; omega

lemma drop_splitWindow_symm {pref S chunk suff total : ℕ}
    (h : pref + S * chunk + suff = total)
    (p : Fin pref → Bool) (mid : Fin S → Fin chunk → Bool) (q : Fin suff → Bool)
    (sIdx : Fin S) :
    ((List.ofFn ((splitWindow pref S chunk suff total h).symm (p, mid, q))).drop
        (pref + sIdx.1 * chunk)).take chunk =
      List.ofFn (mid sIdx) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    have h1 : sIdx.1 * chunk + chunk ≤ S * chunk := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right chunk sIdx.2
    omega
  · intro i hi1 hi2
    have hi : i < chunk := by simpa using hi2
    have hc : 0 < chunk := by omega
    have h1 : sIdx.1 * chunk + chunk ≤ S * chunk := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right chunk sIdx.2
    have hnot1 : ¬ (pref + sIdx.1 * chunk + i < pref) := by omega
    have hlt2 : pref + sIdx.1 * chunk + i < pref + S * chunk := by omega
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, splitWindow,
      Equiv.coe_fn_symm_mk, hnot1, ↓reduceDIte, hlt2]
    have hsub : pref + sIdx.1 * chunk + i - pref = sIdx.1 * chunk + i := by omega
    have hdiv : (sIdx.1 * chunk + i) / chunk = sIdx.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hc,
        Nat.div_eq_of_lt hi, Nat.zero_add]
    have hmod : (sIdx.1 * chunk + i) % chunk = i := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    congr 1
    · ext; dsimp; rw [hsub, hdiv]
    · ext; dsimp; rw [hsub, hmod]

/-- Step 1 of Yao amplification: the fraction of `Bad` inputs `x₀` (whose average block inversion
rate is below `ε / (2t)`) is strictly less than `1 / (2 * ℓ^c)`. -/
private lemma yao_bad_fraction_lt {c ℓ n d cA k : ℕ}
    (hℓpos : 0 < ℓ) (hnpos : 0 < n)
    (hnd : tOf c ℓ * ℓ + d = n) (h2nk : 2 * n ^ k < 2 ^ ℓ)
    (InvOK : (Fin (tOf c ℓ) → Fin ℓ → Bool) × (Fin d → Bool) × (Fin cA → Bool) → Prop)
    [DecidablePred InvOK]
    (hInvOK_ge : 1 / (n : ℚ) ^ k ≤ ((Finset.univ.filter InvOK).card : ℚ) / (2 : ℚ) ^ (n + cA)) :
    let t := tOf c ℓ
    let D : ℚ := (2 : ℚ) ^ (n + cA)
    let ε : ℚ := 1 / (n : ℚ) ^ k
    let pavg : (Fin ℓ → Bool) → ℚ := fun x₀ =>
      (∑ j : Fin t, ((Finset.univ.filter fun u => InvOK (replaceBlock j x₀ u)).card : ℚ) / D) /
        (t : ℚ)
    ((Finset.univ.filter fun x₀ : Fin ℓ → Bool => pavg x₀ < ε / (2 * (t : ℚ))).card : ℚ) /
      (2 : ℚ) ^ ℓ < 1 / (2 * (ℓ : ℚ) ^ c) := by
  intro t D ε pavg
  have htpos : 0 < t := Nat.mul_pos (by omega) (Nat.pow_pos hℓpos)
  have hDpos : (0 : ℚ) < D := by positivity
  have hεpos : (0 : ℚ) < ε := by positivity
  set Bad : Finset (Fin ℓ → Bool) :=
    Finset.univ.filter fun x₀ => pavg x₀ < ε / (2 * (t : ℚ))
  set Good : Finset (Fin ℓ → Bool) :=
    Finset.univ.filter fun x₀ => ¬ (pavg x₀ < ε / (2 * (t : ℚ)))
  by_contra hge
  push Not at hge
  have hsplit :
      (Finset.univ.filter InvOK).card ≤
        (Finset.univ.filter fun u : (Fin t → Fin ℓ → Bool) × (Fin d → Bool) × (Fin cA → Bool) =>
          ∀ j : Fin t, u.1 j ∈ Good).card +
        ∑ j : Fin t,
          (Finset.univ.filter fun u : (Fin t → Fin ℓ → Bool) × (Fin d → Bool) × (Fin cA → Bool) =>
            InvOK u ∧ u.1 j ∈ Bad).card := by
    refine card_filter_split_good_bad (fun u => u.1) InvOK Good Bad (fun x₀ => ?_)
    simp only [Good, Bad, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hGood_add_Bad : Good.card + Bad.card = 2 ^ ℓ := by
    have hdisj : Disjoint Good Bad := by
      rw [Finset.disjoint_left]
      intro x₀ hG hB
      simp only [Good, Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hG hB
      exact hG hB
    have hunion : Good ∪ Bad = Finset.univ := by
      ext x₀
      simp only [Good, Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hterm1 :
      ((Finset.univ.filter fun u : (Fin t → Fin ℓ → Bool) × (Fin d → Bool) × (Fin cA → Bool) =>
          ∀ j : Fin t, u.1 j ∈ Good).card : ℚ) / D ≤ (1 / 2 : ℚ) ^ ℓ := by
    rw [card_filter_all_in_finset Good]
    have hD_split : D = ((2 : ℚ) ^ ℓ) ^ t * (2 : ℚ) ^ (d + cA) := by
      dsimp only [D]
      rw [← pow_mul, ← pow_add]
      congr 1
      linarith [Nat.mul_comm t ℓ, hnd]
    rw [hD_split]
    have hcast :
        ((Good.card ^ t * 2 ^ (d + cA) : ℕ) : ℚ) =
          (Good.card : ℚ) ^ t * (2 : ℚ) ^ (d + cA) := by
      push_cast; rfl
    rw [hcast, mul_div_mul_right _ _ (by positivity : (2 : ℚ) ^ (d + cA) ≠ 0), ← div_pow]
    have hGood_eq : (Good.card : ℚ) / (2 : ℚ) ^ ℓ = 1 - (Bad.card : ℚ) / (2 : ℚ) ^ ℓ := by
      have hsum : (Good.card : ℚ) + (Bad.card : ℚ) = (2 : ℚ) ^ ℓ := by
        exact_mod_cast hGood_add_Bad
      field_simp
      linarith
    rw [hGood_eq]
    set M0 := 2 * ℓ ^ c
    have hM0_pos : 0 < M0 := Nat.mul_pos (by omega) (Nat.pow_pos hℓpos)
    have ht_eq : t = M0 * ℓ := by
      dsimp only [t, tOf, M0]; ring
    have hle_sub : 1 - (Bad.card : ℚ) / (2 : ℚ) ^ ℓ ≤ 1 - 1 / (M0 : ℚ) := by
      have hM0_cast : (M0 : ℚ) = 2 * (ℓ : ℚ) ^ c := by push_cast [M0]; rfl
      rw [hM0_cast]; linarith
    have hnonneg : (0 : ℚ) ≤ 1 - (Bad.card : ℚ) / (2 : ℚ) ^ ℓ := by
      rw [← hGood_eq]; positivity
    calc (1 - (Bad.card : ℚ) / (2 : ℚ) ^ ℓ) ^ t
        ≤ (1 - 1 / (M0 : ℚ)) ^ t := pow_le_pow_left₀ hnonneg hle_sub t
      _ = (1 - 1 / (M0 : ℚ)) ^ (M0 * ℓ) := by rw [ht_eq]
      _ ≤ (1 / 2 : ℚ) ^ ℓ := one_sub_inv_pow_mul_le_half_pow M0 ℓ hM0_pos
  have hterm2 :
      ((∑ j : Fin t,
        (Finset.univ.filter fun u : (Fin t → Fin ℓ → Bool) × (Fin d → Bool) × (Fin cA → Bool) =>
          InvOK u ∧ u.1 j ∈ Bad).card : ℕ) : ℚ) / D ≤ ε / 2 := by
    have hsum_j :
        (2 : ℚ) ^ ℓ *
          ((∑ j : Fin t,
            (Finset.univ.filter fun u => InvOK u ∧ u.1 j ∈ Bad).card : ℕ) : ℚ) / D =
        ∑ x₀ ∈ Bad, ∑ j : Fin t,
          ((Finset.univ.filter fun u => InvOK (replaceBlock j x₀ u)).card : ℚ) / D := by
      rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
      have hrewrite :
          ∀ j : Fin t,
            (2 : ℚ) ^ ℓ * ((Finset.univ.filter fun u => InvOK u ∧ u.1 j ∈ Bad).card : ℚ) / D =
              ∑ x₀ ∈ Bad,
                ((Finset.univ.filter fun u => InvOK (replaceBlock j x₀ u)).card : ℚ) / D := by
        intro j
        have hnat := sum_filter_replaceBlock j InvOK Bad
        have hq :
            (∑ x₀ ∈ Bad, ((Finset.univ.filter fun u => InvOK (replaceBlock j x₀ u)).card : ℚ)) =
              (2 : ℚ) ^ ℓ * ((Finset.univ.filter fun u => InvOK u ∧ u.1 j ∈ Bad).card : ℚ) := by
          exact_mod_cast hnat
        rw [← hq, Finset.sum_div]
      simp_rw [hrewrite]
      rw [Finset.sum_comm]
    have hbound_x₀ :
        ∀ x₀ ∈ Bad,
          (∑ j : Fin t,
            ((Finset.univ.filter fun u => InvOK (replaceBlock j x₀ u)).card : ℚ) / D) ≤ ε / 2 := by
      intro x₀ hx₀
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hx₀
      have htq : (0 : ℚ) < (t : ℚ) := by exact_mod_cast htpos
      have htne : (t : ℚ) ≠ 0 := ne_of_gt htq
      have hmul := mul_lt_mul_of_pos_left hx₀ htq
      have hlhs : (t : ℚ) * pavg x₀ =
          ∑ j : Fin t, ((Finset.univ.filter fun u => InvOK (replaceBlock j x₀ u)).card : ℚ) / D := by
        dsimp only [pavg]; field_simp
      have hrhs : (t : ℚ) * (ε / (2 * (t : ℚ))) = ε / 2 := by field_simp
      linarith
    have htot :
        (2 : ℚ) ^ ℓ *
          ((∑ j : Fin t,
            (Finset.univ.filter fun u => InvOK u ∧ u.1 j ∈ Bad).card : ℕ) : ℚ) / D ≤
        (2 : ℚ) ^ ℓ * (ε / 2) := by
      rw [hsum_j]
      calc _ ≤ ∑ _x₀ ∈ Bad, (ε / 2) := Finset.sum_le_sum hbound_x₀
        _ = (Bad.card : ℚ) * (ε / 2) := by simp
        _ ≤ (2 : ℚ) ^ ℓ * (ε / 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have : Bad.card ≤ 2 ^ ℓ := by omega
            exact_mod_cast this
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ ℓ := by positivity
    rw [mul_div_assoc] at htot
    exact le_of_mul_le_mul_left htot h2pos
  have hcomb : ε ≤ (1 / 2 : ℚ) ^ ℓ + ε / 2 := by
    have hsplit_q :
        ((Finset.univ.filter InvOK).card : ℚ) / D ≤
          ((Finset.univ.filter fun u : (Fin t → Fin ℓ → Bool) × (Fin d → Bool) × (Fin cA → Bool) =>
            ∀ j : Fin t, u.1 j ∈ Good).card : ℚ) / D +
          ((∑ j : Fin t,
            (Finset.univ.filter fun u : (Fin t → Fin ℓ → Bool) × (Fin d → Bool) × (Fin cA → Bool) =>
              InvOK u ∧ u.1 j ∈ Bad).card : ℕ) : ℚ) / D := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (le_of_lt hDpos)
      exact_mod_cast hsplit
    linarith
  have h2nk_q : (2 : ℚ) * (n : ℚ) ^ k < (2 : ℚ) ^ ℓ := by exact_mod_cast h2nk
  have hlt_half : (1 / 2 : ℚ) ^ ℓ < ε / 2 := by
    dsimp only [ε]
    rw [one_div_pow, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

/-- Step 2 of Yao amplification: on any `Good` input `x₀`, the repeated sampling inverter
fails with probability at most `(1 / 2)^ℓ`. -/
private lemma yao_good_fail_prob_le {c ℓ n d cA k R : ℕ}
    (hℓpos : 0 < ℓ) (hnpos : 0 < n) (hn_le : n ≤ nMax c ℓ)
    (hnd : tOf c ℓ * ℓ + d = n)
    (hR_ge : tOf c ℓ * sTrials c k ℓ * (n + cA) ≤ R)
    (InvOK : (Fin (tOf c ℓ) → Fin ℓ → Bool) × (Fin d → Bool) × (Fin cA → Bool) → Prop)
    [DecidablePred InvOK]
    (eChunk : (Fin (n + cA) → Bool) ≃
      (Fin (tOf c ℓ) → Fin ℓ → Bool) × (Fin d → Bool) × (Fin cA → Bool))
    (FailR : (Fin R → Bool) → Prop) [DecidablePred FailR]
    (x₀ : Fin ℓ → Bool)
    (hTrialOK :
      ∀ (jStar : Fin (tOf c ℓ)) (r : Fin R → Bool) (sIdx : Fin (sTrials c k ℓ)),
        ∀ (htot : jStar.1 * sTrials c k ℓ * (n + cA) + sTrials c k ℓ * (n + cA) +
            (R - (jStar.1 * sTrials c k ℓ * (n + cA) + sTrials c k ℓ * (n + cA))) = R),
        InvOK (replaceBlock jStar x₀
          (eChunk ((splitWindow (jStar.1 * sTrials c k ℓ * (n + cA)) (sTrials c k ℓ) (n + cA) _ R htot r).2.1 sIdx))) →
        ¬ FailR r)
    (hGood :
      let t := tOf c ℓ
      let D : ℚ := (2 : ℚ) ^ (n + cA)
      let ε : ℚ := 1 / (n : ℚ) ^ k
      ε / (2 * (t : ℚ)) ≤
        (∑ j : Fin t, ((Finset.univ.filter fun u => InvOK (replaceBlock j x₀ u)).card : ℚ) / D) /
          (t : ℚ)) :
    ((Finset.univ.filter FailR).card : ℚ) / (2 : ℚ) ^ R ≤ (1 / 2 : ℚ) ^ ℓ := by
  let t := tOf c ℓ
  let S := sTrials c k ℓ
  let M := mTrials c k ℓ
  let D : ℚ := (2 : ℚ) ^ (n + cA)
  let ε : ℚ := 1 / (n : ℚ) ^ k
  have htpos : 0 < t := Nat.mul_pos (by omega) (Nat.pow_pos hℓpos)
  let pj : Fin t → ℚ := fun j =>
    ((Finset.univ.filter fun u => InvOK (replaceBlock j x₀ u)).card : ℚ) / D
  have hex_j : ∃ j : Fin t, (∑ i : Fin t, pj i) / (t : ℚ) ≤ pj j := by
    by_contra hall
    push Not at hall
    have hlt : ∑ j : Fin t, pj j < ∑ _j : Fin t, (∑ i : Fin t, pj i) / (t : ℚ) := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, htpos⟩⟩)
      intro j _; exact hall j
    have hrhs : ∑ _j : Fin t, (∑ i : Fin t, pj i) / (t : ℚ) = ∑ j : Fin t, pj j := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have htne : (t : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt htpos
      field_simp
    linarith
  rcases hex_j with ⟨jStar, hjStar⟩
  have hMpos : 0 < M := by
    have hnMax_pos : 0 < nMax c ℓ := lt_of_lt_of_le hnpos hn_le
    exact Nat.mul_pos (Nat.mul_pos (by omega) htpos) (Nat.pow_pos hnMax_pos)
  have hpj_ge : 1 / (M : ℚ) ≤ pj jStar := by
    have hMpos_q : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hMpos
    have htpos_q : (0 : ℚ) < (t : ℚ) := by exact_mod_cast htpos
    have hnpos_q : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hnpos
    have h1 : 1 / (M : ℚ) ≤ ε / (2 * (t : ℚ)) := by
      dsimp only [ε]
      rw [div_div, div_le_div_iff₀ hMpos_q (by positivity)]
      have hMcast : (M : ℚ) = 2 * (t : ℚ) * (nMax c ℓ : ℚ) ^ k := by
        dsimp only [M, mTrials, t]; push_cast; rfl
      rw [hMcast]
      have hnle_q : (n : ℚ) ^ k ≤ (nMax c ℓ : ℚ) ^ k :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn_le) k
      nlinarith [show (0 : ℚ) < 2 * (t : ℚ) by positivity]
    linarith
  let chunk := n + cA
  let pref := jStar.1 * S * chunk
  have hwin_le : pref + S * chunk ≤ R := by
    have h1 : pref + S * chunk = (jStar.1 + 1) * S * chunk := by dsimp only [pref]; ring
    rw [h1]
    have h2 : (jStar.1 + 1) * S ≤ t * S := Nat.mul_le_mul_right S jStar.2
    exact le_trans (Nat.mul_le_mul_right chunk h2) hR_ge
  let suff := R - (pref + S * chunk)
  have htot : pref + S * chunk + suff = R := by omega
  let eWin := splitWindow pref S chunk suff R htot
  let FailU : Finset ((Fin t → Fin ℓ → Bool) × (Fin d → Bool) × (Fin cA → Bool)) :=
    Finset.univ.filter fun u => ¬ InvOK (replaceBlock jStar x₀ u)
  let FailC : Finset (Fin chunk → Bool) :=
    Finset.univ.filter fun w => eChunk w ∈ FailU
  have hFailC_card : FailC.card = FailU.card := by
    refine Finset.card_bij (fun w _ => eChunk w) ?_ ?_ ?_
    · intro w hw; simpa [FailC] using hw
    · intro w₁ _ w₂ _ h; exact eChunk.injective h
    · intro u hu
      refine ⟨eChunk.symm u, ?_, eChunk.apply_symm_apply u⟩
      simp [FailC, hu]
  have hcard_le : (Finset.univ.filter FailR).card ≤ 2 ^ pref * FailU.card ^ S * 2 ^ suff := by
    have hbij :
        (Finset.univ.filter FailR).card ≤
        (Finset.univ ×ˢ (Fintype.piFinset fun _ : Fin S => FailC) ×ˢ Finset.univ :
          Finset ((Fin pref → Bool) × (Fin S → Fin chunk → Bool) × (Fin suff → Bool))).card := by
      refine Finset.card_le_card_of_injOn (fun r => eWin r) ?_ ?_
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
          Fintype.mem_piFinset, and_true]
        intro sIdx
        simp only [FailC, FailU, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hInv
        exact hTrialOK jStar r sIdx htot hInv hr
      · intro r₁ _ r₂ _ h; exact eWin.injective h
    calc _ ≤ _ := hbij
      _ = 2 ^ pref * FailC.card ^ S * 2 ^ suff := by
          rw [Finset.card_product, Finset.card_product, Fintype.card_piFinset_const,
            Finset.card_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
          ring
      _ = 2 ^ pref * FailU.card ^ S * 2 ^ suff := by rw [hFailC_card]
  have hFailU_add :
      FailU.card + (Finset.univ.filter fun u => InvOK (replaceBlock jStar x₀ u)).card =
        2 ^ (n + cA) := by
    have hdisj : Disjoint FailU
        (Finset.univ.filter fun u => InvOK (replaceBlock jStar x₀ u)) := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [FailU, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1 h2
    have hunion :
        FailU ∪ (Finset.univ.filter fun u => InvOK (replaceBlock jStar x₀ u)) = Finset.univ := by
      ext u
      simp only [FailU, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    linarith [Nat.mul_comm t ℓ, hnd]
  have hFailU_prob : (FailU.card : ℚ) / D = 1 - pj jStar := by
    have hsum : (FailU.card : ℚ) +
        ((Finset.univ.filter fun u => InvOK (replaceBlock jStar x₀ u)).card : ℚ) = D := by
      dsimp only [D]; exact_mod_cast hFailU_add
    have hDne : D ≠ 0 := by positivity
    dsimp only [pj]
    rw [eq_sub_iff_add_eq, ← add_div, hsum, div_self hDne]
  have h2R_split : (2 : ℚ) ^ R = (2 : ℚ) ^ pref * D ^ S * (2 : ℚ) ^ suff := by
    dsimp only [D]
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    dsimp only [chunk] at htot
    linarith [Nat.mul_comm S (n + cA), htot]
  calc ((Finset.univ.filter FailR).card : ℚ) / (2 : ℚ) ^ R
      ≤ ((2 ^ pref * FailU.card ^ S * 2 ^ suff : ℕ) : ℚ) / (2 : ℚ) ^ R := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast hcard_le
    _ = ((FailU.card : ℚ) / D) ^ S := by
        rw [h2R_split]
        have hcast :
            ((2 ^ pref * FailU.card ^ S * 2 ^ suff : ℕ) : ℚ) =
              (2 : ℚ) ^ pref * (FailU.card : ℚ) ^ S * (2 : ℚ) ^ suff := by
          push_cast; rfl
        rw [hcast, div_pow]
        have hne1 : (2 : ℚ) ^ pref ≠ 0 := by positivity
        have hne2 : (2 : ℚ) ^ suff ≠ 0 := by positivity
        have hne3 : D ^ S ≠ 0 := by positivity
        field_simp
    _ = (1 - pj jStar) ^ S := by rw [hFailU_prob]
    _ ≤ (1 - 1 / (M : ℚ)) ^ S := by
        apply pow_le_pow_left₀
        · rw [← hFailU_prob]; positivity
        · linarith
    _ = (1 - 1 / (M : ℚ)) ^ (M * ℓ) := rfl
    _ ≤ (1 / 2 : ℚ) ^ ℓ := one_sub_inv_pow_mul_le_half_pow M ℓ hMpos

/-- Core Yao amplification contradiction: if `A` inverts `gFn f c` at length `n` with probability
at least `1 / n^k`, and `ℓ = ℓOf c n` is large enough so that `2 * (nMax c ℓ)^k < 2^ℓ` and
`2 * ℓ^c < 2^ℓ`, then `invertFn f c A coinsA k` fails on `f` at length `ℓ` with probability
strictly less than `1 / ℓ^c`. -/
theorem yao_fail_prob_lt (f : List Bool → List Bool) (c : ℕ)
    (A : ℕ × List Bool × List Bool → List Bool) (coinsA : Polynomial ℕ) (k : ℕ)
    {n : ℕ}
    (hℓ_ge : 2 ≤ ℓOf c n)
    (hL1 : 2 * (nMax c (ℓOf c n)) ^ k < 2 ^ (ℓOf c n))
    (hL2 : 2 * (ℓOf c n) ^ c < 2 ^ (ℓOf c n))
    (hA_succ :
      1 / (n : ℚ) ^ k ≤
        ((Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coinsA.eval n) → Bool) =>
          let y := gFn f c (List.ofFn z.1)
          gFn f c (A (n, y, List.ofFn z.2)) = y).card : ℚ) / (2 : ℚ) ^ (n + coinsA.eval n)) :
    let ℓ := ℓOf c n
    ((Finset.univ.filter fun z : (Fin ℓ → Bool) × (Fin ((coinsFPoly c k coinsA).eval ℓ) → Bool) =>
      let y := f (List.ofFn z.1)
      f (invertFn f c A coinsA k (ℓ, y, List.ofFn z.2)) ≠ y).card : ℚ) /
        (2 : ℚ) ^ (ℓ + (coinsFPoly c k coinsA).eval ℓ) < 1 / (ℓ : ℚ) ^ c := by
  classical
  set ℓ := ℓOf c n
  set t := tOf c ℓ
  set cA := coinsA.eval n
  have hℓpos : 0 < ℓ := by omega
  have hlo : blockCap c ℓ ≤ n := blockCap_ℓOf_le c n
  have hhi : n < blockCap c (ℓ + 1) := lt_blockCap_ℓOf_succ c n
  have htℓ : t * ℓ = blockCap c ℓ := by unfold blockCap; ring
  have hle : t * ℓ ≤ n := by omega
  set d := n - t * ℓ
  have hnd : t * ℓ + d = n := by omega
  have hnpos : 0 < n := by
    have : 2 ≤ blockCap c ℓ := by
      rw [blockCap_eq]
      have : 1 ≤ ℓ ^ (c + 2) := Nat.one_le_pow _ _ hℓpos
      omega
    omega
  have hn_le : n ≤ nMax c ℓ := le_of_lt hhi
  have h2nk : 2 * n ^ k < 2 ^ ℓ :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hn_le k)) hL1
  let eSpace :
      ((Fin n → Bool) × (Fin cA → Bool)) ≃
      ((Fin t → Fin ℓ → Bool) × (Fin d → Bool) × (Fin cA → Bool)) :=
    (Equiv.prodCongr (splitInput t ℓ n hle) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  let InvOK : (Fin t → Fin ℓ → Bool) × (Fin d → Bool) × (Fin cA → Bool) → Prop :=
    fun u =>
      let x := List.ofFn ((splitInput t ℓ n hle).symm (u.1, u.2.1))
      gFn f c (A (n, gFn f c x, List.ofFn u.2.2)) = gFn f c x
  have hInvOK_ge : 1 / (n : ℚ) ^ k ≤ ((Finset.univ.filter InvOK).card : ℚ) / (2 : ℚ) ^ (n + cA) := by
    have hcard_eq :
        (Finset.univ.filter fun z : (Fin n → Bool) × (Fin cA → Bool) =>
          let y := gFn f c (List.ofFn z.1)
          gFn f c (A (n, y, List.ofFn z.2)) = y).card =
        (Finset.univ.filter InvOK).card := by
      refine Finset.card_bij (fun z _ => eSpace z) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        have hsymm : (splitInput t ℓ n hle).symm ((eSpace z).1, (eSpace z).2.1) = z.1 := by
          simp [eSpace]
        simpa [InvOK, hsymm, eSpace] using hz
      · intro z₁ _ z₂ _ h; exact eSpace.injective h
      · intro u hu
        refine ⟨eSpace.symm u, ?_, eSpace.apply_symm_apply u⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        simp [InvOK, eSpace, hu]
    rw [← hcard_eq]; exact hA_succ
  set D : ℚ := (2 : ℚ) ^ (n + cA)
  set ε : ℚ := 1 / (n : ℚ) ^ k
  set R := (coinsFPoly c k coinsA).eval ℓ
  let pavg : (Fin ℓ → Bool) → ℚ := fun x₀ =>
    (∑ j : Fin t, ((Finset.univ.filter fun u => InvOK (replaceBlock j x₀ u)).card : ℚ) / D) /
      (t : ℚ)
  set Bad : Finset (Fin ℓ → Bool) :=
    Finset.univ.filter fun x₀ => pavg x₀ < ε / (2 * (t : ℚ))
  set Good : Finset (Fin ℓ → Bool) :=
    Finset.univ.filter fun x₀ => ¬ (pavg x₀ < ε / (2 * (t : ℚ)))
  have hBad_lt : (Bad.card : ℚ) / (2 : ℚ) ^ ℓ < 1 / (2 * (ℓ : ℚ) ^ c) :=
    yao_bad_fraction_lt hℓpos hnpos hnd h2nk InvOK hInvOK_ge
  have hR_ge : t * sTrials c k ℓ * (n + cA) ≤ R := by
    dsimp only [R]
    rw [eval_coinsFPoly]
    have hcA_le : cA ≤ coinsA.eval (nMax c ℓ) := poly_eval_mono coinsA hn_le
    exact Nat.mul_le_mul_left _ (by omega)
  let eChunk : (Fin (n + cA) → Bool) ≃
      ((Fin t → Fin ℓ → Bool) × (Fin d → Bool) × (Fin cA → Bool)) :=
    (splitFinAdd n cA).trans eSpace
  have hGood_fail :
      ∀ x₀ ∈ Good,
        ((Finset.univ.filter fun r : Fin R → Bool =>
          f (invertFn f c A coinsA k (ℓ, f (List.ofFn x₀), List.ofFn r)) ≠
            f (List.ofFn x₀)).card : ℚ) / (2 : ℚ) ^ R ≤ (1 / 2 : ℚ) ^ ℓ := by
    intro x₀ hx₀
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx₀
    refine yao_good_fail_prob_le hℓpos hnpos hn_le hnd hR_ge InvOK eChunk _ x₀ ?_ hx₀
    intro jStar r sIdx htot hInv hne
    apply hne
    apply invertFn_succeeds_of_trial f c A coinsA k hℓpos hlo hhi jStar.2 sIdx.2
    let S := sTrials c k ℓ
    let chunk := n + cA
    let pref := jStar.1 * S * chunk
    let eWin := splitWindow pref S chunk (R - (pref + S * chunk)) R htot
    let rSlice := (List.ofFn r).drop ((jStar.1 * S + sIdx.1) * chunk)
    have hr_eq : r = eWin.symm (eWin r) := (eWin.symm_apply_apply r).symm
    have htake_eq : rSlice.take chunk = List.ofFn ((eWin r).2.1 sIdx) := by
      have hidx : (jStar.1 * S + sIdx.1) * chunk = pref + sIdx.1 * chunk := by
        dsimp only [pref]; ring
      rw [show rSlice = (List.ofFn r).drop (pref + sIdx.1 * chunk) by rw [← hidx]]
      conv_lhs => rw [hr_eq]
      exact drop_splitWindow_symm htot (eWin r).1 (eWin r).2.1 (eWin r).2.2 sIdx
    have hsplit_chunk :
        List.ofFn ((eWin r).2.1 sIdx) =
          List.ofFn (splitFinAdd n cA ((eWin r).2.1 sIdx)).1 ++
          List.ofFn (splitFinAdd n cA ((eWin r).2.1 sIdx)).2 :=
      list_ofFn_splitFinAdd _
    have hrSlice_eq :
        rSlice =
          List.ofFn (splitFinAdd n cA ((eWin r).2.1 sIdx)).1 ++
          List.ofFn (splitFinAdd n cA ((eWin r).2.1 sIdx)).2 ++
          rSlice.drop chunk := by
      have := (List.take_append_drop chunk rSlice).symm
      rw [htake_eq, hsplit_chunk, List.append_assoc] at this
      simpa [List.append_assoc] using this
    let u := eChunk ((eWin r).2.1 sIdx)
    have hu_in :
        (splitInput t ℓ n hle).symm (u.1, u.2.1) =
          (splitFinAdd n cA ((eWin r).2.1 sIdx)).1 := by
      simp [u, eChunk, eSpace]
    have hu_rA : u.2.2 = (splitFinAdd n cA ((eWin r).2.1 sIdx)).2 := rfl
    have hY_eq :
        trialQuery f ℓ t n (n - blockCap c ℓ) jStar.1 (f (List.ofFn x₀)) rSlice =
          gFn f c (List.ofFn ((splitInput t ℓ n hle).symm
            (Function.update u.1 jStar x₀, u.2.1))) := by
      have htail : rSlice =
          List.ofFn ((splitInput t ℓ n hle).symm (u.1, u.2.1)) ++
          (List.ofFn (splitFinAdd n cA ((eWin r).2.1 sIdx)).2 ++ rSlice.drop chunk) := by
        rw [hu_in, List.append_assoc] at *
        exact hrSlice_eq
      rw [htail]
      exact trialQuery_eq_gFn f c ℓ n hℓpos hlo hhi u.1 u.2.1 jStar x₀ _
    have hrA_eq : (rSlice.drop n).take cA = List.ofFn u.2.2 := by
      rw [hrSlice_eq, List.append_assoc, List.drop_left' (by simp), List.take_left' (by simp), hu_rA]
    change f (block ℓ jStar.1 (A (n,
        trialQuery f ℓ t n (n - blockCap c ℓ) jStar.1 (f (List.ofFn x₀)) rSlice,
        (rSlice.drop n).take cA))) = f (List.ofFn x₀)
    rw [hY_eq, hrA_eq]
    set xRep := List.ofFn ((splitInput t ℓ n hle).symm (Function.update u.1 jStar x₀, u.2.1))
    have hInv' : gFn f c (A (n, gFn f c xRep, List.ofFn u.2.2)) = gFn f c xRep := hInv
    have hxRep_len : xRep.length = n := by simp [xRep]
    have hℓxRep : 0 < ℓOf c xRep.length := by rw [hxRep_len]; exact hℓpos
    have hblks := (gFn_eq_implies_blocks_eq f c hℓxRep hInv').2
    have hℓeq : ℓOf c xRep.length = ℓ := by rw [hxRep_len]
    have hbl := hblks jStar.1 (by rw [hℓeq]; exact jStar.2)
    rw [hℓeq] at hbl
    rw [hbl]
    have hxRep_blk : block ℓ jStar.1 xRep = List.ofFn x₀ := by
      have := block_splitInput_symm hle (Function.update u.1 jStar x₀) u.2.1 jStar
      simpa [xRep] using this
    rw [hxRep_blk]
  -- Combine Step 1 and Step 2
  have htotal_split :
      (Finset.univ.filter fun z : (Fin ℓ → Bool) × (Fin R → Bool) =>
        let y := f (List.ofFn z.1)
        f (invertFn f c A coinsA k (ℓ, y, List.ofFn z.2)) ≠ y).card =
      ∑ x₀ : Fin ℓ → Bool,
        (Finset.univ.filter fun r : Fin R → Bool =>
          f (invertFn f c A coinsA k (ℓ, f (List.ofFn x₀), List.ofFn r)) ≠ f (List.ofFn x₀)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x₀ _ => ?_)
    rw [Finset.card_filter]
  have hdisj_BG : Disjoint Bad Good := by
    rw [Finset.disjoint_left]
    intro x₀ hB hG
    simp only [Bad, Good, Finset.mem_filter, Finset.mem_univ, true_and] at hB hG
    exact hG hB
  have hunion_BG : Bad ∪ Good = Finset.univ := by
    ext x₀
    simp only [Bad, Good, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hGood_le : (Good.card : ℚ) ≤ (2 : ℚ) ^ ℓ := by
    have : Good.card ≤ 2 ^ ℓ := by
      calc Good.card ≤ (Finset.univ : Finset (Fin ℓ → Bool)).card := Finset.card_le_univ _
        _ = 2 ^ ℓ := by simp
    exact_mod_cast this
  have hsum_q :
      ((Finset.univ.filter fun z : (Fin ℓ → Bool) × (Fin R → Bool) =>
        let y := f (List.ofFn z.1)
        f (invertFn f c A coinsA k (ℓ, y, List.ofFn z.2)) ≠ y).card : ℚ) / (2 : ℚ) ^ (ℓ + R) ≤
      (Bad.card : ℚ) / (2 : ℚ) ^ ℓ + (1 / 2 : ℚ) ^ ℓ := by
    rw [htotal_split, pow_add, ← div_div, Nat.cast_sum, Finset.sum_div]
    rw [← hunion_BG, Finset.sum_union hdisj_BG, add_div]
    apply add_le_add
    · have h1 :
          ∑ x₀ ∈ Bad,
            ((Finset.univ.filter fun r : Fin R → Bool =>
              f (invertFn f c A coinsA k (ℓ, f (List.ofFn x₀), List.ofFn r)) ≠
                f (List.ofFn x₀)).card : ℚ) / (2 : ℚ) ^ R ≤
          (Bad.card : ℚ) := by
        calc ∑ x₀ ∈ Bad, _
            ≤ ∑ _x₀ ∈ Bad, (1 : ℚ) := by
              refine Finset.sum_le_sum (fun x₀ _ => ?_)
              rw [div_le_one (by positivity)]
              have : (Finset.univ.filter fun r : Fin R → Bool =>
                  f (invertFn f c A coinsA k (ℓ, f (List.ofFn x₀), List.ofFn r)) ≠
                    f (List.ofFn x₀)).card ≤ 2 ^ R := by
                calc _ ≤ (Finset.univ : Finset (Fin R → Bool)).card := Finset.card_le_univ _
                  _ = 2 ^ R := by simp
              exact_mod_cast this
          _ = (Bad.card : ℚ) := by simp
      have hdiv_swap :
          (∑ x₀ ∈ Bad,
            ((Finset.univ.filter fun r : Fin R → Bool =>
              f (invertFn f c A coinsA k (ℓ, f (List.ofFn x₀), List.ofFn r)) ≠
                f (List.ofFn x₀)).card : ℚ) / (2 : ℚ) ^ ℓ) / (2 : ℚ) ^ R =
          (∑ x₀ ∈ Bad,
            ((Finset.univ.filter fun r : Fin R → Bool =>
              f (invertFn f c A coinsA k (ℓ, f (List.ofFn x₀), List.ofFn r)) ≠
                f (List.ofFn x₀)).card : ℚ) / (2 : ℚ) ^ R) / (2 : ℚ) ^ ℓ := by
        rw [← Finset.sum_div, ← Finset.sum_div, div_right_comm]
      rw [hdiv_swap]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    · have h2 :
          ∑ x₀ ∈ Good,
            ((Finset.univ.filter fun r : Fin R → Bool =>
              f (invertFn f c A coinsA k (ℓ, f (List.ofFn x₀), List.ofFn r)) ≠
                f (List.ofFn x₀)).card : ℚ) / (2 : ℚ) ^ R ≤
          (Good.card : ℚ) * (1 / 2 : ℚ) ^ ℓ := by
        calc ∑ x₀ ∈ Good, _
            ≤ ∑ _x₀ ∈ Good, (1 / 2 : ℚ) ^ ℓ := Finset.sum_le_sum hGood_fail
          _ = (Good.card : ℚ) * (1 / 2 : ℚ) ^ ℓ := by simp
      have hdiv_swap :
          (∑ x₀ ∈ Good,
            ((Finset.univ.filter fun r : Fin R → Bool =>
              f (invertFn f c A coinsA k (ℓ, f (List.ofFn x₀), List.ofFn r)) ≠
                f (List.ofFn x₀)).card : ℚ) / (2 : ℚ) ^ ℓ) / (2 : ℚ) ^ R =
          (∑ x₀ ∈ Good,
            ((Finset.univ.filter fun r : Fin R → Bool =>
              f (invertFn f c A coinsA k (ℓ, f (List.ofFn x₀), List.ofFn r)) ≠
                f (List.ofFn x₀)).card : ℚ) / (2 : ℚ) ^ R) / (2 : ℚ) ^ ℓ := by
        rw [← Finset.sum_div, ← Finset.sum_div, div_right_comm]
      rw [hdiv_swap]
      calc _ ≤ (Good.card : ℚ) * (1 / 2 : ℚ) ^ ℓ / (2 : ℚ) ^ ℓ :=
            div_le_div_of_nonneg_right h2 (by positivity)
        _ ≤ (2 : ℚ) ^ ℓ * (1 / 2 : ℚ) ^ ℓ / (2 : ℚ) ^ ℓ := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hGood_le (by positivity)
        _ = (1 / 2 : ℚ) ^ ℓ := by
            have hne : (2 : ℚ) ^ ℓ ≠ 0 := by positivity
            field_simp
  have hhalf_lt : (1 / 2 : ℚ) ^ ℓ < 1 / (2 * (ℓ : ℚ) ^ c) := by
    have hL2_q : (2 : ℚ) * (ℓ : ℚ) ^ c < (2 : ℚ) ^ ℓ := by exact_mod_cast hL2
    rw [one_div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hsum_half : 1 / (2 * (ℓ : ℚ) ^ c) + 1 / (2 * (ℓ : ℚ) ^ c) = 1 / (ℓ : ℚ) ^ c := by
    have hℓne : (ℓ : ℚ) ^ c ≠ 0 := by positivity
    field_simp
    ring
  linarith

/-- Full Yao security reduction: if `f` is weakly one-way against `invertFn`, then `gFn f c`
is strongly one-way against `(A, coinsA)`. -/
theorem yao_security (f : List Bool → List Bool) (c : ℕ)
    (A : ℕ × List Bool × List Bool → List Bool) (coinsA : Polynomial ℕ) (k : ℕ)
    (hweak_inv :
      ∃ N : ℕ, ∀ ℓ ≥ N,
        1 / (ℓ : ℚ) ^ c ≤
          ((Finset.univ.filter fun z : (Fin ℓ → Bool) × (Fin ((coinsFPoly c k coinsA).eval ℓ) → Bool) =>
            let y := f (List.ofFn z.1)
            f (invertFn f c A coinsA k (ℓ, y, List.ofFn z.2)) ≠ y).card : ℚ) /
            (2 : ℚ) ^ (ℓ + (coinsFPoly c k coinsA).eval ℓ)) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      ((Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coinsA.eval n) → Bool) =>
        let y := gFn f c (List.ofFn z.1)
        gFn f c (A (n, y, List.ofFn z.2)) = y).card : ℚ) / (2 : ℚ) ^ (n + coinsA.eval n) <
        1 / (n : ℚ) ^ k := by
  obtain ⟨Nw, hNw⟩ := hweak_inv
  obtain ⟨L1, hL1⟩ := exists_const_mul_pow_lt_two_pow (2 * 2 ^ k) ((c + 2) * k)
  obtain ⟨L2, hL2⟩ := exists_const_mul_pow_lt_two_pow 2 c
  set L := max (max Nw (max L1 L2)) 2
  refine ⟨max (blockCap c L) 1, by omega, fun n hn => ?_⟩
  have hn_cap : blockCap c L ≤ n := le_trans (le_max_left _ _) hn
  have hℓ_ge_L : L ≤ ℓOf c n := le_ℓOf_of_blockCap_le c n L hn_cap
  set ℓ := ℓOf c n
  have hℓ_ge_2 : 2 ≤ ℓ := le_trans (le_max_right _ _) hℓ_ge_L
  have hℓ_ge_Nw : Nw ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hℓ_ge_L
  have hℓ_ge_L1 : L1 ≤ ℓ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hℓ_ge_L
  have hℓ_ge_L2 : L2 ≤ ℓ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hℓ_ge_L
  have hbound1 : 2 * (nMax c ℓ) ^ k < 2 ^ ℓ := by
    have h1 := hL1 ℓ hℓ_ge_L1
    have heq : 2 * (nMax c ℓ) ^ k = (2 * 2 ^ k) * (ℓ + 1) ^ ((c + 2) * k) := by
      unfold nMax
      rw [blockCap_eq, mul_pow, ← pow_mul, mul_assoc]
    rw [heq]; exact h1
  have hbound2 : 2 * ℓ ^ c < 2 ^ ℓ := by
    have h2 := hL2 ℓ hℓ_ge_L2
    calc 2 * ℓ ^ c ≤ 2 * (ℓ + 1) ^ c :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.le_succ ℓ) c)
      _ < 2 ^ ℓ := h2
  by_contra hnot
  push Not at hnot
  have hlt := yao_fail_prob_lt f c A coinsA k hℓ_ge_2 hbound1 hbound2 hnot
  have hge := hNw ℓ hℓ_ge_Nw
  linarith

end YaoProb

end YaoOWF



namespace YaoSProg

open Turing StateTransition

/-! ## Section A: `EvalsToInTime` & Output Length Bound Helpers -/

lemma evalsToInTime_poly_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [Polynomial.eval_add]
      exact Nat.add_le_add ihp ihq
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

def evalsToInTime_refl {σ : Type*} {f : σ → Option σ} (a : σ) :
    EvalsToInTime f a (some a) 0 where
  steps := 0
  evals_in_steps := rfl
  steps_le_m := le_rfl

def evalsToInTime_step {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m : ℕ}
    (hstep : f a = some b) (hrest : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) where
  steps := hrest.steps + 1
  evals_in_steps := by
    rw [Function.iterate_succ_apply]
    change (flip bind f)^[hrest.steps] (f a) = c
    rw [hstep]
    exact hrest.evals_in_steps
  steps_le_m := Nat.add_le_add_right hrest.steps_le_m 1

def evalsToInTime_one {σ : Type*} {f : σ → Option σ} {a b : σ} (hstep : f a = some b) :
    EvalsToInTime f a (some b) 1 :=
  evalsToInTime_step hstep (evalsToInTime_refl b)

def evalsToInTime_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b c m₂) :
    EvalsToInTime f a c (m₁ + m₂) where
  steps := h₁.steps + h₂.steps
  evals_in_steps := by
    rw [Nat.add_comm, Function.iterate_add_apply, h₁.evals_in_steps]
    exact h₂.evals_in_steps
  steps_le_m := Nat.add_le_add h₁.steps_le_m h₂.steps_le_m

def evalsToInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a c m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a c m₂ where
  steps := h.steps
  evals_in_steps := h.evals_in_steps
  steps_le_m := le_trans h.steps_le_m hle

lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact iterate_bind_none f n

def stmtMaxPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxPushes q
  | .peek _ _ q => stmtMaxPushes q
  | .pop _ _ q => stmtMaxPushes q
  | .load _ q => stmtMaxPushes q
  | .branch _ q₁ q₂ => max (stmtMaxPushes q₁) (stmtMaxPushes q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih v (Function.update S k' (f v :: S k'))
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_cons] at h1; omega
      · simp only [Function.update_of_ne hk] at h1; omega
  | peek k' f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v (S k').head?) S
  | pop k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_tail] at h1; omega
      · simp only [Function.update_of_ne hk] at h1; omega
  | load f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [TM2.stepAux, stmtMaxPushes]
      cases f v
      · simp only [cond_false]; have := ih₂ v S; omega
      · simp only [cond_true]; have := ih₁ v S; omega
  | goto f => simp [TM2.stepAux, stmtMaxPushes]
  | halt => simp [TM2.stepAux, stmtMaxPushes]

def tmMaxPushes (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup fun l : tm.Λ => stmtMaxPushes (tm.m l)

lemma iterate_step_stk_length_le (tm : FinTM2) (k : tm.K) :
    ∀ (steps : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[steps] (some c) = some c' →
      (c'.stk k).length ≤ (c.stk k).length + steps * tmMaxPushes tm
  | 0, c, c', h => by
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst h; simp
  | steps + 1, ⟨cl, cv, cs⟩, c', h => by
      rw [Function.iterate_succ_apply] at h
      change (flip bind tm.step)^[steps] (tm.step ⟨cl, cv, cs⟩) = some c' at h
      cases cl with
      | none =>
          have hstep : tm.step ⟨none, cv, cs⟩ = none := rfl
          rw [hstep, iterate_bind_none] at h; nomatch h
      | some l =>
          have hstep : tm.step ⟨some l, cv, cs⟩ = some (TM2.stepAux (tm.m l) cv cs) := rfl
          rw [hstep] at h
          have hih := iterate_step_stk_length_le tm k steps (TM2.stepAux (tm.m l) cv cs) c' h
          have hone := stepAux_stk_length_le (tm.m l) cv cs k
          have hmax : stmtMaxPushes (tm.m l) ≤ tmMaxPushes tm := by
            unfold tmMaxPushes
            exact Finset.le_sup (f := fun l : tm.Λ => stmtMaxPushes (tm.m l))
              (@Finset.mem_univ tm.Λ tm.ΛFin l)
          calc (c'.stk k).length
              ≤ ((TM2.stepAux (tm.m l) cv cs).stk k).length + steps * tmMaxPushes tm := hih
            _ ≤ (cs k).length + stmtMaxPushes (tm.m l) + steps * tmMaxPushes tm :=
                Nat.add_le_add_right hone _
            _ ≤ (cs k).length + tmMaxPushes tm + steps * tmMaxPushes tm :=
                Nat.add_le_add_right (Nat.add_le_add_left hmax _) _
            _ = (cs k).length + (steps + 1) * tmMaxPushes tm := by rw [Nat.succ_mul]; omega

noncomputable def tmOutputPoly {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ}
    {f : α → β} (h : TM2ComputableInPolyTime eα eβ f) : Polynomial ℕ :=
  Polynomial.X + h.time * Polynomial.C (tmMaxPushes h.tm)

private lemma initList_stk_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  unfold initList; dsimp only; split_ifs with hk
  · cases hk; exact le_rfl
  · exact Nat.zero_le _

lemma tmOutput_length_le {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ}
    {f : α → β} (h : TM2ComputableInPolyTime eα eβ f) (a : α) :
    (eβ (f a)).length ≤ (tmOutputPoly h).eval (eα a).length := by
  have hout := h.outputsFun a
  have hlen := iterate_step_stk_length_le h.tm h.tm.k₁ hout.steps
    (initList h.tm (List.map h.inputAlphabet.invFun (eα a)))
    (haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a))))
    hout.evals_in_steps
  have hhalt : ((haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a)))).stk h.tm.k₁).length =
      (eβ (f a)).length := by simp [haltList]
  have hinit : ((initList h.tm (List.map h.inputAlphabet.invFun (eα a))).stk h.tm.k₁).length ≤
      (eα a).length := by
    simpa using initList_stk_length_le h.tm (List.map h.inputAlphabet.invFun (eα a)) h.tm.k₁
  rw [hhalt] at hlen
  have hmul : hout.steps * tmMaxPushes h.tm ≤ h.time.eval (eα a).length * tmMaxPushes h.tm :=
    Nat.mul_le_mul_right _ hout.steps_le_m
  simp only [tmOutputPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  omega

/-! ## Section B: Structured Multi-Stack Program (`SProg`) Compiler to `FinTM2` -/

def encTuple (p : ℕ × List Bool × List Bool) : List (Option Bool) :=
  List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some

inductive SProg (N : ℕ) : Type
  | nop : SProg N
  | push (k : Fin N) (a : Option Bool) : SProg N
  | pop (k : Fin N) : SProg N
  | seq (p₁ p₂ : SProg N) : SProg N
  | branch (k : Fin N) (pNil pNone pFalse pTrue : SProg N) : SProg N
  | whileNE (k : Fin N) (body : SProg N) : SProg N
  | call1 (inK outK : Fin N) : SProg N
  | call2 (inK outK : Fin N) : SProg N

def PLab {N : ℕ} : SProg N → Type
  | .nop => Unit
  | .push _ _ => Unit
  | .pop _ => Unit
  | .seq p₁ p₂ => PLab p₁ ⊕ PLab p₂
  | .branch _ p₀ p₁ p₂ p₃ => Unit ⊕ (PLab p₀ ⊕ PLab p₁) ⊕ (PLab p₂ ⊕ PLab p₃)
  | .whileNE _ body => Unit ⊕ PLab body
  | .call1 _ _ => Fin 4
  | .call2 _ _ => Fin 4

@[instance_reducible] def PLab.fintype {N : ℕ} : (p : SProg N) → Fintype (PLab p)
  | .nop => inferInstanceAs (Fintype Unit)
  | .push _ _ => inferInstanceAs (Fintype Unit)
  | .pop _ => inferInstanceAs (Fintype Unit)
  | .seq p₁ p₂ => @instFintypeSum _ _ (PLab.fintype p₁) (PLab.fintype p₂)
  | .branch _ p₀ p₁ p₂ p₃ =>
      letI := PLab.fintype p₀
      letI := PLab.fintype p₁
      letI := PLab.fintype p₂
      letI := PLab.fintype p₃
      inferInstanceAs (Fintype (Unit ⊕ (PLab p₀ ⊕ PLab p₁) ⊕ (PLab p₂ ⊕ PLab p₃)))
  | .whileNE _ body =>
      letI := PLab.fintype body
      inferInstanceAs (Fintype (Unit ⊕ PLab body))
  | .call1 _ _ => inferInstanceAs (Fintype (Fin 4))
  | .call2 _ _ => inferInstanceAs (Fintype (Fin 4))

def PLab.entry {N : ℕ} : (p : SProg N) → PLab p
  | .nop => ()
  | .push _ _ => ()
  | .pop _ => ()
  | .seq p₁ _ => .inl (PLab.entry p₁)
  | .branch _ _ _ _ _ => .inl ()
  | .whileNE _ _ => .inl ()
  | .call1 _ _ => (0 : Fin 4)
  | .call2 _ _ => (0 : Fin 4)

inductive HStk (N : ℕ) (K₁ K₂ : Type) : Type
  | inK : HStk N K₁ K₂
  | outK : HStk N K₁ K₂
  | revK : HStk N K₁ K₂
  | user : Fin N → HStk N K₁ K₂
  | m1 : K₁ → HStk N K₁ K₂
  | m2 : K₂ → HStk N K₁ K₂
  deriving DecidableEq

def HStk.equivSum (N : ℕ) (K₁ K₂ : Type) :
    HStk N K₁ K₂ ≃ Fin 3 ⊕ Fin N ⊕ K₁ ⊕ K₂ where
  toFun
    | .inK => .inl 0
    | .outK => .inl 1
    | .revK => .inl 2
    | .user i => .inr (.inl i)
    | .m1 k => .inr (.inr (.inl k))
    | .m2 k => .inr (.inr (.inr k))
  invFun
    | .inl ⟨0, _⟩ => .inK
    | .inl ⟨1, _⟩ => .outK
    | .inl ⟨2, _⟩ => .revK
    | .inr (.inl i) => .user i
    | .inr (.inr (.inl k)) => .m1 k
    | .inr (.inr (.inr k)) => .m2 k
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (i | i | k | k)
    · fin_cases i <;> rfl
    · rfl
    · rfl
    · rfl

@[instance_reducible] def HStk.fintype (N : ℕ) (K₁ K₂ : Type) [Fintype K₁] [Fintype K₂] : Fintype (HStk N K₁ K₂) :=
  Fintype.ofEquiv _ (HStk.equivSum N K₁ K₂).symm

abbrev HΓ (αΓ : Type) (N : ℕ) (M₁ M₂ : FinTM2) : HStk N M₁.K M₂.K → Type
  | .inK => αΓ
  | .outK => Bool
  | .revK => Option Bool
  | .user _ => Option Bool
  | .m1 k => M₁.Γ k
  | .m2 k => M₂.Γ k

inductive HLab (N : ℕ) (p : SProg N) (Λ₁ Λ₂ : Type) : Type
  | loadRev : HLab N p Λ₁ Λ₂
  | loadUser0 : HLab N p Λ₁ Λ₂
  | prog : PLab p → HLab N p Λ₁ Λ₂
  | outRev : HLab N p Λ₁ Λ₂
  | outFinal : HLab N p Λ₁ Λ₂
  | clearUser : Fin N → HLab N p Λ₁ Λ₂
  | done : HLab N p Λ₁ Λ₂
  | m1 : Λ₁ → HLab N p Λ₁ Λ₂
  | m2 : Λ₂ → HLab N p Λ₁ Λ₂

def HLab.equivSum (N : ℕ) (p : SProg N) (Λ₁ Λ₂ : Type) :
    HLab N p Λ₁ Λ₂ ≃ Fin 5 ⊕ PLab p ⊕ Fin N ⊕ Λ₁ ⊕ Λ₂ where
  toFun
    | .loadRev => .inl 0
    | .loadUser0 => .inl 1
    | .outRev => .inl 2
    | .outFinal => .inl 3
    | .done => .inl 4
    | .prog l => .inr (.inl l)
    | .clearUser i => .inr (.inr (.inl i))
    | .m1 l => .inr (.inr (.inr (.inl l)))
    | .m2 l => .inr (.inr (.inr (.inr l)))
  invFun
    | .inl ⟨0, _⟩ => .loadRev
    | .inl ⟨1, _⟩ => .loadUser0
    | .inl ⟨2, _⟩ => .outRev
    | .inl ⟨3, _⟩ => .outFinal
    | .inl ⟨4, _⟩ => .done
    | .inr (.inl l) => .prog l
    | .inr (.inr (.inl i)) => .clearUser i
    | .inr (.inr (.inr (.inl l))) => .m1 l
    | .inr (.inr (.inr (.inr l))) => .m2 l
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (i | l | i | l | l)
    · fin_cases i <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl

@[instance_reducible] def HLab.fintype (N : ℕ) (p : SProg N) (Λ₁ Λ₂ : Type) [Fintype Λ₁] [Fintype Λ₂] :
    Fintype (HLab N p Λ₁ Λ₂) :=
  letI := PLab.fintype p
  Fintype.ofEquiv _ (HLab.equivSum N p Λ₁ Λ₂).symm

abbrev HState {N : ℕ} (p : SProg N) (M₁ M₂ : FinTM2) : Type :=
  Option (Option Bool) × Option (PLab p) × M₁.σ × M₂.σ

def mkHStk {N : ℕ} {αΓ : Type} {M₁ M₂ : FinTM2}
    (inL : List αΓ) (outL : List Bool) (revL : List (Option Bool))
    (S : Fin N → List (Option Bool))
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ k : HStk N M₁.K M₂.K, List (HΓ αΓ N M₁ M₂ k)
  | .inK => inL
  | .outK => outL
  | .revK => revL
  | .user i => S i
  | .m1 k => S₁ k
  | .m2 k => S₂ k

section MkHStkUpdates

variable {N : ℕ} {αΓ : Type} {M₁ M₂ : FinTM2}

lemma update_mkHStk_inK (inL inL' : List αΓ) (outL : List Bool) (revL : List (Option Bool))
    (S : Fin N → List (Option Bool)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkHStk (αΓ := αΓ) (M₁ := M₁) (M₂ := M₂) inL outL revL S S₁ S₂) .inK inL' =
      mkHStk inL' outL revL S S₁ S₂ := by
  funext k; cases k <;> simp [mkHStk, Function.update]

lemma update_mkHStk_outK (inL : List αΓ) (outL outL' : List Bool) (revL : List (Option Bool))
    (S : Fin N → List (Option Bool)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkHStk (αΓ := αΓ) (M₁ := M₁) (M₂ := M₂) inL outL revL S S₁ S₂) .outK outL' =
      mkHStk inL outL' revL S S₁ S₂ := by
  funext k; cases k <;> simp [mkHStk, Function.update]

lemma update_mkHStk_revK (inL : List αΓ) (outL : List Bool) (revL revL' : List (Option Bool))
    (S : Fin N → List (Option Bool)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkHStk (αΓ := αΓ) (M₁ := M₁) (M₂ := M₂) inL outL revL S S₁ S₂) .revK revL' =
      mkHStk inL outL revL' S S₁ S₂ := by
  funext k; cases k <;> simp [mkHStk, Function.update]

lemma update_mkHStk_user (inL : List αΓ) (outL : List Bool) (revL : List (Option Bool))
    (S : Fin N → List (Option Bool)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (i : Fin N) (l : List (Option Bool)) :
    Function.update (mkHStk (αΓ := αΓ) (M₁ := M₁) (M₂ := M₂) inL outL revL S S₁ S₂) (.user i) l =
      mkHStk inL outL revL (Function.update S i l) S₁ S₂ := by
  funext k; cases k with
  | user j =>
      by_cases h : j = i
      · subst h; simp [mkHStk, Function.update]
      · simp [mkHStk, Function.update, h]
  | _ => simp [mkHStk, Function.update]

lemma update_mkHStk_m1 (inL : List αΓ) (outL : List Bool) (revL : List (Option Bool))
    (S : Fin N → List (Option Bool)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₁.K) (l : List (M₁.Γ k)) :
    Function.update (mkHStk (αΓ := αΓ) (M₁ := M₁) (M₂ := M₂) inL outL revL S S₁ S₂) (.m1 k) l =
      mkHStk inL outL revL S (Function.update S₁ k l) S₂ := by
  funext x; cases x with
  | m1 k' =>
      by_cases h : k' = k
      · subst h; simp [mkHStk, Function.update]
      · simp [mkHStk, Function.update, h]
  | _ => simp [mkHStk, Function.update]

lemma update_mkHStk_m2 (inL : List αΓ) (outL : List Bool) (revL : List (Option Bool))
    (S : Fin N → List (Option Bool)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₂.K) (l : List (M₂.Γ k)) :
    Function.update (mkHStk (αΓ := αΓ) (M₁ := M₁) (M₂ := M₂) inL outL revL S S₁ S₂) (.m2 k) l =
      mkHStk inL outL revL S S₁ (Function.update S₂ k l) := by
  funext x; cases x with
  | m2 k' =>
      by_cases h : k' = k
      · subst h; simp [mkHStk, Function.update]
      · simp [mkHStk, Function.update, h]
  | _ => simp [mkHStk, Function.update]

end MkHStkUpdates

/-! ### Embedding `M₁` and `M₂` into the host machine -/

def embedStmtM1 {N : ℕ} {αΓ : Type} {pTop : SProg N} {M₁ M₂ : FinTM2} :
    TM2.Stmt M₁.Γ M₁.Λ M₁.σ →
      TM2.Stmt (HΓ αΓ N M₁ M₂) (HLab N pTop M₁.Λ M₂.Λ) (HState pTop M₁ M₂)
  | .push k f q => .push (.m1 k) (fun st => f st.2.2.1) (embedStmtM1 q)
  | .peek k f q => .peek (.m1 k) (fun st o => (st.1, st.2.1, f st.2.2.1 o, st.2.2.2)) (embedStmtM1 q)
  | .pop k f q => .pop (.m1 k) (fun st o => (st.1, st.2.1, f st.2.2.1 o, st.2.2.2)) (embedStmtM1 q)
  | .load f q => .load (fun st => (st.1, st.2.1, f st.2.2.1, st.2.2.2)) (embedStmtM1 q)
  | .branch f q₁ q₂ => .branch (fun st => f st.2.2.1) (embedStmtM1 q₁) (embedStmtM1 q₂)
  | .goto f => .goto (fun st => .m1 (f st.2.2.1))
  | .halt => .goto (fun st => .prog (st.2.1.getD (PLab.entry pTop)))

def embedStmtM2 {N : ℕ} {αΓ : Type} {pTop : SProg N} {M₁ M₂ : FinTM2} :
    TM2.Stmt M₂.Γ M₂.Λ M₂.σ →
      TM2.Stmt (HΓ αΓ N M₁ M₂) (HLab N pTop M₁.Λ M₂.Λ) (HState pTop M₁ M₂)
  | .push k f q => .push (.m2 k) (fun st => f st.2.2.2) (embedStmtM2 q)
  | .peek k f q => .peek (.m2 k) (fun st o => (st.1, st.2.1, st.2.2.1, f st.2.2.2 o)) (embedStmtM2 q)
  | .pop k f q => .pop (.m2 k) (fun st o => (st.1, st.2.1, st.2.2.1, f st.2.2.2 o)) (embedStmtM2 q)
  | .load f q => .load (fun st => (st.1, st.2.1, st.2.2.1, f st.2.2.2)) (embedStmtM2 q)
  | .branch f q₁ q₂ => .branch (fun st => f st.2.2.2) (embedStmtM2 q₁) (embedStmtM2 q₂)
  | .goto f => .goto (fun st => .m2 (f st.2.2.2))
  | .halt => .goto (fun st => .prog (st.2.1.getD (PLab.entry pTop)))

lemma stepAux_embedStmtM1 {N : ℕ} {αΓ : Type} {pTop : SProg N} {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (buf : Option (Option Bool)) (retReg : Option (PLab pTop))
    (v₁ : M₁.σ) (v₂ : M₂.σ)
    (inL : List αΓ) (outL : List Bool) (revL : List (Option Bool))
    (S : Fin N → List (Option Bool)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₁ S₁
    TM2.stepAux (embedStmtM1 (αΓ := αΓ) (pTop := pTop) (M₂ := M₂) q)
        (buf, retReg, v₁, v₂) (mkHStk inL outL revL S S₁ S₂) =
      ⟨some (r.l.elim (.prog (retReg.getD (PLab.entry pTop))) .m1),
        (buf, retReg, r.var, v₂), mkHStk inL outL revL S r.stk S₂⟩ := by
  induction q generalizing v₁ S₁ with
  | push k f q ih =>
      simp only [embedStmtM1, TM2.stepAux, mkHStk]
      erw [update_mkHStk_m1]
      exact ih v₁ (Function.update S₁ k (f v₁ :: S₁ k))
  | peek k f q ih =>
      simp only [embedStmtM1, TM2.stepAux, mkHStk]
      exact ih (f v₁ (S₁ k).head?) S₁
  | pop k f q ih =>
      simp only [embedStmtM1, TM2.stepAux, mkHStk]
      erw [update_mkHStk_m1]
      exact ih (f v₁ (S₁ k).head?) (Function.update S₁ k (S₁ k).tail)
  | load f q ih =>
      simp only [embedStmtM1, TM2.stepAux]
      exact ih (f v₁) S₁
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedStmtM1, TM2.stepAux]
      cases f v₁
      · exact ih₂ v₁ S₁
      · exact ih₁ v₁ S₁
  | goto f => simp [embedStmtM1, TM2.stepAux]
  | halt => simp [embedStmtM1, TM2.stepAux]

lemma stepAux_embedStmtM2 {N : ℕ} {αΓ : Type} {pTop : SProg N} {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (buf : Option (Option Bool)) (retReg : Option (PLab pTop))
    (v₁ : M₁.σ) (v₂ : M₂.σ)
    (inL : List αΓ) (outL : List Bool) (revL : List (Option Bool))
    (S : Fin N → List (Option Bool)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₂ S₂
    TM2.stepAux (embedStmtM2 (αΓ := αΓ) (pTop := pTop) (M₁ := M₁) q)
        (buf, retReg, v₁, v₂) (mkHStk inL outL revL S S₁ S₂) =
      ⟨some (r.l.elim (.prog (retReg.getD (PLab.entry pTop))) .m2),
        (buf, retReg, v₁, r.var), mkHStk inL outL revL S S₁ r.stk⟩ := by
  induction q generalizing v₂ S₂ with
  | push k f q ih =>
      simp only [embedStmtM2, TM2.stepAux, mkHStk]
      erw [update_mkHStk_m2]
      exact ih v₂ (Function.update S₂ k (f v₂ :: S₂ k))
  | peek k f q ih =>
      simp only [embedStmtM2, TM2.stepAux, mkHStk]
      exact ih (f v₂ (S₂ k).head?) S₂
  | pop k f q ih =>
      simp only [embedStmtM2, TM2.stepAux, mkHStk]
      erw [update_mkHStk_m2]
      exact ih (f v₂ (S₂ k).head?) (Function.update S₂ k (S₂ k).tail)
  | load f q ih =>
      simp only [embedStmtM2, TM2.stepAux]
      exact ih (f v₂) S₂
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedStmtM2, TM2.stepAux]
      cases f v₂
      · exact ih₂ v₂ S₂
      · exact ih₁ v₂ S₂
  | goto f => simp [embedStmtM2, TM2.stepAux]
  | halt => simp [embedStmtM2, TM2.stepAux]

lemma iterate_step_embedM1 {N : ℕ} {αΓ : Type} {pTop : SProg N} {M₁ M₂ : FinTM2}
    (m_host : HLab N pTop M₁.Λ M₂.Λ →
      TM2.Stmt (HΓ αΓ N M₁ M₂) (HLab N pTop M₁.Λ M₂.Λ) (HState pTop M₁ M₂))
    (hm : ∀ l : M₁.Λ, m_host (.m1 l) = embedStmtM1 (M₁.m l))
    (buf : Option (Option Bool)) (retLab : PLab pTop) (v₂ : M₂.σ)
    (inL : List αΓ) (outL : List Bool) (revL : List (Option Bool))
    (S : Fin N → List (Option Bool)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ (steps : ℕ) (l : M₁.Λ) (v₁ v₁' : M₁.σ) (S₁ S₁' : ∀ k, List (M₁.Γ k)),
      (flip bind M₁.step)^[steps] (some ⟨some l, v₁, S₁⟩) = some ⟨none, v₁', S₁'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.m1 l), (buf, some retLab, v₁, v₂), mkHStk inL outL revL S S₁ S₂⟩) =
        some ⟨some (.prog retLab), (buf, some retLab, v₁', v₂), mkHStk inL outL revL S S₁' S₂⟩ := by
  intro steps
  induction steps with
  | zero => intro l v₁ v₁' S₁ S₁' h; simp only [Function.iterate_zero_apply] at h; cases h
  | succ steps ih =>
      intro l v₁ v₁' S₁ S₁' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M₁.step)^[steps] (M₁.step ⟨some l, v₁, S₁⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.m1 l), (buf, some retLab, v₁, v₂), mkHStk inL outL revL S S₁ S₂⟩) = _
      have hM : M₁.step ⟨some l, v₁, S₁⟩ = some (TM2.stepAux (M₁.m l) v₁ S₁) := rfl
      have hH : TM2.step m_host ⟨some (.m1 l), (buf, some retLab, v₁, v₂), mkHStk inL outL revL S S₁ S₂⟩ =
          some (TM2.stepAux (embedStmtM1 (M₁.m l)) (buf, some retLab, v₁, v₂)
            (mkHStk inL outL revL S S₁ S₂)) := by simp [TM2.step, hm]
      rw [hM] at h
      rw [hH, stepAux_embedStmtM1]
      rcases hr : TM2.stepAux (M₁.m l) v₁ S₁ with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
              rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M₁.step)^[steps'] (M₁.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₁.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h; nomatch h
      | some l' => exact ih l' rv v₁' rs S₁' h

lemma iterate_step_embedM2 {N : ℕ} {αΓ : Type} {pTop : SProg N} {M₁ M₂ : FinTM2}
    (m_host : HLab N pTop M₁.Λ M₂.Λ →
      TM2.Stmt (HΓ αΓ N M₁ M₂) (HLab N pTop M₁.Λ M₂.Λ) (HState pTop M₁ M₂))
    (hm : ∀ l : M₂.Λ, m_host (.m2 l) = embedStmtM2 (M₂.m l))
    (buf : Option (Option Bool)) (retLab : PLab pTop) (v₁ : M₁.σ)
    (inL : List αΓ) (outL : List Bool) (revL : List (Option Bool))
    (S : Fin N → List (Option Bool)) (S₁ : ∀ k, List (M₁.Γ k)) :
    ∀ (steps : ℕ) (l : M₂.Λ) (v₂ v₂' : M₂.σ) (S₂ S₂' : ∀ k, List (M₂.Γ k)),
      (flip bind M₂.step)^[steps] (some ⟨some l, v₂, S₂⟩) = some ⟨none, v₂', S₂'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.m2 l), (buf, some retLab, v₁, v₂), mkHStk inL outL revL S S₁ S₂⟩) =
        some ⟨some (.prog retLab), (buf, some retLab, v₁, v₂'), mkHStk inL outL revL S S₁ S₂'⟩ := by
  intro steps
  induction steps with
  | zero => intro l v₂ v₂' S₂ S₂' h; simp only [Function.iterate_zero_apply] at h; cases h
  | succ steps ih =>
      intro l v₂ v₂' S₂ S₂' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M₂.step)^[steps] (M₂.step ⟨some l, v₂, S₂⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.m2 l), (buf, some retLab, v₁, v₂), mkHStk inL outL revL S S₁ S₂⟩) = _
      have hM : M₂.step ⟨some l, v₂, S₂⟩ = some (TM2.stepAux (M₂.m l) v₂ S₂) := rfl
      have hH : TM2.step m_host ⟨some (.m2 l), (buf, some retLab, v₁, v₂), mkHStk inL outL revL S S₁ S₂⟩ =
          some (TM2.stepAux (embedStmtM2 (M₂.m l)) (buf, some retLab, v₁, v₂)
            (mkHStk inL outL revL S S₁ S₂)) := by simp [TM2.step, hm]
      rw [hM] at h
      rw [hH, stepAux_embedStmtM2]
      rcases hr : TM2.stepAux (M₂.m l) v₂ S₂ with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
              rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M₂.step)^[steps'] (M₂.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₂.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h; nomatch h
      | some l' => exact ih l' rv v₂' rs S₂' h

/-! ### Compiling `SProg N` into `TM2.Stmt` -/

def compileStmt {N : ℕ} {αΓ : Type} {pTop : SProg N} {M₁ M₂ : FinTM2}
    (e₁In : M₁.Γ M₁.k₀ ≃ Bool) (e₁Out : M₁.Γ M₁.k₁ ≃ Bool)
    (e₂In : M₂.Γ M₂.k₀ ≃ Option Bool) (e₂Out : M₂.Γ M₂.k₁ ≃ Bool) :
    (p : SProg N) → HLab N pTop M₁.Λ M₂.Λ → (PLab p → PLab pTop) → PLab p →
      TM2.Stmt (HΓ αΓ N M₁ M₂) (HLab N pTop M₁.Λ M₂.Λ) (HState pTop M₁ M₂)
  | .nop, retHost, _, _ => .goto (fun _ => retHost)
  | .push k a, retHost, _, _ => .push (.user k) (fun _ => a) (.goto (fun _ => retHost))
  | .pop k, retHost, _, _ => .pop (.user k) (fun st _ => st) (.goto (fun _ => retHost))
  | .seq p₁ p₂, _retHost, emb, .inl l =>
      compileStmt e₁In e₁Out e₂In e₂Out p₁ (.prog (emb (.inr (PLab.entry p₂))))
        (fun x => emb (.inl x)) l
  | .seq _ p₂, retHost, emb, .inr l =>
      compileStmt e₁In e₁Out e₂In e₂Out p₂ retHost (fun x => emb (.inr x)) l
  | .branch k p₀ p₁ p₂ p₃, _, emb, .inl () =>
      .peek (.user k) (fun st o => (o, st.2))
        (.branch (fun st => st.1.isNone)
          (.goto (fun _ => .prog (emb (.inr (.inl (.inl (PLab.entry p₀)))))))
          (.branch (fun st => (st.1.getD none).isNone)
            (.goto (fun _ => .prog (emb (.inr (.inl (.inr (PLab.entry p₁)))))))
            (.branch (fun st => (st.1.getD none).getD false)
              (.goto (fun _ => .prog (emb (.inr (.inr (.inr (PLab.entry p₃)))))))
              (.goto (fun _ => .prog (emb (.inr (.inr (.inl (PLab.entry p₂))))))))))
  | .branch _ p₀ _ _ _, retHost, emb, .inr (.inl (.inl l)) =>
      compileStmt e₁In e₁Out e₂In e₂Out p₀ retHost (fun x => emb (.inr (.inl (.inl x)))) l
  | .branch _ _ p₁ _ _, retHost, emb, .inr (.inl (.inr l)) =>
      compileStmt e₁In e₁Out e₂In e₂Out p₁ retHost (fun x => emb (.inr (.inl (.inr x)))) l
  | .branch _ _ _ p₂ _, retHost, emb, .inr (.inr (.inl l)) =>
      compileStmt e₁In e₁Out e₂In e₂Out p₂ retHost (fun x => emb (.inr (.inr (.inl x)))) l
  | .branch _ _ _ _ p₃, retHost, emb, .inr (.inr (.inr l)) =>
      compileStmt e₁In e₁Out e₂In e₂Out p₃ retHost (fun x => emb (.inr (.inr (.inr x)))) l
  | .whileNE k body, retHost, emb, .inl () =>
      .peek (.user k) (fun st o => (o, st.2))
        (.branch (fun st => st.1.isSome)
          (.goto (fun _ => .prog (emb (.inr (PLab.entry body)))))
          (.goto (fun _ => retHost)))
  | .whileNE _ body, _, emb, .inr l =>
      compileStmt e₁In e₁Out e₂In e₂Out body (.prog (emb (.inl ())))
        (fun x => emb (.inr x)) l
  | .call1 inK _, _, emb, ⟨0, _⟩ =>
      .pop (.user inK) (fun st o => (o, st.2))
        (.branch (fun st => st.1.isSome)
          (.push .revK (fun st => st.1.getD none) (.goto (fun _ => .prog (emb (0 : Fin 4)))))
          (.goto (fun _ => .prog (emb (1 : Fin 4)))))
  | .call1 _ _, _, emb, ⟨1, _⟩ =>
      .pop .revK (fun st o => (o, st.2))
        (.branch (fun st => st.1.isSome)
          (.push (.m1 M₁.k₀) (fun st => e₁In.invFun ((st.1.getD none).getD false))
            (.goto (fun _ => .prog (emb (1 : Fin 4)))))
          (.load (fun st => (st.1, some (emb (2 : Fin 4)), st.2.2))
            (.goto (fun _ => .m1 M₁.main))))
  | .call1 _ _, _, emb, ⟨2, _⟩ =>
      .pop (.m1 M₁.k₁) (fun st o => (o.map (fun sym => some (e₁Out sym)), st.2))
        (.branch (fun st => st.1.isSome)
          (.push .revK (fun st => st.1.getD none) (.goto (fun _ => .prog (emb (2 : Fin 4)))))
          (.goto (fun _ => .prog (emb (3 : Fin 4)))))
  | .call1 _ outK, retHost, emb, ⟨3, _⟩ =>
      .pop .revK (fun st o => (o, st.2))
        (.branch (fun st => st.1.isSome)
          (.push (.user outK) (fun st => st.1.getD none) (.goto (fun _ => .prog (emb (3 : Fin 4)))))
          (.goto (fun _ => retHost)))
  | .call2 inK _, _, emb, ⟨0, _⟩ =>
      .pop (.user inK) (fun st o => (o, st.2))
        (.branch (fun st => st.1.isSome)
          (.push .revK (fun st => st.1.getD none) (.goto (fun _ => .prog (emb (0 : Fin 4)))))
          (.goto (fun _ => .prog (emb (1 : Fin 4)))))
  | .call2 _ _, _, emb, ⟨1, _⟩ =>
      .pop .revK (fun st o => (o, st.2))
        (.branch (fun st => st.1.isSome)
          (.push (.m2 M₂.k₀) (fun st => e₂In.invFun (st.1.getD none))
            (.goto (fun _ => .prog (emb (1 : Fin 4)))))
          (.load (fun st => (st.1, some (emb (2 : Fin 4)), st.2.2))
            (.goto (fun _ => .m2 M₂.main))))
  | .call2 _ _, _, emb, ⟨2, _⟩ =>
      .pop (.m2 M₂.k₁) (fun st o => (o.map (fun sym => some (e₂Out sym)), st.2))
        (.branch (fun st => st.1.isSome)
          (.push .revK (fun st => st.1.getD none) (.goto (fun _ => .prog (emb (2 : Fin 4)))))
          (.goto (fun _ => .prog (emb (3 : Fin 4)))))
  | .call2 _ outK, retHost, emb, ⟨3, _⟩ =>
      .pop .revK (fun st o => (o, st.2))
        (.branch (fun st => st.1.isSome)
          (.push (.user outK) (fun st => st.1.getD none) (.goto (fun _ => .prog (emb (3 : Fin 4)))))
          (.goto (fun _ => retHost)))

def hostProg {N : ℕ} (hN : 2 ≤ N) {αΓ : Type} (toOpt : αΓ → Option Bool)
    (pTop : SProg N) {M₁ M₂ : FinTM2}
    (e₁In : M₁.Γ M₁.k₀ ≃ Bool) (e₁Out : M₁.Γ M₁.k₁ ≃ Bool)
    (e₂In : M₂.Γ M₂.k₀ ≃ Option Bool) (e₂Out : M₂.Γ M₂.k₁ ≃ Bool) :
    HLab N pTop M₁.Λ M₂.Λ →
      TM2.Stmt (HΓ αΓ N M₁ M₂) (HLab N pTop M₁.Λ M₂.Λ) (HState pTop M₁ M₂)
  | .loadRev =>
      .pop .inK (fun st o => (o.map toOpt, st.2))
        (.branch (fun st => st.1.isSome)
          (.push .revK (fun st => st.1.getD none) (.goto (fun _ => .loadRev)))
          (.goto (fun _ => .loadUser0)))
  | .loadUser0 =>
      .pop .revK (fun st o => (o, st.2))
        (.branch (fun st => st.1.isSome)
          (.push (.user ⟨0, by omega⟩) (fun st => st.1.getD none) (.goto (fun _ => .loadUser0)))
          (.goto (fun _ => .prog (PLab.entry pTop))))
  | .prog l => compileStmt e₁In e₁Out e₂In e₂Out pTop .outRev id l
  | .outRev =>
      .pop (.user ⟨1, by omega⟩) (fun st o => (o, st.2))
        (.branch (fun st => st.1.isSome)
          (.push .revK (fun st => st.1.getD none) (.goto (fun _ => .outRev)))
          (.goto (fun _ => .outFinal)))
  | .outFinal =>
      .pop .revK (fun st o => (o, st.2))
        (.branch (fun st => st.1.isSome)
          (.push .outK (fun st => (st.1.getD none).getD false) (.goto (fun _ => .outFinal)))
          (.goto (fun _ => .clearUser ⟨0, by omega⟩)))
  | .clearUser i =>
      .pop (.user i) (fun st o => (o, st.2))
        (.branch (fun st => st.1.isSome)
          (.goto (fun _ => .clearUser i))
          (.goto (fun _ => if h : i.1 + 1 < N then .clearUser ⟨i.1 + 1, h⟩ else .done)))
  | .done =>
      .load (fun _ => (none, none, M₁.initialState, M₂.initialState)) .halt
  | .m1 l => embedStmtM1 (M₁.m l)
  | .m2 l => embedStmtM2 (M₂.m l)

def compileTM {N : ℕ} (hN : 2 ≤ N) {αΓ : Type} [Fintype αΓ] (toOpt : αΓ → Option Bool)
    (pTop : SProg N) {M₁ M₂ : FinTM2}
    (e₁In : M₁.Γ M₁.k₀ ≃ Bool) (e₁Out : M₁.Γ M₁.k₁ ≃ Bool)
    (e₂In : M₂.Γ M₂.k₀ ≃ Option Bool) (e₂Out : M₂.Γ M₂.k₁ ≃ Bool) : FinTM2 where
  K := HStk N M₁.K M₂.K
  kDecidableEq := inferInstance
  kFin := letI := M₁.kFin; letI := M₂.kFin; HStk.fintype N M₁.K M₂.K
  k₀ := .inK
  k₁ := .outK
  Γ := HΓ αΓ N M₁ M₂
  Λ := HLab N pTop M₁.Λ M₂.Λ
  main := .loadRev
  ΛFin := letI := M₁.ΛFin; letI := M₂.ΛFin; HLab.fintype N pTop M₁.Λ M₂.Λ
  σ := HState pTop M₁ M₂
  initialState := (none, none, M₁.initialState, M₂.initialState)
  σFin :=
    letI := PLab.fintype pTop
    letI := M₁.σFin
    letI := M₂.σFin
    inferInstance
  Γk₀Fin := inferInstance
  m := hostProg hN toOpt pTop e₁In e₁Out e₂In e₂Out

/-! ### Big-Step Semantics `SExec` and Soundness Theorem -/

inductive SExec {N : ℕ} (f₁ : List Bool → List Bool) (T₁ : ℕ → ℕ)
    (f₂ : ℕ × List Bool × List Bool → List Bool) (T₂ : ℕ → ℕ) :
    SProg N → (Fin N → List (Option Bool)) → (Fin N → List (Option Bool)) → ℕ → Prop
  | nop (S) : SExec f₁ T₁ f₂ T₂ .nop S S 1
  | push (k a S) : SExec f₁ T₁ f₂ T₂ (.push k a) S (Function.update S k (a :: S k)) 1
  | pop (k S) : SExec f₁ T₁ f₂ T₂ (.pop k) S (Function.update S k (S k).tail) 1
  | seq {p₁ p₂ S₀ S₁ S₂ t₁ t₂} :
      SExec f₁ T₁ f₂ T₂ p₁ S₀ S₁ t₁ →
      SExec f₁ T₁ f₂ T₂ p₂ S₁ S₂ t₂ →
      SExec f₁ T₁ f₂ T₂ (.seq p₁ p₂) S₀ S₂ (t₁ + t₂)
  | branch_nil {k p₀ p₁ p₂ p₃ S S' t} :
      S k = [] → SExec f₁ T₁ f₂ T₂ p₀ S S' t →
      SExec f₁ T₁ f₂ T₂ (.branch k p₀ p₁ p₂ p₃) S S' (t + 1)
  | branch_none {k p₀ p₁ p₂ p₃ S S' t rest} :
      S k = none :: rest → SExec f₁ T₁ f₂ T₂ p₁ S S' t →
      SExec f₁ T₁ f₂ T₂ (.branch k p₀ p₁ p₂ p₃) S S' (t + 1)
  | branch_false {k p₀ p₁ p₂ p₃ S S' t rest} :
      S k = some false :: rest → SExec f₁ T₁ f₂ T₂ p₂ S S' t →
      SExec f₁ T₁ f₂ T₂ (.branch k p₀ p₁ p₂ p₃) S S' (t + 1)
  | branch_true {k p₀ p₁ p₂ p₃ S S' t rest} :
      S k = some true :: rest → SExec f₁ T₁ f₂ T₂ p₃ S S' t →
      SExec f₁ T₁ f₂ T₂ (.branch k p₀ p₁ p₂ p₃) S S' (t + 1)
  | while_nil {k body S} :
      S k = [] → SExec f₁ T₁ f₂ T₂ (.whileNE k body) S S 1
  | while_cons {k body S S₁ S₂ a rest t₁ t₂} :
      S k = a :: rest →
      SExec f₁ T₁ f₂ T₂ body S S₁ t₁ →
      SExec f₁ T₁ f₂ T₂ (.whileNE k body) S₁ S₂ t₂ →
      SExec f₁ T₁ f₂ T₂ (.whileNE k body) S S₂ (1 + t₁ + t₂)
  | call1 {inK outK S} (x : List Bool) :
      S inK = x.map some →
      SExec f₁ T₁ f₂ T₂ (.call1 inK outK) S
        (Function.update (Function.update S inK []) outK
          ((f₁ x).map some ++ (Function.update S inK []) outK))
        (2 * x.length + 2 * (f₁ x).length + T₁ x.length + 4)
  | call2 {inK outK S} (a : ℕ × List Bool × List Bool) :
      S inK = encTuple a →
      SExec f₁ T₁ f₂ T₂ (.call2 inK outK) S
        (Function.update (Function.update S inK []) outK
          ((f₂ a).map some ++ (Function.update S inK []) outK))
        (2 * (encTuple a).length + 2 * (f₂ a).length + T₂ (encTuple a).length + 4)

lemma sum_update_length_le {N : ℕ} (S : Fin N → List (Option Bool))
    (k : Fin N) (l : List (Option Bool)) :
    (∑ i : Fin N, (Function.update S k l i).length) + (S k).length =
      (∑ i : Fin N, (S i).length) + l.length := by
  have h1 := Finset.add_sum_erase Finset.univ (fun i : Fin N => (Function.update S k l i).length)
    (Finset.mem_univ k)
  have h2 := Finset.add_sum_erase Finset.univ (fun i : Fin N => (S i).length)
    (Finset.mem_univ k)
  have heq :
      ∑ i ∈ Finset.univ.erase k, (Function.update S k l i).length =
        ∑ i ∈ Finset.univ.erase k, (S i).length := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hne : i ≠ k := (Finset.mem_erase.mp hi).1
    simp [Function.update, hne]
  simp only [Function.update_self] at h1
  omega

lemma SExec.sum_length_le {N : ℕ} {f₁ : List Bool → List Bool} {T₁ : ℕ → ℕ}
    {f₂ : ℕ × List Bool × List Bool → List Bool} {T₂ : ℕ → ℕ}
    {p : SProg N} {S S' : Fin N → List (Option Bool)} {t : ℕ}
    (h : SExec f₁ T₁ f₂ T₂ p S S' t) :
    (∑ i : Fin N, (S' i).length) ≤ (∑ i : Fin N, (S i).length) + t := by
  induction h with
  | nop S => omega
  | push k a S =>
      have h1 := sum_update_length_le S k (a :: S k)
      simp only [List.length_cons] at h1; omega
  | pop k S =>
      have h1 := sum_update_length_le S k (S k).tail
      have h2 : (S k).tail.length ≤ (S k).length := by simp
      omega
  | seq _ _ ih1 ih2 => omega
  | branch_nil _ _ ih => omega
  | branch_none _ _ ih => omega
  | branch_false _ _ ih => omega
  | branch_true _ _ ih => omega
  | while_nil _ => omega
  | while_cons _ _ _ ih1 ih2 => omega
  | call1 x hx =>
      rename_i inK outK S
      let S₁ := Function.update S inK []
      have h1 := sum_update_length_le S inK []
      have h2 := sum_update_length_le S₁ outK ((f₁ x).map some ++ S₁ outK)
      simp only [List.length_nil, List.length_append, List.length_map] at h1 h2
      dsimp only [S₁] at h2
      omega
  | call2 a ha =>
      rename_i inK outK S
      let S₁ := Function.update S inK []
      have h1 := sum_update_length_le S inK []
      have h2 := sum_update_length_le S₁ outK ((f₂ a).map some ++ S₁ outK)
      simp only [List.length_nil, List.length_append, List.length_map] at h1 h2
      dsimp only [S₁] at h2
      omega

/-! ### Generic Transfer-Loop Lemmas for `TM2.step` -/

section LoopHelpers

variable {N : ℕ} {αΓ : Type} {pTop : SProg N} {M₁ M₂ : FinTM2}

private def pop_user_to_revK
    (m_host : HLab N pTop M₁.Λ M₂.Λ →
      TM2.Stmt (HΓ αΓ N M₁ M₂) (HLab N pTop M₁.Λ M₂.Λ) (HState pTop M₁ M₂))
    (inK : Fin N) (lLoop lNext : HLab N pTop M₁.Λ M₂.Λ)
    (hm : m_host lLoop =
      .pop (.user inK) (fun st o => (o, st.2))
        (.branch (fun st => st.1.isSome)
          (.push .revK (fun st => st.1.getD none) (.goto (fun _ => lLoop)))
          (.goto (fun _ => lNext))))
    (retReg : Option (PLab pTop)) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (inL : List αΓ) (outL : List Bool)
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ (xs revL : List (Option Bool)) (S : Fin N → List (Option Bool))
      (buf : Option (Option Bool)),
      S inK = xs →
      EvalsToInTime (TM2.step m_host)
        ⟨some lLoop, (buf, retReg, v₁, v₂), mkHStk inL outL revL S S₁ S₂⟩
        (some ⟨some lNext, (none, retReg, v₁, v₂),
          mkHStk inL outL (xs.reverse ++ revL) (Function.update S inK []) S₁ S₂⟩)
        (xs.length + 1) := by
  intro xs
  induction xs with
  | nil =>
      intro revL S buf hS
      have hstep :
          TM2.step m_host ⟨some lLoop, (buf, retReg, v₁, v₂), mkHStk inL outL revL S S₁ S₂⟩ =
            some ⟨some lNext, (none, retReg, v₁, v₂),
              mkHStk inL outL ([] ++ revL) (Function.update S inK []) S₁ S₂⟩ := by
        simp only [TM2.step, hm, TM2.stepAux, mkHStk, hS, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false, List.nil_append]
        rw [update_mkHStk_user]
      exact evalsToInTime_one hstep
  | cons a xs ih =>
      intro revL S buf hS
      have hstep :
          TM2.step m_host ⟨some lLoop, (buf, retReg, v₁, v₂), mkHStk inL outL revL S S₁ S₂⟩ =
            some ⟨some lLoop, (some a, retReg, v₁, v₂),
              mkHStk inL outL (a :: revL) (Function.update S inK xs) S₁ S₂⟩ := by
        simp only [TM2.step, hm, TM2.stepAux, mkHStk, hS, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some]
        rw [update_mkHStk_user, update_mkHStk_revK]; rfl
      have hrest := ih (a :: revL) (Function.update S inK xs) (some a) (by simp)
      have hupd : Function.update (Function.update S inK xs) inK [] = Function.update S inK [] := by
        simp
      have hrev : xs.reverse ++ a :: revL = (a :: xs).reverse ++ revL := by simp
      rw [hupd, hrev] at hrest
      exact evalsToInTime_step hstep hrest

private def pop_revK_to_user
    (m_host : HLab N pTop M₁.Λ M₂.Λ →
      TM2.Stmt (HΓ αΓ N M₁ M₂) (HLab N pTop M₁.Λ M₂.Λ) (HState pTop M₁ M₂))
    (outK : Fin N) (lLoop lNext : HLab N pTop M₁.Λ M₂.Λ)
    (hm : m_host lLoop =
      .pop .revK (fun st o => (o, st.2))
        (.branch (fun st => st.1.isSome)
          (.push (.user outK) (fun st => st.1.getD none) (.goto (fun _ => lLoop)))
          (.goto (fun _ => lNext))))
    (retReg : Option (PLab pTop)) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (inL : List αΓ) (outL : List Bool)
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ (revL : List (Option Bool)) (S : Fin N → List (Option Bool))
      (buf : Option (Option Bool)),
      EvalsToInTime (TM2.step m_host)
        ⟨some lLoop, (buf, retReg, v₁, v₂), mkHStk inL outL revL S S₁ S₂⟩
        (some ⟨some lNext, (none, retReg, v₁, v₂),
          mkHStk inL outL [] (Function.update S outK (revL.reverse ++ S outK)) S₁ S₂⟩)
        (revL.length + 1) := by
  intro revL
  induction revL with
  | nil =>
      intro S buf
      have hstep :
          TM2.step m_host ⟨some lLoop, (buf, retReg, v₁, v₂), mkHStk inL outL [] S S₁ S₂⟩ =
            some ⟨some lNext, (none, retReg, v₁, v₂),
              mkHStk inL outL [] (Function.update S outK (S outK)) S₁ S₂⟩ := by
        simp only [TM2.step, hm, TM2.stepAux, mkHStk, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false, Function.update_eq_self]
        rw [update_mkHStk_revK]
      simpa using evalsToInTime_one hstep
  | cons a revL ih =>
      intro S buf
      have hstep :
          TM2.step m_host ⟨some lLoop, (buf, retReg, v₁, v₂), mkHStk inL outL (a :: revL) S S₁ S₂⟩ =
            some ⟨some lLoop, (some a, retReg, v₁, v₂),
              mkHStk inL outL revL (Function.update S outK (a :: S outK)) S₁ S₂⟩ := by
        simp only [TM2.step, hm, TM2.stepAux, mkHStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some]
        rw [update_mkHStk_revK, update_mkHStk_user]; rfl
      have hrest := ih (Function.update S outK (a :: S outK)) (some a)
      simp only [Function.update_self, Function.update_idem, List.reverse_cons,
        List.append_assoc, List.singleton_append] at hrest ⊢
      exact evalsToInTime_step hstep hrest

private def pop_revK_to_m1
    (m_host : HLab N pTop M₁.Λ M₂.Λ →
      TM2.Stmt (HΓ αΓ N M₁ M₂) (HLab N pTop M₁.Λ M₂.Λ) (HState pTop M₁ M₂))
    (e₁In : M₁.Γ M₁.k₀ ≃ Bool)
    (lLoop : HLab N pTop M₁.Λ M₂.Λ) (retLab : PLab pTop)
    (hm : m_host lLoop =
      .pop .revK (fun st o => (o, st.2))
        (.branch (fun st => st.1.isSome)
          (.push (.m1 M₁.k₀) (fun st => e₁In.invFun ((st.1.getD none).getD false))
            (.goto (fun _ => lLoop)))
          (.load (fun st => (st.1, some retLab, st.2.2))
            (.goto (fun _ => .m1 M₁.main)))))
    (v₁ : M₁.σ) (v₂ : M₂.σ) (inL : List αΓ) (outL : List Bool)
    (S : Fin N → List (Option Bool)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ (revL : List (Option Bool)) (S₁ : ∀ k, List (M₁.Γ k))
      (buf : Option (Option Bool)) (retReg : Option (PLab pTop)),
      EvalsToInTime (TM2.step m_host)
        ⟨some lLoop, (buf, retReg, v₁, v₂), mkHStk inL outL revL S S₁ S₂⟩
        (some ⟨some (.m1 M₁.main), (none, some retLab, v₁, v₂),
          mkHStk inL outL [] S
            (Function.update S₁ M₁.k₀ (revL.reverse.map (fun o => e₁In.invFun (o.getD false)) ++ S₁ M₁.k₀))
            S₂⟩)
        (revL.length + 1) := by
  intro revL
  induction revL with
  | nil =>
      intro S₁ buf retReg
      have hstep :
          TM2.step m_host ⟨some lLoop, (buf, retReg, v₁, v₂), mkHStk inL outL [] S S₁ S₂⟩ =
            some ⟨some (.m1 M₁.main), (none, some retLab, v₁, v₂),
              mkHStk inL outL [] S (Function.update S₁ M₁.k₀ (S₁ M₁.k₀)) S₂⟩ := by
        simp only [TM2.step, hm, TM2.stepAux, mkHStk, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false, Function.update_eq_self]
        rw [update_mkHStk_revK]
      simpa using evalsToInTime_one hstep
  | cons a revL ih =>
      intro S₁ buf retReg
      have hstep :
          TM2.step m_host ⟨some lLoop, (buf, retReg, v₁, v₂), mkHStk inL outL (a :: revL) S S₁ S₂⟩ =
            some ⟨some lLoop, (some a, retReg, v₁, v₂),
              mkHStk inL outL revL S
                (Function.update S₁ M₁.k₀ (e₁In.invFun (a.getD false) :: S₁ M₁.k₀)) S₂⟩ := by
        simp only [TM2.step, hm, TM2.stepAux, mkHStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some]
        rw [update_mkHStk_revK, update_mkHStk_m1]; rfl
      have hrest := ih (Function.update S₁ M₁.k₀ (e₁In.invFun (a.getD false) :: S₁ M₁.k₀))
        (some a) retReg
      simp only [Function.update_self, Function.update_idem, List.reverse_cons, List.map_append,
        List.map_singleton, List.append_assoc, List.singleton_append] at hrest ⊢
      exact evalsToInTime_step hstep hrest

private def pop_m1_to_revK
    (m_host : HLab N pTop M₁.Λ M₂.Λ →
      TM2.Stmt (HΓ αΓ N M₁ M₂) (HLab N pTop M₁.Λ M₂.Λ) (HState pTop M₁ M₂))
    (e₁Out : M₁.Γ M₁.k₁ ≃ Bool)
    (lLoop lNext : HLab N pTop M₁.Λ M₂.Λ)
    (hm : m_host lLoop =
      .pop (.m1 M₁.k₁) (fun st o => (o.map (fun sym => some (e₁Out sym)), st.2))
        (.branch (fun st => st.1.isSome)
          (.push .revK (fun st => st.1.getD none) (.goto (fun _ => lLoop)))
          (.goto (fun _ => lNext))))
    (retReg : Option (PLab pTop)) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (inL : List αΓ) (outL : List Bool)
    (S : Fin N → List (Option Bool)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ (ys : List (M₁.Γ M₁.k₁)) (revL : List (Option Bool)) (S₁ : ∀ k, List (M₁.Γ k))
      (buf : Option (Option Bool)),
      S₁ M₁.k₁ = ys →
      EvalsToInTime (TM2.step m_host)
        ⟨some lLoop, (buf, retReg, v₁, v₂), mkHStk inL outL revL S S₁ S₂⟩
        (some ⟨some lNext, (none, retReg, v₁, v₂),
          mkHStk inL outL ((ys.map (fun sym => some (e₁Out sym))).reverse ++ revL)
            S (Function.update S₁ M₁.k₁ []) S₂⟩)
        (ys.length + 1) := by
  intro ys
  induction ys with
  | nil =>
      intro revL S₁ buf hS₁
      have hstep :
          TM2.step m_host ⟨some lLoop, (buf, retReg, v₁, v₂), mkHStk inL outL revL S S₁ S₂⟩ =
            some ⟨some lNext, (none, retReg, v₁, v₂),
              mkHStk inL outL ([] ++ revL) S (Function.update S₁ M₁.k₁ []) S₂⟩ := by
        simp only [TM2.step, hm, TM2.stepAux, mkHStk, hS₁, List.head?_nil, List.tail_nil,
          Option.map_none, Option.isSome_none, cond_false, List.nil_append]
        rw [update_mkHStk_m1]
      exact evalsToInTime_one hstep
  | cons sym ys ih =>
      intro revL S₁ buf hS₁
      have hstep :
          TM2.step m_host ⟨some lLoop, (buf, retReg, v₁, v₂), mkHStk inL outL revL S S₁ S₂⟩ =
            some ⟨some lLoop, (some (some (e₁Out sym)), retReg, v₁, v₂),
              mkHStk inL outL (some (e₁Out sym) :: revL) S (Function.update S₁ M₁.k₁ ys) S₂⟩ := by
        simp only [TM2.step, hm, TM2.stepAux, mkHStk, hS₁, List.head?_cons, List.tail_cons,
          Option.map_some, Option.isSome_some, cond_true, Option.getD_some]
        rw [update_mkHStk_m1, update_mkHStk_revK]; rfl
      have hrest := ih (some (e₁Out sym) :: revL) (Function.update S₁ M₁.k₁ ys)
        (some (some (e₁Out sym))) (by simp)
      simp only [Function.update_idem, List.map_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] at hrest ⊢
      exact evalsToInTime_step hstep hrest

private def pop_revK_to_m2
    (m_host : HLab N pTop M₁.Λ M₂.Λ →
      TM2.Stmt (HΓ αΓ N M₁ M₂) (HLab N pTop M₁.Λ M₂.Λ) (HState pTop M₁ M₂))
    (e₂In : M₂.Γ M₂.k₀ ≃ Option Bool)
    (lLoop : HLab N pTop M₁.Λ M₂.Λ) (retLab : PLab pTop)
    (hm : m_host lLoop =
      .pop .revK (fun st o => (o, st.2))
        (.branch (fun st => st.1.isSome)
          (.push (.m2 M₂.k₀) (fun st => e₂In.invFun (st.1.getD none))
            (.goto (fun _ => lLoop)))
          (.load (fun st => (st.1, some retLab, st.2.2))
            (.goto (fun _ => .m2 M₂.main)))))
    (v₁ : M₁.σ) (v₂ : M₂.σ) (inL : List αΓ) (outL : List Bool)
    (S : Fin N → List (Option Bool)) (S₁ : ∀ k, List (M₁.Γ k)) :
    ∀ (revL : List (Option Bool)) (S₂ : ∀ k, List (M₂.Γ k))
      (buf : Option (Option Bool)) (retReg : Option (PLab pTop)),
      EvalsToInTime (TM2.step m_host)
        ⟨some lLoop, (buf, retReg, v₁, v₂), mkHStk inL outL revL S S₁ S₂⟩
        (some ⟨some (.m2 M₂.main), (none, some retLab, v₁, v₂),
          mkHStk inL outL [] S S₁
            (Function.update S₂ M₂.k₀ (revL.reverse.map e₂In.invFun ++ S₂ M₂.k₀))⟩)
        (revL.length + 1) := by
  intro revL
  induction revL with
  | nil =>
      intro S₂ buf retReg
      have hstep :
          TM2.step m_host ⟨some lLoop, (buf, retReg, v₁, v₂), mkHStk inL outL [] S S₁ S₂⟩ =
            some ⟨some (.m2 M₂.main), (none, some retLab, v₁, v₂),
              mkHStk inL outL [] S S₁ (Function.update S₂ M₂.k₀ (S₂ M₂.k₀))⟩ := by
        simp only [TM2.step, hm, TM2.stepAux, mkHStk, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false, Function.update_eq_self]
        rw [update_mkHStk_revK]
      simpa using evalsToInTime_one hstep
  | cons a revL ih =>
      intro S₂ buf retReg
      have hstep :
          TM2.step m_host ⟨some lLoop, (buf, retReg, v₁, v₂), mkHStk inL outL (a :: revL) S S₁ S₂⟩ =
            some ⟨some lLoop, (some a, retReg, v₁, v₂),
              mkHStk inL outL revL S S₁
                (Function.update S₂ M₂.k₀ (e₂In.invFun a :: S₂ M₂.k₀))⟩ := by
        simp only [TM2.step, hm, TM2.stepAux, mkHStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some]
        rw [update_mkHStk_revK, update_mkHStk_m2]; rfl
      have hrest := ih (Function.update S₂ M₂.k₀ (e₂In.invFun a :: S₂ M₂.k₀))
        (some a) retReg
      simp only [Function.update_self, Function.update_idem, List.reverse_cons, List.map_append,
        List.map_singleton, List.append_assoc, List.singleton_append] at hrest ⊢
      exact evalsToInTime_step hstep hrest

private def pop_m2_to_revK
    (m_host : HLab N pTop M₁.Λ M₂.Λ →
      TM2.Stmt (HΓ αΓ N M₁ M₂) (HLab N pTop M₁.Λ M₂.Λ) (HState pTop M₁ M₂))
    (e₂Out : M₂.Γ M₂.k₁ ≃ Bool)
    (lLoop lNext : HLab N pTop M₁.Λ M₂.Λ)
    (hm : m_host lLoop =
      .pop (.m2 M₂.k₁) (fun st o => (o.map (fun sym => some (e₂Out sym)), st.2))
        (.branch (fun st => st.1.isSome)
          (.push .revK (fun st => st.1.getD none) (.goto (fun _ => lLoop)))
          (.goto (fun _ => lNext))))
    (retReg : Option (PLab pTop)) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (inL : List αΓ) (outL : List Bool)
    (S : Fin N → List (Option Bool)) (S₁ : ∀ k, List (M₁.Γ k)) :
    ∀ (ys : List (M₂.Γ M₂.k₁)) (revL : List (Option Bool)) (S₂ : ∀ k, List (M₂.Γ k))
      (buf : Option (Option Bool)),
      S₂ M₂.k₁ = ys →
      EvalsToInTime (TM2.step m_host)
        ⟨some lLoop, (buf, retReg, v₁, v₂), mkHStk inL outL revL S S₁ S₂⟩
        (some ⟨some lNext, (none, retReg, v₁, v₂),
          mkHStk inL outL ((ys.map (fun sym => some (e₂Out sym))).reverse ++ revL)
            S S₁ (Function.update S₂ M₂.k₁ [])⟩)
        (ys.length + 1) := by
  intro ys
  induction ys with
  | nil =>
      intro revL S₂ buf hS₂
      have hstep :
          TM2.step m_host ⟨some lLoop, (buf, retReg, v₁, v₂), mkHStk inL outL revL S S₁ S₂⟩ =
            some ⟨some lNext, (none, retReg, v₁, v₂),
              mkHStk inL outL ([] ++ revL) S S₁ (Function.update S₂ M₂.k₁ [])⟩ := by
        simp only [TM2.step, hm, TM2.stepAux, mkHStk, hS₂, List.head?_nil, List.tail_nil,
          Option.map_none, Option.isSome_none, cond_false, List.nil_append]
        rw [update_mkHStk_m2]
      exact evalsToInTime_one hstep
  | cons sym ys ih =>
      intro revL S₂ buf hS₂
      have hstep :
          TM2.step m_host ⟨some lLoop, (buf, retReg, v₁, v₂), mkHStk inL outL revL S S₁ S₂⟩ =
            some ⟨some lLoop, (some (some (e₂Out sym)), retReg, v₁, v₂),
              mkHStk inL outL (some (e₂Out sym) :: revL) S S₁ (Function.update S₂ M₂.k₁ ys)⟩ := by
        simp only [TM2.step, hm, TM2.stepAux, mkHStk, hS₂, List.head?_cons, List.tail_cons,
          Option.map_some, Option.isSome_some, cond_true, Option.getD_some]
        rw [update_mkHStk_m2, update_mkHStk_revK]; rfl
      have hrest := ih (some (e₂Out sym) :: revL) (Function.update S₂ M₂.k₁ ys)
        (some (some (e₂Out sym))) (by simp)
      simp only [Function.update_idem, List.map_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] at hrest ⊢
      exact evalsToInTime_step hstep hrest

end LoopHelpers

/-! ### Main Soundness Theorem: `SExec` ⇒ `EvalsToInTime` -/

lemma SExec.evals {N : ℕ} {αΓ : Type} {pTop : SProg N}
    {f₁ : List Bool → List Bool} {f₂ : ℕ × List Bool × List Bool → List Bool}
    (hM₁ : TM2ComputableInPolyTime id id f₁)
    (hM₂ : TM2ComputableInPolyTime encTuple id f₂)
    (m_host : HLab N pTop hM₁.tm.Λ hM₂.tm.Λ →
      TM2.Stmt (HΓ αΓ N hM₁.tm hM₂.tm) (HLab N pTop hM₁.tm.Λ hM₂.tm.Λ)
        (HState pTop hM₁.tm hM₂.tm))
    (hm1 : ∀ l : hM₁.tm.Λ, m_host (.m1 l) = embedStmtM1 (hM₁.tm.m l))
    (hm2 : ∀ l : hM₂.tm.Λ, m_host (.m2 l) = embedStmtM2 (hM₂.tm.m l))
    {p : SProg N} {S S' : Fin N → List (Option Bool)} {t : ℕ}
    (hexec : SExec f₁ (fun m => hM₁.time.eval m) f₂ (fun m => hM₂.time.eval m) p S S' t) :
    ∀ (retHost : HLab N pTop hM₁.tm.Λ hM₂.tm.Λ) (emb : PLab p → PLab pTop)
      (_hcomp : ∀ l, m_host (.prog (emb l)) =
        compileStmt hM₁.inputAlphabet hM₁.outputAlphabet hM₂.inputAlphabet hM₂.outputAlphabet
          p retHost emb l)
      (buf : Option (Option Bool)) (retReg : Option (PLab pTop))
      (inL : List αΓ) (outL : List Bool),
      ∃ buf' retReg',
        Nonempty (EvalsToInTime (TM2.step m_host)
          ⟨some (.prog (emb (PLab.entry p))),
            (buf, retReg, hM₁.tm.initialState, hM₂.tm.initialState),
            mkHStk inL outL [] S (fun _ => []) (fun _ => [])⟩
          (some ⟨some retHost,
            (buf', retReg', hM₁.tm.initialState, hM₂.tm.initialState),
            mkHStk inL outL [] S' (fun _ => []) (fun _ => [])⟩)
          t) := by
  induction hexec with
  | nop S =>
      intro retHost emb hcomp buf retReg inL outL
      refine ⟨buf, retReg, ⟨evalsToInTime_one ?_⟩⟩
      simp [TM2.step, PLab.entry, hcomp (), compileStmt, TM2.stepAux]
  | push k a S =>
      intro retHost emb hcomp buf retReg inL outL
      refine ⟨buf, retReg, ⟨evalsToInTime_one ?_⟩⟩
      simp only [TM2.step, PLab.entry, hcomp (), compileStmt, TM2.stepAux, mkHStk]
      rw [update_mkHStk_user]
  | pop k S =>
      intro retHost emb hcomp buf retReg inL outL
      refine ⟨buf, retReg, ⟨evalsToInTime_one ?_⟩⟩
      simp only [TM2.step, PLab.entry, hcomp (), compileStmt, TM2.stepAux, mkHStk]
      rw [update_mkHStk_user]
  | seq _ _ ih1 ih2 =>
      rename_i p₁ p₂ S₀ S₁ S₂ t₁ t₂ _ _
      intro retHost emb hcomp buf retReg inL outL
      obtain ⟨buf1, ret1, ⟨he1⟩⟩ :=
        ih1 (.prog (emb (.inr (PLab.entry p₂)))) (fun l => emb (.inl l))
          (fun l => hcomp (.inl l)) buf retReg inL outL
      obtain ⟨buf2, ret2, ⟨he2⟩⟩ :=
        ih2 retHost (fun l => emb (.inr l)) (fun l => hcomp (.inr l)) buf1 ret1 inL outL
      exact ⟨buf2, ret2, ⟨evalsToInTime_trans he1 he2⟩⟩
  | branch_nil hk _ ih =>
      rename_i k p₀ p₁ p₂ p₃ S S' t _
      intro retHost emb hcomp buf retReg inL outL
      have hstep :
          TM2.step m_host
            ⟨some (.prog (emb (.inl ()))), (buf, retReg, hM₁.tm.initialState, hM₂.tm.initialState),
              mkHStk inL outL [] S (fun _ => []) (fun _ => [])⟩ =
            some ⟨some (.prog (emb (.inr (.inl (.inl (PLab.entry p₀)))))),
              (none, retReg, hM₁.tm.initialState, hM₂.tm.initialState),
              mkHStk inL outL [] S (fun _ => []) (fun _ => [])⟩ := by
        simp [TM2.step, hcomp (.inl ()), compileStmt, TM2.stepAux, mkHStk, hk]
      obtain ⟨buf', ret', ⟨hrest⟩⟩ :=
        ih retHost (fun l => emb (.inr (.inl (.inl l))))
          (fun l => hcomp (.inr (.inl (.inl l)))) none retReg inL outL
      exact ⟨buf', ret', ⟨evalsToInTime_step hstep hrest⟩⟩
  | branch_none hk _ ih =>
      rename_i k p₀ p₁ p₂ p₃ S S' t rest _
      intro retHost emb hcomp buf retReg inL outL
      have hstep :
          TM2.step m_host
            ⟨some (.prog (emb (.inl ()))), (buf, retReg, hM₁.tm.initialState, hM₂.tm.initialState),
              mkHStk inL outL [] S (fun _ => []) (fun _ => [])⟩ =
            some ⟨some (.prog (emb (.inr (.inl (.inr (PLab.entry p₁)))))),
              (some none, retReg, hM₁.tm.initialState, hM₂.tm.initialState),
              mkHStk inL outL [] S (fun _ => []) (fun _ => [])⟩ := by
        simp [TM2.step, hcomp (.inl ()), compileStmt, TM2.stepAux, mkHStk, hk]
      obtain ⟨buf', ret', ⟨hrest⟩⟩ :=
        ih retHost (fun l => emb (.inr (.inl (.inr l))))
          (fun l => hcomp (.inr (.inl (.inr l)))) (some none) retReg inL outL
      exact ⟨buf', ret', ⟨evalsToInTime_step hstep hrest⟩⟩
  | branch_false hk _ ih =>
      rename_i k p₀ p₁ p₂ p₃ S S' t rest _
      intro retHost emb hcomp buf retReg inL outL
      have hstep :
          TM2.step m_host
            ⟨some (.prog (emb (.inl ()))), (buf, retReg, hM₁.tm.initialState, hM₂.tm.initialState),
              mkHStk inL outL [] S (fun _ => []) (fun _ => [])⟩ =
            some ⟨some (.prog (emb (.inr (.inr (.inl (PLab.entry p₂)))))),
              (some (some false), retReg, hM₁.tm.initialState, hM₂.tm.initialState),
              mkHStk inL outL [] S (fun _ => []) (fun _ => [])⟩ := by
        simp [TM2.step, hcomp (.inl ()), compileStmt, TM2.stepAux, mkHStk, hk]
      obtain ⟨buf', ret', ⟨hrest⟩⟩ :=
        ih retHost (fun l => emb (.inr (.inr (.inl l))))
          (fun l => hcomp (.inr (.inr (.inl l)))) (some (some false)) retReg inL outL
      exact ⟨buf', ret', ⟨evalsToInTime_step hstep hrest⟩⟩
  | branch_true hk _ ih =>
      rename_i k p₀ p₁ p₂ p₃ S S' t rest _
      intro retHost emb hcomp buf retReg inL outL
      have hstep :
          TM2.step m_host
            ⟨some (.prog (emb (.inl ()))), (buf, retReg, hM₁.tm.initialState, hM₂.tm.initialState),
              mkHStk inL outL [] S (fun _ => []) (fun _ => [])⟩ =
            some ⟨some (.prog (emb (.inr (.inr (.inr (PLab.entry p₃)))))),
              (some (some true), retReg, hM₁.tm.initialState, hM₂.tm.initialState),
              mkHStk inL outL [] S (fun _ => []) (fun _ => [])⟩ := by
        simp [TM2.step, hcomp (.inl ()), compileStmt, TM2.stepAux, mkHStk, hk]
      obtain ⟨buf', ret', ⟨hrest⟩⟩ :=
        ih retHost (fun l => emb (.inr (.inr (.inr l))))
          (fun l => hcomp (.inr (.inr (.inr l)))) (some (some true)) retReg inL outL
      exact ⟨buf', ret', ⟨evalsToInTime_step hstep hrest⟩⟩
  | while_nil hk =>
      rename_i k body S
      intro retHost emb hcomp buf retReg inL outL
      refine ⟨none, retReg, ⟨evalsToInTime_one ?_⟩⟩
      simp [TM2.step, PLab.entry, hcomp (.inl ()), compileStmt, TM2.stepAux, mkHStk, hk]
  | while_cons hk _ _ ihBody ihLoop =>
      rename_i k body S S₁ S₂ a rest t₁ t₂ _ _
      intro retHost emb hcomp buf retReg inL outL
      have hstep :
          TM2.step m_host
            ⟨some (.prog (emb (.inl ()))), (buf, retReg, hM₁.tm.initialState, hM₂.tm.initialState),
              mkHStk inL outL [] S (fun _ => []) (fun _ => [])⟩ =
            some ⟨some (.prog (emb (.inr (PLab.entry body)))),
              (some a, retReg, hM₁.tm.initialState, hM₂.tm.initialState),
              mkHStk inL outL [] S (fun _ => []) (fun _ => [])⟩ := by
        simp [TM2.step, hcomp (.inl ()), compileStmt, TM2.stepAux, mkHStk, hk]
      obtain ⟨buf1, ret1, ⟨hB⟩⟩ :=
        ihBody (.prog (emb (.inl ()))) (fun l => emb (.inr l))
          (fun l => hcomp (.inr l)) (some a) retReg inL outL
      obtain ⟨buf2, ret2, ⟨hL⟩⟩ := ihLoop retHost emb hcomp buf1 ret1 inL outL
      have hall := evalsToInTime_step hstep (evalsToInTime_trans hB hL)
      exact ⟨buf2, ret2, ⟨evalsToInTime_mono hall (by omega)⟩⟩
  | call1 x hx =>
      rename_i inK outK S
      intro retHost emb hcomp buf retReg inL outL
      let S₁ := Function.update S inK []
      have h1 := pop_user_to_revK m_host inK (.prog (emb (0 : Fin 4))) (.prog (emb (1 : Fin 4)))
        (hcomp (0 : Fin 4)) retReg hM₁.tm.initialState hM₂.tm.initialState inL outL
        (fun _ => []) (fun _ => []) (x.map some) [] S buf hx
      simp only [List.append_nil, List.length_map] at h1
      have h2 := pop_revK_to_m1 m_host hM₁.inputAlphabet (.prog (emb (1 : Fin 4))) (emb (2 : Fin 4))
        (hcomp (1 : Fin 4)) hM₁.tm.initialState hM₂.tm.initialState inL outL S₁ (fun _ => [])
        (x.map some).reverse (fun _ => []) none retReg
      have h2stk :
          Function.update (fun _ : hM₁.tm.K => ([] : List (hM₁.tm.Γ _))) hM₁.tm.k₀
            ((x.map some).reverse.reverse.map (fun o => hM₁.inputAlphabet.invFun (o.getD false)) ++ []) =
          (initList hM₁.tm (x.map hM₁.inputAlphabet.invFun)).stk := by
        funext k
        simp only [List.reverse_reverse, List.append_nil, List.map_map, initList]
        by_cases hk : k = hM₁.tm.k₀
        · subst hk; simp [Function.update, Function.comp_def]
        · simp [Function.update, hk]
      simp only [List.length_reverse, List.length_map] at h2
      rw [h2stk] at h2
      let hout := hM₁.outputsFun x
      let h3 :
          EvalsToInTime (TM2.step m_host)
            ⟨some (.m1 hM₁.tm.main),
              (none, some (emb (2 : Fin 4)), hM₁.tm.initialState, hM₂.tm.initialState),
              mkHStk inL outL [] S₁ (initList hM₁.tm (x.map hM₁.inputAlphabet.invFun)).stk (fun _ => [])⟩
            (some ⟨some (.prog (emb (2 : Fin 4))),
              (none, some (emb (2 : Fin 4)), hM₁.tm.initialState, hM₂.tm.initialState),
              mkHStk inL outL [] S₁ (haltList hM₁.tm ((f₁ x).map hM₁.outputAlphabet.invFun)).stk (fun _ => [])⟩)
            (hM₁.time.eval x.length) :=
        { steps := hout.steps
          evals_in_steps :=
            iterate_step_embedM1 m_host hm1 none (emb (2 : Fin 4)) hM₂.tm.initialState
              inL outL [] S₁ (fun _ => []) hout.steps hM₁.tm.main
              hM₁.tm.initialState hM₁.tm.initialState
              (initList hM₁.tm _).stk (haltList hM₁.tm _).stk hout.evals_in_steps
          steps_le_m := hout.steps_le_m }
      have h4 := pop_m1_to_revK m_host hM₁.outputAlphabet (.prog (emb (2 : Fin 4))) (.prog (emb (3 : Fin 4)))
        (hcomp (2 : Fin 4)) (some (emb (2 : Fin 4))) hM₁.tm.initialState hM₂.tm.initialState inL outL S₁ (fun _ => [])
        ((f₁ x).map hM₁.outputAlphabet.invFun) []
        (haltList hM₁.tm ((f₁ x).map hM₁.outputAlphabet.invFun)).stk none (by simp [haltList])
      have h4stk :
          Function.update (haltList hM₁.tm ((f₁ x).map hM₁.outputAlphabet.invFun)).stk hM₁.tm.k₁ [] =
            fun _ => [] := by
        funext k; by_cases hk : k = hM₁.tm.k₁
        · subst hk; simp [Function.update]
        · simp [Function.update, haltList, hk]
      have h4rev :
          (((f₁ x).map hM₁.outputAlphabet.invFun).map (fun sym => some (hM₁.outputAlphabet sym))).reverse ++ [] =
            ((f₁ x).map some).reverse := by
        simp [List.map_map, Function.comp_def]
      simp only [List.length_map] at h4
      rw [h4stk, h4rev] at h4
      have h5 := pop_revK_to_user m_host outK (.prog (emb (3 : Fin 4))) retHost
        (hcomp (3 : Fin 4)) (some (emb (2 : Fin 4))) hM₁.tm.initialState hM₂.tm.initialState inL outL
        (fun _ => []) (fun _ => []) ((f₁ x).map some).reverse S₁ none
      simp only [List.reverse_reverse, List.length_reverse, List.length_map] at h5
      refine ⟨none, some (emb (2 : Fin 4)), ⟨evalsToInTime_mono
        (evalsToInTime_trans h1 (evalsToInTime_trans h2
          (evalsToInTime_trans h3 (evalsToInTime_trans h4 h5)))) (by omega)⟩⟩
  | call2 a ha =>
      rename_i inK outK S
      intro retHost emb hcomp buf retReg inL outL
      let S₁ := Function.update S inK []
      have h1 := pop_user_to_revK m_host inK (.prog (emb (0 : Fin 4))) (.prog (emb (1 : Fin 4)))
        (hcomp (0 : Fin 4)) retReg hM₁.tm.initialState hM₂.tm.initialState inL outL
        (fun _ => []) (fun _ => []) (encTuple a) [] S buf ha
      simp only [List.append_nil] at h1
      have h2 := pop_revK_to_m2 m_host hM₂.inputAlphabet (.prog (emb (1 : Fin 4))) (emb (2 : Fin 4))
        (hcomp (1 : Fin 4)) hM₁.tm.initialState hM₂.tm.initialState inL outL S₁ (fun _ => [])
        (encTuple a).reverse (fun _ => []) none retReg
      have h2stk :
          Function.update (fun _ : hM₂.tm.K => ([] : List (hM₂.tm.Γ _))) hM₂.tm.k₀
            ((encTuple a).reverse.reverse.map hM₂.inputAlphabet.invFun ++ []) =
          (initList hM₂.tm ((encTuple a).map hM₂.inputAlphabet.invFun)).stk := by
        funext k
        simp only [List.reverse_reverse, List.append_nil, initList]
        by_cases hk : k = hM₂.tm.k₀
        · subst hk; simp [Function.update]
        · simp [Function.update, hk]
      simp only [List.length_reverse] at h2
      rw [h2stk] at h2
      let hout := hM₂.outputsFun a
      let h3 :
          EvalsToInTime (TM2.step m_host)
            ⟨some (.m2 hM₂.tm.main),
              (none, some (emb (2 : Fin 4)), hM₁.tm.initialState, hM₂.tm.initialState),
              mkHStk inL outL [] S₁ (fun _ => []) (initList hM₂.tm ((encTuple a).map hM₂.inputAlphabet.invFun)).stk⟩
            (some ⟨some (.prog (emb (2 : Fin 4))),
              (none, some (emb (2 : Fin 4)), hM₁.tm.initialState, hM₂.tm.initialState),
              mkHStk inL outL [] S₁ (fun _ => []) (haltList hM₂.tm ((f₂ a).map hM₂.outputAlphabet.invFun)).stk⟩)
            (hM₂.time.eval (encTuple a).length) :=
        { steps := hout.steps
          evals_in_steps :=
            iterate_step_embedM2 m_host hm2 none (emb (2 : Fin 4)) hM₁.tm.initialState
              inL outL [] S₁ (fun _ => []) hout.steps hM₂.tm.main
              hM₂.tm.initialState hM₂.tm.initialState
              (initList hM₂.tm _).stk (haltList hM₂.tm _).stk hout.evals_in_steps
          steps_le_m := hout.steps_le_m }
      have h4 := pop_m2_to_revK m_host hM₂.outputAlphabet (.prog (emb (2 : Fin 4))) (.prog (emb (3 : Fin 4)))
        (hcomp (2 : Fin 4)) (some (emb (2 : Fin 4))) hM₁.tm.initialState hM₂.tm.initialState inL outL S₁ (fun _ => [])
        ((f₂ a).map hM₂.outputAlphabet.invFun) []
        (haltList hM₂.tm ((f₂ a).map hM₂.outputAlphabet.invFun)).stk none (by simp [haltList])
      have h4stk :
          Function.update (haltList hM₂.tm ((f₂ a).map hM₂.outputAlphabet.invFun)).stk hM₂.tm.k₁ [] =
            fun _ => [] := by
        funext k; by_cases hk : k = hM₂.tm.k₁
        · subst hk; simp [Function.update]
        · simp [Function.update, haltList, hk]
      have h4rev :
          (((f₂ a).map hM₂.outputAlphabet.invFun).map (fun sym => some (hM₂.outputAlphabet sym))).reverse ++ [] =
            ((f₂ a).map some).reverse := by
        simp [List.map_map, Function.comp_def]
      simp only [List.length_map] at h4
      rw [h4stk, h4rev] at h4
      have h5 := pop_revK_to_user m_host outK (.prog (emb (3 : Fin 4))) retHost
        (hcomp (3 : Fin 4)) (some (emb (2 : Fin 4))) hM₁.tm.initialState hM₂.tm.initialState inL outL
        (fun _ => []) (fun _ => []) ((f₂ a).map some).reverse S₁ none
      simp only [List.reverse_reverse, List.length_reverse, List.length_map] at h5
      refine ⟨none, some (emb (2 : Fin 4)), ⟨evalsToInTime_mono
        (evalsToInTime_trans h1 (evalsToInTime_trans h2
          (evalsToInTime_trans h3 (evalsToInTime_trans h4 h5)))) (by omega)⟩⟩

/-! ### Wrapper: `SProg` + Poly-Time `SExec` Spec ⇒ `TM2ComputableInPolyTime` -/

def initUserStacks {N : ℕ} (hN : 2 ≤ N) (l : List (Option Bool)) : Fin N → List (Option Bool) :=
  Function.update (fun _ => []) ⟨0, by omega⟩ l

private def pop_inK_to_revK {N : ℕ} (hN : 2 ≤ N) {αΓ : Type} (toOpt : αΓ → Option Bool)
    (pTop : SProg N) {M₁ M₂ : FinTM2}
    (e₁In : M₁.Γ M₁.k₀ ≃ Bool) (e₁Out : M₁.Γ M₁.k₁ ≃ Bool)
    (e₂In : M₂.Γ M₂.k₀ ≃ Option Bool) (e₂Out : M₂.Γ M₂.k₁ ≃ Bool) :
    ∀ (inL : List αΓ) (revL : List (Option Bool)) (buf : Option (Option Bool)),
      EvalsToInTime (TM2.step (hostProg hN toOpt pTop e₁In e₁Out e₂In e₂Out))
        ⟨some .loadRev, (buf, none, M₁.initialState, M₂.initialState),
          mkHStk inL [] revL (fun _ => []) (fun _ => []) (fun _ => [])⟩
        (some ⟨some .loadUser0, (none, none, M₁.initialState, M₂.initialState),
          mkHStk [] [] ((inL.map toOpt).reverse ++ revL) (fun _ => []) (fun _ => []) (fun _ => [])⟩)
        (inL.length + 1) := by
  intro inL
  induction inL with
  | nil =>
      intro revL buf
      have hstep :
          TM2.step (hostProg hN toOpt pTop e₁In e₁Out e₂In e₂Out)
            ⟨some .loadRev, (buf, none, M₁.initialState, M₂.initialState),
              mkHStk [] [] revL (fun _ => []) (fun _ => []) (fun _ => [])⟩ =
            some ⟨some .loadUser0, (none, none, M₁.initialState, M₂.initialState),
              mkHStk [] [] ([] ++ revL) (fun _ => []) (fun _ => []) (fun _ => [])⟩ := by
        simp only [TM2.step, hostProg, TM2.stepAux, mkHStk, List.head?_nil, List.tail_nil,
          Option.map_none, Option.isSome_none, cond_false, List.nil_append]
        rw [update_mkHStk_inK]
      exact evalsToInTime_one hstep
  | cons a inL ih =>
      intro revL buf
      have hstep :
          TM2.step (hostProg hN toOpt pTop e₁In e₁Out e₂In e₂Out)
            ⟨some .loadRev, (buf, none, M₁.initialState, M₂.initialState),
              mkHStk (a :: inL) [] revL (fun _ => []) (fun _ => []) (fun _ => [])⟩ =
            some ⟨some .loadRev, (some (toOpt a), none, M₁.initialState, M₂.initialState),
              mkHStk inL [] (toOpt a :: revL) (fun _ => []) (fun _ => []) (fun _ => [])⟩ := by
        simp only [TM2.step, hostProg, TM2.stepAux, mkHStk, List.head?_cons, List.tail_cons,
          Option.map_some, Option.isSome_some, cond_true, Option.getD_some]
        rw [update_mkHStk_inK, update_mkHStk_revK]; rfl
      have hrest := ih (toOpt a :: revL) (some (toOpt a))
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] at hrest ⊢
      exact evalsToInTime_step hstep hrest

private def pop_revK_to_outK {N : ℕ} (hN : 2 ≤ N) {αΓ : Type} (toOpt : αΓ → Option Bool)
    (pTop : SProg N) {M₁ M₂ : FinTM2}
    (e₁In : M₁.Γ M₁.k₀ ≃ Bool) (e₁Out : M₁.Γ M₁.k₁ ≃ Bool)
    (e₂In : M₂.Γ M₂.k₀ ≃ Option Bool) (e₂Out : M₂.Γ M₂.k₁ ≃ Bool)
    (retReg : Option (PLab pTop)) (S : Fin N → List (Option Bool)) :
    ∀ (revL : List (Option Bool)) (outL : List Bool) (buf : Option (Option Bool)),
      EvalsToInTime (TM2.step (hostProg hN toOpt pTop e₁In e₁Out e₂In e₂Out))
        ⟨some .outFinal, (buf, retReg, M₁.initialState, M₂.initialState),
          mkHStk [] outL revL S (fun _ => []) (fun _ => [])⟩
        (some ⟨some (.clearUser ⟨0, by omega⟩), (none, retReg, M₁.initialState, M₂.initialState),
          mkHStk [] (revL.reverse.map (fun o => o.getD false) ++ outL) [] S (fun _ => []) (fun _ => [])⟩)
        (revL.length + 1) := by
  intro revL
  induction revL with
  | nil =>
      intro outL buf
      have hstep :
          TM2.step (hostProg hN toOpt pTop e₁In e₁Out e₂In e₂Out)
            ⟨some .outFinal, (buf, retReg, M₁.initialState, M₂.initialState),
              mkHStk [] outL [] S (fun _ => []) (fun _ => [])⟩ =
            some ⟨some (.clearUser ⟨0, by omega⟩), (none, retReg, M₁.initialState, M₂.initialState),
              mkHStk [] ([] ++ outL) [] S (fun _ => []) (fun _ => [])⟩ := by
        simp only [TM2.step, hostProg, TM2.stepAux, mkHStk, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false, List.nil_append]
        rw [update_mkHStk_revK]
      exact evalsToInTime_one hstep
  | cons a revL ih =>
      intro outL buf
      have hstep :
          TM2.step (hostProg hN toOpt pTop e₁In e₁Out e₂In e₂Out)
            ⟨some .outFinal, (buf, retReg, M₁.initialState, M₂.initialState),
              mkHStk [] outL (a :: revL) S (fun _ => []) (fun _ => [])⟩ =
            some ⟨some .outFinal, (some a, retReg, M₁.initialState, M₂.initialState),
              mkHStk [] (a.getD false :: outL) revL S (fun _ => []) (fun _ => [])⟩ := by
        simp only [TM2.step, hostProg, TM2.stepAux, mkHStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some]
        rw [update_mkHStk_revK, update_mkHStk_outK]; rfl
      have hrest := ih (a.getD false :: outL) (some a)
      simp only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
        List.singleton_append] at hrest ⊢
      exact evalsToInTime_step hstep hrest

private def clearUser_one {N : ℕ} (hN : 2 ≤ N) {αΓ : Type} (toOpt : αΓ → Option Bool)
    (pTop : SProg N) {M₁ M₂ : FinTM2}
    (e₁In : M₁.Γ M₁.k₀ ≃ Bool) (e₁Out : M₁.Γ M₁.k₁ ≃ Bool)
    (e₂In : M₂.Γ M₂.k₀ ≃ Option Bool) (e₂Out : M₂.Γ M₂.k₁ ≃ Bool)
    (retReg : Option (PLab pTop)) (outL : List Bool) (i : Fin N) :
    ∀ (xs : List (Option Bool)) (S : Fin N → List (Option Bool)) (buf : Option (Option Bool)),
      S i = xs →
      EvalsToInTime (TM2.step (hostProg hN toOpt pTop e₁In e₁Out e₂In e₂Out))
        ⟨some (.clearUser i), (buf, retReg, M₁.initialState, M₂.initialState),
          mkHStk [] outL [] S (fun _ => []) (fun _ => [])⟩
        (some ⟨some (if h : i.1 + 1 < N then .clearUser ⟨i.1 + 1, h⟩ else .done),
          (none, retReg, M₁.initialState, M₂.initialState),
          mkHStk [] outL [] (Function.update S i []) (fun _ => []) (fun _ => [])⟩)
        (xs.length + 1) := by
  intro xs
  induction xs with
  | nil =>
      intro S buf hS
      have hstep :
          TM2.step (hostProg hN toOpt pTop e₁In e₁Out e₂In e₂Out)
            ⟨some (.clearUser i), (buf, retReg, M₁.initialState, M₂.initialState),
              mkHStk [] outL [] S (fun _ => []) (fun _ => [])⟩ =
            some ⟨some (if h : i.1 + 1 < N then .clearUser ⟨i.1 + 1, h⟩ else .done),
              (none, retReg, M₁.initialState, M₂.initialState),
              mkHStk [] outL [] (Function.update S i []) (fun _ => []) (fun _ => [])⟩ := by
        simp only [TM2.step, hostProg, TM2.stepAux, mkHStk, hS, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false]
        rw [update_mkHStk_user]
      exact evalsToInTime_one hstep
  | cons a xs ih =>
      intro S buf hS
      have hstep :
          TM2.step (hostProg hN toOpt pTop e₁In e₁Out e₂In e₂Out)
            ⟨some (.clearUser i), (buf, retReg, M₁.initialState, M₂.initialState),
              mkHStk [] outL [] S (fun _ => []) (fun _ => [])⟩ =
            some ⟨some (.clearUser i), (some a, retReg, M₁.initialState, M₂.initialState),
              mkHStk [] outL [] (Function.update S i xs) (fun _ => []) (fun _ => [])⟩ := by
        simp only [TM2.step, hostProg, TM2.stepAux, mkHStk, hS, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true]
        rw [update_mkHStk_user]
      have hrest := ih (Function.update S i xs) (some a) (by simp)
      simp only [Function.update_idem] at hrest
      exact evalsToInTime_step hstep hrest

private def clearUser_from {N : ℕ} (hN : 2 ≤ N) {αΓ : Type} (toOpt : αΓ → Option Bool)
    (pTop : SProg N) {M₁ M₂ : FinTM2}
    (e₁In : M₁.Γ M₁.k₀ ≃ Bool) (e₁Out : M₁.Γ M₁.k₁ ≃ Bool)
    (e₂In : M₂.Γ M₂.k₀ ≃ Option Bool) (e₂Out : M₂.Γ M₂.k₁ ≃ Bool)
    (retReg : Option (PLab pTop)) (outL : List Bool) :
    ∀ (rem : ℕ) (i : Fin N) (_hrem : i.1 + rem + 1 = N)
      (S : Fin N → List (Option Bool)) (_hlow : ∀ j : Fin N, j.1 < i.1 → S j = [])
      (buf : Option (Option Bool)),
      EvalsToInTime (TM2.step (hostProg hN toOpt pTop e₁In e₁Out e₂In e₂Out))
        ⟨some (.clearUser i), (buf, retReg, M₁.initialState, M₂.initialState),
          mkHStk [] outL [] S (fun _ => []) (fun _ => [])⟩
        (some ⟨some .done, (none, retReg, M₁.initialState, M₂.initialState),
          mkHStk [] outL [] (fun _ => []) (fun _ => []) (fun _ => [])⟩)
        ((∑ j : Fin N, (S j).length) + (rem + 1)) := by
  intro rem
  induction rem with
  | zero =>
      intro i hrem S hlow buf
      have hnot : ¬ (i.1 + 1 < N) := by omega
      have h1 := clearUser_one hN toOpt pTop e₁In e₁Out e₂In e₂Out retReg outL i (S i) S buf rfl
      simp only [hnot, ↓reduceDIte] at h1
      have hempty : Function.update S i [] = fun _ => [] := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [Function.update]
        · have hlt : j.1 < i.1 := by
            have := j.2; have hne : j.1 ≠ i.1 := fun h => hj (Fin.ext h); omega
          simp [Function.update, hj, hlow j hlt]
      rw [hempty] at h1
      have hle : (S i).length ≤ ∑ j : Fin N, (S j).length :=
        Finset.single_le_sum (f := fun j : Fin N => (S j).length) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      exact evalsToInTime_mono h1 (by omega)
  | succ rem ih =>
      intro i hrem S hlow buf
      have hlt : i.1 + 1 < N := by omega
      have h1 := clearUser_one hN toOpt pTop e₁In e₁Out e₂In e₂Out retReg outL i (S i) S buf rfl
      simp only [hlt, ↓reduceDIte] at h1
      have hlow' : ∀ j : Fin N, j.1 < i.1 + 1 → Function.update S i [] j = [] := by
        intro j hj
        by_cases hjeq : j = i
        · subst hjeq; simp [Function.update]
        · have hne : j.1 ≠ i.1 := fun h => hjeq (Fin.ext h)
          simp [Function.update, hjeq, hlow j (by omega)]
      have hrem' : (⟨i.1 + 1, hlt⟩ : Fin N).1 + rem + 1 = N := by dsimp; omega
      have h2 := ih ⟨i.1 + 1, hlt⟩ hrem' (Function.update S i []) hlow' none
      have hsum := sum_update_length_le S i []
      simp only [List.length_nil, Nat.add_zero] at hsum
      exact evalsToInTime_mono (evalsToInTime_trans h1 h2) (by omega)

/-- Main universal compilation theorem: any `SProg N` whose `SExec` computes `g_fn` in polynomial
time yields a `TM2ComputableInPolyTime` witness. -/
private noncomputable def compileToPolyTime {N : ℕ} (hN : 2 ≤ N)
    {α αΓ : Type} [Fintype αΓ] (eα : α → List αΓ) (toOpt : αΓ → Option Bool)
    {f₁ : List Bool → List Bool} {f₂ : ℕ × List Bool × List Bool → List Bool}
    (hM₁ : TM2ComputableInPolyTime id id f₁)
    (hM₂ : TM2ComputableInPolyTime encTuple id f₂)
    (pTop : SProg N) (g_fn : α → List Bool) (poly : Polynomial ℕ)
    (hspec : ∀ a : α, ∃ S' t,
      SExec f₁ (fun m => hM₁.time.eval m) f₂ (fun m => hM₂.time.eval m)
        pTop (initUserStacks hN ((eα a).map toOpt)) S' t ∧
      S' ⟨1, by omega⟩ = (g_fn a).map some ∧
      t ≤ poly.eval (eα a).length) :
    TM2ComputableInPolyTime eα id g_fn where
  tm := compileTM hN toOpt pTop hM₁.inputAlphabet hM₁.outputAlphabet
    hM₂.inputAlphabet hM₂.outputAlphabet
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 5 * Polynomial.X + Polynomial.C 4 * poly + Polynomial.C (N + 6)
  outputsFun a := by
    have hex := hspec a
    let S' := Classical.choose hex
    let t := Classical.choose (Classical.choose_spec hex)
    have hprops := Classical.choose_spec (Classical.choose_spec hex)
    have hexec : SExec f₁ (fun m => hM₁.time.eval m) f₂ (fun m => hM₂.time.eval m)
        pTop (initUserStacks hN ((eα a).map toOpt)) S' t := hprops.1
    have hout1 : S' ⟨1, by omega⟩ = (g_fn a).map some := hprops.2.1
    have ht_le : t ≤ poly.eval (eα a).length := hprops.2.2
    let tm := compileTM hN toOpt pTop hM₁.inputAlphabet hM₁.outputAlphabet
      hM₂.inputAlphabet hM₂.outputAlphabet
    -- 1. Load `inK → revK → user 0`
    have hInit :
        initList tm (List.map (Equiv.refl αΓ).invFun (eα a)) =
          ⟨some .loadRev, (none, none, hM₁.tm.initialState, hM₂.tm.initialState),
            mkHStk (eα a) [] [] (fun _ => []) (fun _ => []) (fun _ => [])⟩ := by
      simp only [initList]
      congr 1; funext k; (cases k <;> simp [mkHStk, tm, compileTM, Equiv.refl]); rfl
    let hL1 := pop_inK_to_revK hN toOpt pTop hM₁.inputAlphabet hM₁.outputAlphabet
      hM₂.inputAlphabet hM₂.outputAlphabet (eα a) [] none
    simp only [List.append_nil] at hL1
    let hL2 := pop_revK_to_user (hostProg hN toOpt pTop hM₁.inputAlphabet hM₁.outputAlphabet
        hM₂.inputAlphabet hM₂.outputAlphabet) ⟨0, by omega⟩ .loadUser0 (.prog (PLab.entry pTop))
      rfl none hM₁.tm.initialState hM₂.tm.initialState [] [] (fun _ => []) (fun _ => [])
      ((eα a).map toOpt).reverse (fun _ => []) none
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse, List.length_map] at hL2
    -- 2. Execute `pTop`
    have hexRun :=
      SExec.evals hM₁ hM₂
        (hostProg hN toOpt pTop hM₁.inputAlphabet hM₁.outputAlphabet
          hM₂.inputAlphabet hM₂.outputAlphabet)
        (fun _ => rfl) (fun _ => rfl) hexec .outRev id (fun _ => rfl) none none [] []
    let buf' := Classical.choose hexRun
    let ret' := Classical.choose (Classical.choose_spec hexRun)
    let hRun := Classical.choice (Classical.choose_spec (Classical.choose_spec hexRun))
    -- 3. Transfer `user 1 → revK → outK`
    let hO1 := pop_user_to_revK (hostProg hN toOpt pTop hM₁.inputAlphabet hM₁.outputAlphabet
        hM₂.inputAlphabet hM₂.outputAlphabet) ⟨1, by omega⟩ .outRev .outFinal
      rfl ret' hM₁.tm.initialState hM₂.tm.initialState [] [] (fun _ => []) (fun _ => [])
      ((g_fn a).map some) [] S' buf' hout1
    simp only [List.append_nil, List.length_map] at hO1
    let hO2 := pop_revK_to_outK hN toOpt pTop hM₁.inputAlphabet hM₁.outputAlphabet
      hM₂.inputAlphabet hM₂.outputAlphabet ret' (Function.update S' ⟨1, by omega⟩ [])
      ((g_fn a).map some).reverse [] none
    have hO2map :
        ((g_fn a).map some).reverse.reverse.map (fun o => o.getD false) ++ [] = g_fn a := by
      simp [List.map_map, Function.comp_def]
    simp only [List.length_reverse, List.length_map] at hO2
    rw [hO2map] at hO2
    -- 4. Clear all user stacks
    let hClr := clearUser_from hN toOpt pTop hM₁.inputAlphabet hM₁.outputAlphabet
      hM₂.inputAlphabet hM₂.outputAlphabet ret' (g_fn a) (N - 1) ⟨0, by omega⟩
      (by dsimp; omega) (Function.update S' ⟨1, by omega⟩ [])
      (fun j hj => by dsimp at hj; omega) none
    -- 5. Halt at `done`
    have hHaltStep :
        TM2.step (hostProg hN toOpt pTop hM₁.inputAlphabet hM₁.outputAlphabet
            hM₂.inputAlphabet hM₂.outputAlphabet)
          ⟨some .done, (none, ret', hM₁.tm.initialState, hM₂.tm.initialState),
            mkHStk [] (g_fn a) [] (fun _ => []) (fun _ => []) (fun _ => [])⟩ =
          some (haltList tm (List.map (Equiv.refl Bool).invFun (g_fn a))) := by
      simp only [TM2.step, hostProg, TM2.stepAux, haltList, tm, compileTM]
      congr 2; funext k; (cases k <;> simp [mkHStk, Equiv.refl]); rfl
    let hDone := evalsToInTime_one hHaltStep
    -- Combine all phases and bound total time
    let hAll := evalsToInTime_trans hL1 (evalsToInTime_trans hL2
      (evalsToInTime_trans hRun (evalsToInTime_trans hO1
        (evalsToInTime_trans hO2 (evalsToInTime_trans hClr hDone)))))
    -- Bound stack lengths using `SExec.sum_length_le`
    have hSum0 : (∑ i : Fin N, (initUserStacks hN ((eα a).map toOpt) i).length) = (eα a).length := by
      unfold initUserStacks
      have hupd := sum_update_length_le (fun _ : Fin N => ([] : List (Option Bool)))
        ⟨0, by omega⟩ ((eα a).map toOpt)
      simp at hupd
      exact hupd
    have hSum' : (∑ i : Fin N, (S' i).length) ≤ (eα a).length + t := by
      have := SExec.sum_length_le hexec
      omega
    have hOutLen : (g_fn a).length ≤ (eα a).length + t := by
      have h1 : (S' ⟨1, by omega⟩).length ≤ ∑ i : Fin N, (S' i).length :=
        Finset.single_le_sum (f := fun i : Fin N => (S' i).length) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ (⟨1, by omega⟩ : Fin N))
      rw [hout1, List.length_map] at h1
      omega
    have hSumClr :
        (∑ j : Fin N, (Function.update S' ⟨1, by omega⟩ [] j).length) ≤ (eα a).length + t := by
      have hupd := sum_update_length_le S' ⟨1, by omega⟩ []
      simp at hupd
      omega
    have hTimeBound :
        (eα a).length + 1 + ((eα a).length + 1 +
          (t + ((g_fn a).length + 1 + ((g_fn a).length + 1 +
            ((∑ j : Fin N, (Function.update S' ⟨1, by omega⟩ [] j).length) + (N - 1 + 1) + 1))))) ≤
        (Polynomial.C 5 * Polynomial.X + Polynomial.C 4 * poly + Polynomial.C (N + 6)).eval
          (eα a).length := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    change EvalsToInTime (TM2.step (hostProg hN toOpt pTop hM₁.inputAlphabet hM₁.outputAlphabet
        hM₂.inputAlphabet hM₂.outputAlphabet))
      (initList tm (List.map (Equiv.refl αΓ).invFun (eα a)))
      (some (haltList tm (List.map (Equiv.refl Bool).invFun (g_fn a)))) _
    rw [hInit]
    exact evalsToInTime_mono hAll hTimeBound

abbrev dummyΓ : Bool → Type
  | false => Option Bool
  | true => Bool

def dummyStk (l : List (Option Bool)) : ∀ b : Bool, List (dummyΓ b)
  | false => l
  | true => []

/-- Dummy poly-time `FinTM2` for `fun _ => []` with input encoding `encTuple` (used when `g` only
needs oracle 1). -/
noncomputable def dummyM2 :
    TM2ComputableInPolyTime encTuple id (fun _ : ℕ × List Bool × List Bool => ([] : List Bool)) where
  tm :=
    { K := Bool
      kDecidableEq := inferInstance
      kFin := inferInstance
      k₀ := false
      k₁ := true
      Γ := dummyΓ
      Λ := Unit
      main := ()
      ΛFin := inferInstance
      σ := Option (Option Bool)
      initialState := none
      σFin := inferInstance
      Γk₀Fin := inferInstanceAs (Fintype (Option Bool))
      m := fun () =>
        .pop false (fun _ o => o)
          (.branch (fun st => st.isSome) (.goto (fun _ => ())) .halt) }
  inputAlphabet := Equiv.refl (Option Bool)
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 1
  outputsFun a := by
    let tm : FinTM2 :=
      { K := Bool, kDecidableEq := inferInstance, kFin := inferInstance,
        k₀ := false, k₁ := true, Γ := dummyΓ,
        Λ := Unit, main := (), ΛFin := inferInstance,
        σ := Option (Option Bool), initialState := none, σFin := inferInstance,
        Γk₀Fin := inferInstanceAs (Fintype (Option Bool)),
        m := fun () =>
          .pop false (fun _ o => o)
            (.branch (fun st => st.isSome) (.goto (fun _ => ())) .halt) }
    have hloop :
        ∀ (l : List (Option Bool)) (st : Option (Option Bool)),
          EvalsToInTime tm.step ⟨some (), st, dummyStk l⟩
            (some ⟨none, none, dummyStk []⟩) (l.length + 1) := by
      intro l
      induction l with
      | nil =>
          intro st
          refine evalsToInTime_one ?_
          simp only [FinTM2.step, TM2.step, TM2.stepAux, tm, dummyStk,
            List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 2; funext b; cases b <;> simp [Function.update, dummyStk]
      | cons x xs ih =>
          intro st
          have hstep :
              tm.step ⟨some (), st, dummyStk (x :: xs)⟩ =
                some ⟨some (), some x, dummyStk xs⟩ := by
            simp only [FinTM2.step, TM2.step, TM2.stepAux, tm, dummyStk,
              List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
            congr 2; funext b; cases b <;> simp [Function.update, dummyStk]
          exact evalsToInTime_step hstep (ih (some x))
    have hinit :
        initList tm (List.map (Equiv.refl (Option Bool)).invFun (encTuple a)) =
          ⟨some (), none, dummyStk (encTuple a)⟩ := by
      simp only [initList]
      congr 1; funext b; cases b <;> simp [tm, dummyStk, Equiv.refl]
    have hhalt :
        haltList tm (List.map (Equiv.refl Bool).invFun ([] : List Bool)) =
          ⟨none, none, dummyStk []⟩ := by
      simp only [haltList, List.map_nil]
      congr 1; funext b; cases b <;> simp [tm, dummyStk]
    change EvalsToInTime tm.step (initList tm (List.map (Equiv.refl (Option Bool)).invFun (encTuple a)))
      (some (haltList tm (List.map (Equiv.refl Bool).invFun ([] : List Bool)))) _
    rw [hinit, hhalt]
    simpa [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using hloop (encTuple a) none

end YaoSProg


/-! ## Section C: Reusable `SProg` Combinator Library (`SExecLe`) -/

namespace SProgLib

open YaoSProg

abbrev unary (n : ℕ) : List (Option Bool) := List.replicate n (some true)

lemma unary_zero : unary 0 = [] := rfl
lemma unary_succ (n : ℕ) : unary (n + 1) = some true :: unary n := rfl
lemma unary_add (a b : ℕ) : unary (a + b) = unary a ++ unary b :=
  List.replicate_add ..
lemma unary_reverse (n : ℕ) : (unary n).reverse = unary n := by
  simp [unary]
lemma unary_length (n : ℕ) : (unary n).length = n := by
  simp [unary]

def SExecLe {N : ℕ} (f₁ : List Bool → List Bool) (T₁ : ℕ → ℕ)
    (f₂ : ℕ × List Bool × List Bool → List Bool) (T₂ : ℕ → ℕ)
    (p : SProg N) (S S' : Fin N → List (Option Bool)) (b : ℕ) : Prop :=
  ∃ t, SExec f₁ T₁ f₂ T₂ p S S' t ∧ t ≤ b

section BasicRules

variable {N : ℕ} {f₁ : List Bool → List Bool} {T₁ : ℕ → ℕ}
  {f₂ : ℕ × List Bool × List Bool → List Bool} {T₂ : ℕ → ℕ}

lemma SExecLe.of_exec {p : SProg N} {S S' : Fin N → List (Option Bool)} {t : ℕ}
    (h : SExec f₁ T₁ f₂ T₂ p S S' t) : SExecLe f₁ T₁ f₂ T₂ p S S' t :=
  ⟨t, h, le_rfl⟩

lemma SExecLe.mono {p : SProg N} {S S' : Fin N → List (Option Bool)} {b₁ b₂ : ℕ}
    (h : SExecLe f₁ T₁ f₂ T₂ p S S' b₁) (hle : b₁ ≤ b₂) :
    SExecLe f₁ T₁ f₂ T₂ p S S' b₂ := by
  rcases h with ⟨t, ht, htb⟩; exact ⟨t, ht, le_trans htb hle⟩

lemma SExecLe.congr {p : SProg N} {S S₁ S₂ : Fin N → List (Option Bool)} {b : ℕ}
    (h : SExecLe f₁ T₁ f₂ T₂ p S S₁ b) (heq : S₁ = S₂) :
    SExecLe f₁ T₁ f₂ T₂ p S S₂ b :=
  heq ▸ h

lemma SExecLe.nop (S : Fin N → List (Option Bool)) :
    SExecLe f₁ T₁ f₂ T₂ .nop S S 1 :=
  ⟨1, .nop S, le_rfl⟩

lemma SExecLe.push (k : Fin N) (a : Option Bool) (S : Fin N → List (Option Bool)) :
    SExecLe f₁ T₁ f₂ T₂ (.push k a) S (Function.update S k (a :: S k)) 1 :=
  ⟨1, .push k a S, le_rfl⟩

lemma SExecLe.pop (k : Fin N) (S : Fin N → List (Option Bool)) :
    SExecLe f₁ T₁ f₂ T₂ (.pop k) S (Function.update S k (S k).tail) 1 :=
  ⟨1, .pop k S, le_rfl⟩

lemma SExecLe.seq {p₁ p₂ : SProg N} {S₀ S₁ S₂ : Fin N → List (Option Bool)} {b₁ b₂ : ℕ}
    (h₁ : SExecLe f₁ T₁ f₂ T₂ p₁ S₀ S₁ b₁) (h₂ : SExecLe f₁ T₁ f₂ T₂ p₂ S₁ S₂ b₂) :
    SExecLe f₁ T₁ f₂ T₂ (.seq p₁ p₂) S₀ S₂ (b₁ + b₂) := by
  rcases h₁ with ⟨t₁, ht₁, hb₁⟩
  rcases h₂ with ⟨t₂, ht₂, hb₂⟩
  exact ⟨t₁ + t₂, .seq ht₁ ht₂, Nat.add_le_add hb₁ hb₂⟩

lemma SExecLe.branch_nil {k : Fin N} {p₀ p₁ p₂ p₃ : SProg N}
    {S S' : Fin N → List (Option Bool)} {b : ℕ}
    (hk : S k = []) (h : SExecLe f₁ T₁ f₂ T₂ p₀ S S' b) :
    SExecLe f₁ T₁ f₂ T₂ (.branch k p₀ p₁ p₂ p₃) S S' (b + 1) := by
  rcases h with ⟨t, ht, htb⟩; exact ⟨t + 1, .branch_nil hk ht, Nat.add_le_add_right htb 1⟩

lemma SExecLe.branch_none {k : Fin N} {p₀ p₁ p₂ p₃ : SProg N}
    {S S' : Fin N → List (Option Bool)} {b : ℕ} {rest : List (Option Bool)}
    (hk : S k = none :: rest) (h : SExecLe f₁ T₁ f₂ T₂ p₁ S S' b) :
    SExecLe f₁ T₁ f₂ T₂ (.branch k p₀ p₁ p₂ p₃) S S' (b + 1) := by
  rcases h with ⟨t, ht, htb⟩; exact ⟨t + 1, .branch_none hk ht, Nat.add_le_add_right htb 1⟩

lemma SExecLe.branch_false {k : Fin N} {p₀ p₁ p₂ p₃ : SProg N}
    {S S' : Fin N → List (Option Bool)} {b : ℕ} {rest : List (Option Bool)}
    (hk : S k = some false :: rest) (h : SExecLe f₁ T₁ f₂ T₂ p₂ S S' b) :
    SExecLe f₁ T₁ f₂ T₂ (.branch k p₀ p₁ p₂ p₃) S S' (b + 1) := by
  rcases h with ⟨t, ht, htb⟩; exact ⟨t + 1, .branch_false hk ht, Nat.add_le_add_right htb 1⟩

lemma SExecLe.branch_true {k : Fin N} {p₀ p₁ p₂ p₃ : SProg N}
    {S S' : Fin N → List (Option Bool)} {b : ℕ} {rest : List (Option Bool)}
    (hk : S k = some true :: rest) (h : SExecLe f₁ T₁ f₂ T₂ p₃ S S' b) :
    SExecLe f₁ T₁ f₂ T₂ (.branch k p₀ p₁ p₂ p₃) S S' (b + 1) := by
  rcases h with ⟨t, ht, htb⟩; exact ⟨t + 1, .branch_true hk ht, Nat.add_le_add_right htb 1⟩

lemma SExecLe.while_nil {k : Fin N} {body : SProg N} {S : Fin N → List (Option Bool)}
    (hk : S k = []) : SExecLe f₁ T₁ f₂ T₂ (.whileNE k body) S S 1 :=
  ⟨1, .while_nil hk, le_rfl⟩

lemma SExecLe.while_cons {k : Fin N} {body : SProg N}
    {S S₁ S₂ : Fin N → List (Option Bool)} {a : Option Bool} {rest : List (Option Bool)}
    {b₁ b₂ : ℕ}
    (hk : S k = a :: rest)
    (h₁ : SExecLe f₁ T₁ f₂ T₂ body S S₁ b₁)
    (h₂ : SExecLe f₁ T₁ f₂ T₂ (.whileNE k body) S₁ S₂ b₂) :
    SExecLe f₁ T₁ f₂ T₂ (.whileNE k body) S S₂ (1 + b₁ + b₂) := by
  rcases h₁ with ⟨t₁, ht₁, hb₁⟩
  rcases h₂ with ⟨t₂, ht₂, hb₂⟩
  exact ⟨1 + t₁ + t₂, .while_cons hk ht₁ ht₂, by omega⟩

/-! ### 1. `pClear` -/

def pClear (k : Fin N) : SProg N := .whileNE k (.pop k)

lemma pClear_spec (k : Fin N) :
    ∀ (xs : List (Option Bool)) (S : Fin N → List (Option Bool)),
      S k = xs →
      SExecLe f₁ T₁ f₂ T₂ (pClear k) S (Function.update S k []) (2 * xs.length + 1)
  | [], S, hS =>
      (SExecLe.while_nil hS).congr (by funext i; by_cases h : i = k <;> simp [Function.update, h, hS])
  | a :: xs, S, hS => by
      have h1 : SExecLe f₁ T₁ f₂ T₂ (.pop k) S (Function.update S k xs) 1 := by
        simpa [hS] using SExecLe.pop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) k S
      have h2 := pClear_spec k xs (Function.update S k xs) (by simp)
      simp only [Function.update_idem] at h2
      exact (SExecLe.while_cons hS h1 h2).mono (by simp; omega)

/-! ### 2. `pMove1` -/

def pMove1 (src dst : Fin N) : SProg N :=
  .branch src .nop
    (.seq (.pop src) (.push dst none))
    (.seq (.pop src) (.push dst (some false)))
    (.seq (.pop src) (.push dst (some true)))

lemma pMove1_nil {src dst : Fin N} (S : Fin N → List (Option Bool)) (hS : S src = []) :
    SExecLe f₁ T₁ f₂ T₂ (pMove1 src dst) S S 2 :=
  SExecLe.branch_nil hS (SExecLe.nop S)

lemma pMove1_cons {src dst : Fin N} (hne : src ≠ dst)
    (S : Fin N → List (Option Bool)) {a : Option Bool} {xs : List (Option Bool)}
    (hS : S src = a :: xs) :
    SExecLe f₁ T₁ f₂ T₂ (pMove1 src dst) S
      (Function.update (Function.update S src xs) dst (a :: S dst)) 3 := by
  have hpop : SExecLe f₁ T₁ f₂ T₂ (.pop src) S (Function.update S src xs) 1 := by
    simpa [hS] using SExecLe.pop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) src S
  have hpush : SExecLe f₁ T₁ f₂ T₂ (.push dst a) (Function.update S src xs)
      (Function.update (Function.update S src xs) dst (a :: S dst)) 1 := by
    have h := SExecLe.push (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) dst a (Function.update S src xs)
    simpa [Function.update, hne.symm] using h
  cases a with
  | none => exact SExecLe.branch_none hS (SExecLe.seq hpop hpush)
  | some b =>
      cases b with
      | false => exact SExecLe.branch_false hS (SExecLe.seq hpop hpush)
      | true => exact SExecLe.branch_true hS (SExecLe.seq hpop hpush)

/-! ### 3. `pRevMove` -/

def pRevMove (src dst : Fin N) : SProg N := .whileNE src (pMove1 src dst)

lemma pRevMove_spec {src dst : Fin N} (hne : src ≠ dst) :
    ∀ (xs : List (Option Bool)) (S : Fin N → List (Option Bool)),
      S src = xs →
      SExecLe f₁ T₁ f₂ T₂ (pRevMove src dst) S
        (Function.update (Function.update S src []) dst (xs.reverse ++ S dst))
        (4 * xs.length + 1)
  | [], S, hS =>
      (SExecLe.while_nil hS).congr (by
        funext i
        by_cases h1 : i = dst
        · subst h1; simp [Function.update]
        · by_cases h2 : i = src
          · subst h2; simp [Function.update, h1, hS]
          · simp [Function.update, h1, h2])
  | a :: xs, S, hS => by
      have h1 := pMove1_cons (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) hne S hS
      have h2 := pRevMove_spec hne xs (Function.update (Function.update S src xs) dst (a :: S dst))
        (by simp [Function.update, hne])
      have hupd :
          Function.update (Function.update (Function.update (Function.update S src xs) dst (a :: S dst)) src [])
            dst (xs.reverse ++ Function.update (Function.update S src xs) dst (a :: S dst) dst) =
          Function.update (Function.update S src []) dst ((a :: xs).reverse ++ S dst) := by
        funext i
        by_cases h1 : i = dst
        · subst h1; simp [Function.update]
        · by_cases h2 : i = src
          · subst h2; simp [Function.update]
          · simp [Function.update, h1, h2]
      exact ((SExecLe.while_cons hS h1 h2).congr hupd).mono (by simp; omega)

/-! ### 4. `pCopyRev` and 5. `pCopy` -/

def pCopyRev (src d1 d2 : Fin N) : SProg N :=
  .whileNE src (.branch src .nop
    (.seq (.pop src) (.seq (.push d1 none) (.push d2 none)))
    (.seq (.pop src) (.seq (.push d1 (some false)) (.push d2 (some false))))
    (.seq (.pop src) (.seq (.push d1 (some true)) (.push d2 (some true)))))

lemma pCopyRev_spec {src d1 d2 : Fin N} (h01 : src ≠ d1) (h02 : src ≠ d2) (h12 : d1 ≠ d2) :
    ∀ (xs : List (Option Bool)) (S : Fin N → List (Option Bool)),
      S src = xs →
      SExecLe f₁ T₁ f₂ T₂ (pCopyRev src d1 d2) S
        (Function.update (Function.update (Function.update S src []) d1 (xs.reverse ++ S d1))
          d2 (xs.reverse ++ S d2))
        (5 * xs.length + 1)
  | [], S, hS =>
      (SExecLe.while_nil hS).congr (by
        funext i
        by_cases h2 : i = d2
        · subst h2; simp [Function.update]
        · by_cases h1 : i = d1
          · subst h1; simp [Function.update, h2]
          · by_cases h0 : i = src
            · subst h0; simp [Function.update, h1, h2, hS]
            · simp [Function.update, h0, h1, h2])
  | a :: xs, S, hS => by
      have hstep :
          SExecLe f₁ T₁ f₂ T₂
            (.branch src .nop
              (.seq (.pop src) (.seq (.push d1 none) (.push d2 none)))
              (.seq (.pop src) (.seq (.push d1 (some false)) (.push d2 (some false))))
              (.seq (.pop src) (.seq (.push d1 (some true)) (.push d2 (some true)))))
            S
            (Function.update (Function.update (Function.update S src xs) d1 (a :: S d1))
              d2 (a :: S d2))
            4 := by
        have hp : SExecLe f₁ T₁ f₂ T₂ (.pop src) S (Function.update S src xs) 1 := by
          simpa [hS] using SExecLe.pop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) src S
        have hq1 : SExecLe f₁ T₁ f₂ T₂ (.push d1 a) (Function.update S src xs)
            (Function.update (Function.update S src xs) d1 (a :: S d1)) 1 := by
          simpa [Function.update, h01.symm] using
            SExecLe.push (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) d1 a (Function.update S src xs)
        have hq2 : SExecLe f₁ T₁ f₂ T₂ (.push d2 a)
            (Function.update (Function.update S src xs) d1 (a :: S d1))
            (Function.update (Function.update (Function.update S src xs) d1 (a :: S d1)) d2 (a :: S d2)) 1 := by
          simpa [Function.update, h02.symm, h12.symm] using
            SExecLe.push (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) d2 a
              (Function.update (Function.update S src xs) d1 (a :: S d1))
        cases a with
        | none => exact SExecLe.branch_none hS (SExecLe.seq hp (SExecLe.seq hq1 hq2))
        | some b =>
            cases b with
            | false => exact SExecLe.branch_false hS (SExecLe.seq hp (SExecLe.seq hq1 hq2))
            | true => exact SExecLe.branch_true hS (SExecLe.seq hp (SExecLe.seq hq1 hq2))
      have hrest := pCopyRev_spec h01 h02 h12 xs
        (Function.update (Function.update (Function.update S src xs) d1 (a :: S d1)) d2 (a :: S d2))
        (by simp [Function.update, h01, h02])
      have hupd :
          Function.update
            (Function.update
              (Function.update
                (Function.update (Function.update (Function.update S src xs) d1 (a :: S d1)) d2 (a :: S d2))
                src [])
              d1 (xs.reverse ++ Function.update (Function.update (Function.update S src xs) d1 (a :: S d1)) d2 (a :: S d2) d1))
            d2 (xs.reverse ++ Function.update (Function.update (Function.update S src xs) d1 (a :: S d1)) d2 (a :: S d2) d2) =
          Function.update (Function.update (Function.update S src []) d1 ((a :: xs).reverse ++ S d1))
            d2 ((a :: xs).reverse ++ S d2) := by
        funext i
        by_cases h2 : i = d2
        · subst h2; simp [Function.update]
        · by_cases h1 : i = d1
          · subst h1; simp [Function.update, h2]
          · by_cases h0 : i = src
            · subst h0; simp [Function.update, h1, h2]
            · simp [Function.update, h0, h1, h2]
      exact ((SExecLe.while_cons hS hstep hrest).congr hupd).mono (by simp; omega)

def pCopy (src dst tmp : Fin N) : SProg N :=
  .seq (pRevMove src tmp) (pCopyRev tmp src dst)

lemma pCopy_spec {src dst tmp : Fin N} (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (S : Fin N → List (Option Bool)) (htmp : S tmp = []) :
    SExecLe f₁ T₁ f₂ T₂ (pCopy src dst tmp) S
      (Function.update S dst (S src ++ S dst))
      (9 * (S src).length + 2) := by
  have h1 := pRevMove_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) hst (S src) S rfl
  simp only [htmp, List.append_nil] at h1
  have h2 := pCopyRev_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) hst.symm hdt.symm hsd
    (S src).reverse (Function.update (Function.update S src []) tmp (S src).reverse) (by simp)
  have hupd :
      Function.update
        (Function.update
          (Function.update (Function.update (Function.update S src []) tmp (S src).reverse) tmp [])
          src ((S src).reverse.reverse ++ Function.update (Function.update S src []) tmp (S src).reverse src))
        dst ((S src).reverse.reverse ++ Function.update (Function.update S src []) tmp (S src).reverse dst) =
      Function.update S dst (S src ++ S dst) := by
    funext i
    by_cases hd : i = dst
    · subst hd; simp [Function.update, hsd.symm, hdt]
    · by_cases hs : i = src
      · subst hs; simp [Function.update, hd, hst]
      · by_cases ht : i = tmp
        · subst ht; simp [Function.update, hd, hs, htmp]
        · simp [Function.update, hd, hs, ht]
  exact ((SExecLe.seq h1 h2).congr hupd).mono (by simp; omega)

/-! ### 6. `pLenUnary` -/

def pLenUnary (src dst tmp : Fin N) : SProg N :=
  .seq (.whileNE src (.seq (pMove1 src tmp) (.push dst (some true)))) (pRevMove tmp src)

lemma pLenUnary_loop {src dst tmp : Fin N} (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) :
    ∀ (xs : List (Option Bool)) (S : Fin N → List (Option Bool)),
      S src = xs →
      SExecLe f₁ T₁ f₂ T₂
        (.whileNE src (.seq (pMove1 src tmp) (.push dst (some true)))) S
        (Function.update (Function.update (Function.update S src []) tmp (xs.reverse ++ S tmp))
          dst (unary xs.length ++ S dst))
        (5 * xs.length + 1)
  | [], S, hS =>
      (SExecLe.while_nil hS).congr (by
        funext i
        by_cases hd : i = dst
        · subst hd; simp [Function.update]
        · by_cases ht : i = tmp
          · subst ht; simp [Function.update, hd]
          · by_cases hs : i = src
            · subst hs; simp [Function.update, hd, ht, hS]
            · simp [Function.update, hd, ht, hs])
  | a :: xs, S, hS => by
      have h1 := pMove1_cons (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) hst S hS
      have h2 : SExecLe f₁ T₁ f₂ T₂ (.push dst (some true))
          (Function.update (Function.update S src xs) tmp (a :: S tmp))
          (Function.update (Function.update (Function.update S src xs) tmp (a :: S tmp))
            dst (some true :: S dst)) 1 := by
        simpa [Function.update, hsd.symm, hdt] using
          SExecLe.push (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) dst (some true)
            (Function.update (Function.update S src xs) tmp (a :: S tmp))
      have hrest := pLenUnary_loop hsd hst hdt xs
        (Function.update (Function.update (Function.update S src xs) tmp (a :: S tmp))
          dst (some true :: S dst))
        (by simp [Function.update, hsd, hst])
      have hupd :
          Function.update
            (Function.update
              (Function.update
                (Function.update (Function.update (Function.update S src xs) tmp (a :: S tmp))
                  dst (some true :: S dst))
                src [])
              tmp (xs.reverse ++ Function.update (Function.update (Function.update S src xs) tmp (a :: S tmp))
                dst (some true :: S dst) tmp))
            dst (unary xs.length ++ Function.update (Function.update (Function.update S src xs) tmp (a :: S tmp))
              dst (some true :: S dst) dst) =
          Function.update (Function.update (Function.update S src []) tmp ((a :: xs).reverse ++ S tmp))
            dst (unary (a :: xs).length ++ S dst) := by
        funext i
        by_cases hd : i = dst
        · have hun : unary xs.length ++ some true :: S dst = unary (xs.length + 1) ++ S dst := by
            rw [unary_add, List.append_assoc]; rfl
          subst hd; simp [Function.update, hun]
        · by_cases ht : i = tmp
          · subst ht; simp [Function.update, hd]
          · by_cases hs : i = src
            · subst hs; simp [Function.update, hd, ht]
            · simp [Function.update, hd, ht, hs]
      exact ((SExecLe.while_cons hS (SExecLe.seq h1 h2) hrest).congr hupd).mono (by simp; omega)

lemma pLenUnary_spec {src dst tmp : Fin N} (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (S : Fin N → List (Option Bool)) (htmp : S tmp = []) :
    SExecLe f₁ T₁ f₂ T₂ (pLenUnary src dst tmp) S
      (Function.update S dst (unary (S src).length ++ S dst))
      (9 * (S src).length + 2) := by
  have h1 := pLenUnary_loop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) hsd hst hdt (S src) S rfl
  simp only [htmp, List.append_nil] at h1
  have h2 := pRevMove_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) hst.symm (S src).reverse
    (Function.update (Function.update (Function.update S src []) tmp (S src).reverse)
      dst (unary (S src).length ++ S dst))
    (by simp [Function.update, hdt.symm])
  have hupd :
      Function.update
        (Function.update
          (Function.update (Function.update (Function.update S src []) tmp (S src).reverse)
            dst (unary (S src).length ++ S dst))
          tmp [])
        src ((S src).reverse.reverse ++
          Function.update (Function.update (Function.update S src []) tmp (S src).reverse)
            dst (unary (S src).length ++ S dst) src) =
      Function.update S dst (unary (S src).length ++ S dst) := by
    funext i
    by_cases hs : i = src
    · subst hs; simp [Function.update, hsd, hst]
    · by_cases ht : i = tmp
      · subst ht; simp [Function.update, hs, hdt.symm, htmp]
      · by_cases hd : i = dst
        · subst hd; simp [Function.update, hs, ht]
        · simp [Function.update, hs, ht, hd]
  exact ((SExecLe.seq h1 h2).congr hupd).mono (by simp; omega)

/-! ### 7. `pPushUnary` and 8. `pAddMulUnary` -/

def pPushUnary (k : Fin N) : ℕ → SProg N
  | 0 => .nop
  | m + 1 => .seq (.push k (some true)) (pPushUnary k m)

lemma pPushUnary_spec (k : Fin N) :
    ∀ (m : ℕ) (S : Fin N → List (Option Bool)),
      SExecLe f₁ T₁ f₂ T₂ (pPushUnary k m) S (Function.update S k (unary m ++ S k)) (m + 1)
  | 0, S =>
      (SExecLe.nop S).congr (by funext i; by_cases h : i = k <;> simp [Function.update, h])
  | m + 1, S => by
      have h1 := SExecLe.push (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) k (some true) S
      have h2 := pPushUnary_spec k m (Function.update S k (some true :: S k))
      have hupd :
          Function.update (Function.update S k (some true :: S k)) k
            (unary m ++ Function.update S k (some true :: S k) k) =
          Function.update S k (unary (m + 1) ++ S k) := by
        funext i
        by_cases h : i = k
        · have hun : unary m ++ some true :: S k = unary (m + 1) ++ S k := by
            rw [unary_add, List.append_assoc]; rfl
          subst h; simp [Function.update, hun]
        · simp [Function.update, h]
      exact ((SExecLe.seq h1 h2).congr hupd).mono (by omega)

def pAddMulUnary (a b dst t1 t2 : Fin N) : SProg N :=
  .seq (pCopy a t1 t2) (.whileNE t1 (.seq (.pop t1) (pCopy b dst t2)))

lemma pAddMulUnary_loop {b dst t1 t2 : Fin N}
    (hbd : b ≠ dst) (hb1 : b ≠ t1) (hb2 : b ≠ t2)
    (hd1 : dst ≠ t1) (hd2 : dst ≠ t2) (h12 : t1 ≠ t2) :
    ∀ (m n : ℕ) (S : Fin N → List (Option Bool)),
      S t1 = unary m → S b = unary n → S t2 = [] →
      SExecLe f₁ T₁ f₂ T₂ (.whileNE t1 (.seq (.pop t1) (pCopy b dst t2))) S
        (Function.update (Function.update S t1 []) dst (unary (m * n) ++ S dst))
        (m * (9 * n + 4) + 1)
  | 0, n, S, ht1, _, _ =>
      ((SExecLe.while_nil ht1).congr (by
        funext i
        by_cases hd : i = dst
        · subst hd; simp [Function.update]
        · by_cases h1 : i = t1
          · subst h1; simp [Function.update, hd, ht1]
          · simp [Function.update, hd, h1])).mono (by simp)
  | m + 1, n, S, ht1, hb, ht2 => by
      have hpop : SExecLe f₁ T₁ f₂ T₂ (.pop t1) S (Function.update S t1 (unary m)) 1 := by
        simpa [ht1, unary_succ] using SExecLe.pop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) t1 S
      have hcp := pCopy_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) hbd hb2 hd2
        (Function.update S t1 (unary m)) (by simp [Function.update, h12.symm, ht2])
      have hS1b : Function.update S t1 (unary m) b = unary n := by simp [Function.update, hb1, hb]
      rw [hS1b, unary_length] at hcp
      have hrest := pAddMulUnary_loop hbd hb1 hb2 hd1 hd2 h12 m n
        (Function.update (Function.update S t1 (unary m)) dst (unary n ++ Function.update S t1 (unary m) dst))
        (by simp [Function.update, hd1.symm])
        (by simp [Function.update, hbd, hb1, hb])
        (by simp [Function.update, hd2.symm, h12.symm, ht2])
      have hupd :
          Function.update
            (Function.update
              (Function.update (Function.update S t1 (unary m)) dst
                (unary n ++ Function.update S t1 (unary m) dst))
              t1 [])
            dst (unary (m * n) ++
              Function.update (Function.update S t1 (unary m)) dst
                (unary n ++ Function.update S t1 (unary m) dst) dst) =
          Function.update (Function.update S t1 []) dst (unary ((m + 1) * n) ++ S dst) := by
        funext i
        by_cases hd : i = dst
        · have hun : unary (m * n) ++ (unary n ++ S dst) = unary ((m + 1) * n) ++ S dst := by
            rw [← List.append_assoc, ← unary_add]; congr 2; ring
          subst hd; simp [Function.update, hd1, hun]
        · by_cases h1 : i = t1
          · subst h1; simp [Function.update, hd]
          · simp [Function.update, hd, h1]
      exact ((SExecLe.while_cons ht1 (SExecLe.seq hpop hcp) hrest).congr hupd).mono (by
        have : (m + 1) * (9 * n + 4) = m * (9 * n + 4) + (9 * n + 4) := by ring
        omega)

lemma pAddMulUnary_spec {a b dst t1 t2 : Fin N}
    (_hab : a ≠ b) (had : a ≠ dst) (ha1 : a ≠ t1) (ha2 : a ≠ t2)
    (hbd : b ≠ dst) (hb1 : b ≠ t1) (hb2 : b ≠ t2)
    (hd1 : dst ≠ t1) (hd2 : dst ≠ t2) (h12 : t1 ≠ t2)
    (m n : ℕ) (S : Fin N → List (Option Bool))
    (ha : S a = unary m) (hb : S b = unary n) (ht1 : S t1 = []) (ht2 : S t2 = []) :
    SExecLe f₁ T₁ f₂ T₂ (pAddMulUnary a b dst t1 t2) S
      (Function.update S dst (unary (m * n) ++ S dst))
      (15 * (m + 1) * (n + 1)) := by
  have h1 := pCopy_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) ha1 ha2 h12 S ht2
  rw [ha, ht1, List.append_nil, unary_length] at h1
  have h2 := pAddMulUnary_loop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂)
    hbd hb1 hb2 hd1 hd2 h12 m n (Function.update S t1 (unary m))
    (by simp) (by simp [Function.update, hb1, hb]) (by simp [Function.update, h12.symm, ht2])
  have hupd :
      Function.update (Function.update (Function.update S t1 (unary m)) t1 []) dst
        (unary (m * n) ++ Function.update S t1 (unary m) dst) =
      Function.update S dst (unary (m * n) ++ S dst) := by
    funext i
    by_cases hd : i = dst
    · subst hd; simp [Function.update, hd1]
    · by_cases h1' : i = t1
      · subst h1'; simp [Function.update, hd, ht1]
      · simp [Function.update, hd, h1']
  exact ((SExecLe.seq h1 h2).congr hupd).mono (by nlinarith)

/-! ### 9. `pPowUnary` -/

def pPowUnary (base dst t1 t2 t3 : Fin N) : ℕ → SProg N
  | 0 => .push dst (some true)
  | d + 1 =>
      .seq (pPowUnary base dst t1 t2 t3 d)
        (.seq (pAddMulUnary base dst t3 t1 t2)
          (.seq (pClear dst) (pRevMove t3 dst)))

def powTimeBound (d m : ℕ) : ℕ :=
  (d + 1) * (40 * (m + 1) * max 1 (m ^ d))

lemma pPowUnary_spec {base dst t1 t2 t3 : Fin N}
    (hbd : base ≠ dst) (hb1 : base ≠ t1) (hb2 : base ≠ t2) (hb3 : base ≠ t3)
    (hd1 : dst ≠ t1) (hd2 : dst ≠ t2) (hd3 : dst ≠ t3)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3) :
    ∀ (d m : ℕ) (S : Fin N → List (Option Bool)),
      S base = unary m → S dst = [] → S t1 = [] → S t2 = [] → S t3 = [] →
      SExecLe f₁ T₁ f₂ T₂ (pPowUnary base dst t1 t2 t3 d) S
        (Function.update S dst (unary (m ^ d)))
        (powTimeBound d m)
  | 0, m, S, _, hdst, _, _, _ => by
      have h1 := SExecLe.push (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) dst (some true) S
      rw [hdst] at h1
      exact h1.mono (by unfold powTimeBound; simp; omega)
  | d + 1, m, S, hbase, hdst, ht1, ht2, ht3 => by
      have h1 := pPowUnary_spec hbd hb1 hb2 hb3 hd1 hd2 hd3 h12 h13 h23 d m S
        hbase hdst ht1 ht2 ht3
      let S1 := Function.update S dst (unary (m ^ d))
      have h2 := pAddMulUnary_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂)
        hbd hb3 hb1 hb2 hd3 hd1 hd2 h13.symm h23.symm h12 m (m ^ d) S1
        (by simp [S1, hbd, hbase])
        (by simp [S1])
        (by simp [S1, hd1.symm, ht1])
        (by simp [S1, hd2.symm, ht2])
      have hS1t3 : S1 t3 = [] := by simp [S1, hd3.symm, ht3]
      simp only [hS1t3, List.append_nil] at h2
      let S2 := Function.update S1 t3 (unary (m * m ^ d))
      have h3 := pClear_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) dst (unary (m ^ d)) S2
        (by simp [S2, S1, Function.update, hd3])
      let S3 := Function.update S2 dst []
      have h4 := pRevMove_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) hd3.symm
        (unary (m * m ^ d)) S3 (by simp [S3, S2, Function.update, hd3.symm])
      have hupd :
          Function.update (Function.update S3 t3 []) dst
            ((unary (m * m ^ d)).reverse ++ S3 dst) =
          Function.update S dst (unary (m ^ (d + 1))) := by
        funext i
        by_cases hd : i = dst
        · subst hd
          have hpow : m * m ^ d = m ^ (d + 1) := by rw [pow_succ']
          simp [S3, S2, S1, Function.update, hpow]
        · by_cases h3' : i = t3
          · subst h3'; simp [Function.update, hd, ht3]
          · simp [S3, S2, S1, Function.update, hd, h3']
      have hmax_le : max 1 (m ^ d) ≤ max 1 (m ^ (d + 1)) := by
        cases m with
        | zero => cases d <;> simp
        | succ m' =>
            have h1' : 1 ≤ (m' + 1) ^ d := Nat.one_le_pow _ _ (by omega)
            have h2' : (m' + 1) ^ d ≤ (m' + 1) ^ (d + 1) :=
              Nat.pow_le_pow_right (by omega) (Nat.le_succ d)
            omega
      have htime :
          powTimeBound d m + (15 * (m + 1) * (m ^ d + 1) +
            (2 * (unary (m ^ d)).length + 1 + (4 * (unary (m * m ^ d)).length + 1))) ≤
          powTimeBound (d + 1) m := by
        simp only [unary_length, powTimeBound]
        have hm_pow : m * m ^ d = m ^ (d + 1) := by rw [pow_succ']
        rw [hm_pow]
        set M := max 1 (m ^ (d + 1))
        have hmd : m ^ d ≤ M := le_trans (le_max_right _ _) hmax_le
        have hmd1 : m ^ (d + 1) ≤ M := le_max_right _ _
        have h1m : 1 ≤ M := le_max_left _ _
        have hprev : (d + 1) * (40 * (m + 1) * max 1 (m ^ d)) ≤ (d + 1) * (40 * (m + 1) * M) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmax_le)
        have hcur : 15 * (m + 1) * (m ^ d + 1) + (2 * m ^ d + 1 + (4 * m ^ (d + 1) + 1)) ≤
            40 * (m + 1) * M := by nlinarith
        have hstep : (d + 1 + 1) * (40 * (m + 1) * M) =
            (d + 1) * (40 * (m + 1) * M) + 40 * (m + 1) * M := by ring
        omega
      exact ((SExecLe.seq h1 (SExecLe.seq h2 (SExecLe.seq h3 h4))).congr hupd).mono htime

/-! ### 10. `pEvalPolyUnary` -/

def pEvalPolyAux (P : Polynomial ℕ) (x dst t1 t2 t3 t4 : Fin N) : ℕ → SProg N
  | 0 => .nop
  | r + 1 =>
      let c := P.coeff r
      if c = 0 then pEvalPolyAux P x dst t1 t2 t3 t4 r
      else
        .seq (pEvalPolyAux P x dst t1 t2 t3 t4 r)
          (.seq (pPowUnary x t4 t1 t2 t3 r)
            (.seq (pPushUnary t1 c)
              (.seq (pAddMulUnary t1 t4 dst t2 t3)
                (.seq (pClear t1) (pClear t4)))))

def pEvalPolyUnary (P : Polynomial ℕ) (x dst t1 t2 t3 t4 : Fin N) : SProg N :=
  pEvalPolyAux P x dst t1 t2 t3 t4 (P.natDegree + 1)

noncomputable def evalPolyBoundPoly (P : Polynomial ℕ) : ℕ → Polynomial ℕ
  | 0 => 1
  | r + 1 =>
      let c := P.coeff r
      if c = 0 then evalPolyBoundPoly P r
      else
        evalPolyBoundPoly P r +
          Polynomial.C ((r + 1) * 40) * (Polynomial.X + 1) * (Polynomial.X ^ r + 1) +
          Polynomial.C (15 * (c + 1) + 4 * c + 10) * (Polynomial.X ^ r + 1)

lemma pEvalPolyAux_spec (P : Polynomial ℕ) {x dst t1 t2 t3 t4 : Fin N}
    (hxd : x ≠ dst) (hx1 : x ≠ t1) (hx2 : x ≠ t2) (hx3 : x ≠ t3) (hx4 : x ≠ t4)
    (hd1 : dst ≠ t1) (hd2 : dst ≠ t2) (hd3 : dst ≠ t3) (hd4 : dst ≠ t4)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h14 : t1 ≠ t4)
    (h23 : t2 ≠ t3) (h24 : t2 ≠ t4) (h34 : t3 ≠ t4) :
    ∀ (r m : ℕ) (S : Fin N → List (Option Bool)),
      S x = unary m → S t1 = [] → S t2 = [] → S t3 = [] → S t4 = [] →
      SExecLe f₁ T₁ f₂ T₂ (pEvalPolyAux P x dst t1 t2 t3 t4 r) S
        (Function.update S dst (unary (∑ i ∈ Finset.range r, P.coeff i * m ^ i) ++ S dst))
        ((evalPolyBoundPoly P r).eval m)
  | 0, m, S, _, _, _, _, _ =>
      ((SExecLe.nop S).congr (by
        funext i; by_cases h : i = dst <;> simp [Function.update, h])).mono (by
        simp [evalPolyBoundPoly])
  | r + 1, m, S, hx, ht1, ht2, ht3, ht4 => by
      simp only [pEvalPolyAux, evalPolyBoundPoly]
      split_ifs with hc
      · have h := pEvalPolyAux_spec P hxd hx1 hx2 hx3 hx4 hd1 hd2 hd3 hd4 h12 h13 h14 h23 h24 h34
          r m S hx ht1 ht2 ht3 ht4
        simpa [Finset.sum_range_succ, hc] using h
      · have h0 := pEvalPolyAux_spec P hxd hx1 hx2 hx3 hx4 hd1 hd2 hd3 hd4 h12 h13 h14 h23 h24 h34
          r m S hx ht1 ht2 ht3 ht4
        let prev := ∑ i ∈ Finset.range r, P.coeff i * m ^ i
        let S0 := Function.update S dst (unary prev ++ S dst)
        have h1 := pPowUnary_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂)
          hx4 hx1 hx2 hx3 h14.symm h24.symm h34.symm h12 h13 h23 r m S0
          (by simp [S0, hxd, hx])
          (by simp [S0, hd4.symm, ht4])
          (by simp [S0, hd1.symm, ht1])
          (by simp [S0, hd2.symm, ht2])
          (by simp [S0, hd3.symm, ht3])
        let S1 := Function.update S0 t4 (unary (m ^ r))
        have h2 := pPushUnary_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) t1 (P.coeff r) S1
        have hS1t1 : S1 t1 = [] := by simp [S1, S0, Function.update, h14, hd1.symm, ht1]
        rw [hS1t1, List.append_nil] at h2
        let S2 := Function.update S1 t1 (unary (P.coeff r))
        have h3 := pAddMulUnary_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂)
          h14 hd1.symm h12 h13 hd4.symm h24.symm h34.symm hd2 hd3 h23 (P.coeff r) (m ^ r) S2
          (by simp [S2])
          (by simp [S2, S1, Function.update, h14.symm])
          (by simp [S2, S1, S0, Function.update, h12.symm, h24, hd2.symm, ht2])
          (by simp [S2, S1, S0, Function.update, h13.symm, h34, hd3.symm, ht3])
        let S3 := Function.update S2 dst (unary (P.coeff r * m ^ r) ++ S2 dst)
        have h4 := pClear_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) t1 (unary (P.coeff r)) S3
          (by simp [S3, S2, Function.update, hd1.symm])
        let S4 := Function.update S3 t1 []
        have h5 := pClear_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) t4 (unary (m ^ r)) S4
          (by simp [S4, S3, S2, S1, Function.update, h14.symm, hd4.symm])
        have hupd :
            Function.update S4 t4 [] =
              Function.update S dst (unary (∑ i ∈ Finset.range (r + 1), P.coeff i * m ^ i) ++ S dst) := by
          funext i
          by_cases h4' : i = t4
          · subst h4'; simp [Function.update, hd4.symm, ht4]
          · by_cases h1' : i = t1
            · subst h1'; simp [S4, S3, S2, S1, S0, Function.update, h4', hd1.symm, ht1]
            · by_cases hd : i = dst
              · have hun : unary (P.coeff r * m ^ r) ++ (unary prev ++ S dst) =
                    unary (∑ i ∈ Finset.range (r + 1), P.coeff i * m ^ i) ++ S dst := by
                  rw [← List.append_assoc, ← unary_add, Finset.sum_range_succ, Nat.add_comm]
                subst hd; simp [S4, S3, S2, S1, S0, Function.update, h4', h1', hun]
              · simp [S4, S3, S2, S1, S0, Function.update, h4', h1', hd]
        have htime :
            (evalPolyBoundPoly P r).eval m +
              (powTimeBound r m +
                ((P.coeff r + 1) +
                  (15 * (P.coeff r + 1) * (m ^ r + 1) +
                    (2 * (unary (P.coeff r)).length + 1 + (2 * (unary (m ^ r)).length + 1))))) ≤
            (evalPolyBoundPoly P r +
              Polynomial.C ((r + 1) * 40) * (Polynomial.X + 1) * (Polynomial.X ^ r + 1) +
              Polynomial.C (15 * (P.coeff r + 1) + 4 * P.coeff r + 10) * (Polynomial.X ^ r + 1)).eval m := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            Polynomial.eval_pow, Polynomial.eval_one, unary_length, powTimeBound]
          have hmax : max 1 (m ^ r) ≤ m ^ r + 1 := by omega
          have hp1 : (r + 1) * (40 * (m + 1) * max 1 (m ^ r)) ≤
              (r + 1) * 40 * (m + 1) * (m ^ r + 1) := by
            calc (r + 1) * (40 * (m + 1) * max 1 (m ^ r))
                = (r + 1) * 40 * (m + 1) * max 1 (m ^ r) := by ring
              _ ≤ (r + 1) * 40 * (m + 1) * (m ^ r + 1) := Nat.mul_le_mul_left _ hmax
          have hp2 : (P.coeff r + 1) + (15 * (P.coeff r + 1) * (m ^ r + 1) +
              (2 * P.coeff r + 1 + (2 * m ^ r + 1))) ≤
              (15 * (P.coeff r + 1) + 4 * P.coeff r + 10) * (m ^ r + 1) := by
            set cc := P.coeff r
            set pp := m ^ r
            nlinarith
          omega
        exact ((SExecLe.seq h0 (SExecLe.seq h1 (SExecLe.seq h2 (SExecLe.seq h3 (SExecLe.seq h4 h5))))).congr hupd).mono htime

lemma pEvalPolyUnary_spec (P : Polynomial ℕ) {x dst t1 t2 t3 t4 : Fin N}
    (hxd : x ≠ dst) (hx1 : x ≠ t1) (hx2 : x ≠ t2) (hx3 : x ≠ t3) (hx4 : x ≠ t4)
    (hd1 : dst ≠ t1) (hd2 : dst ≠ t2) (hd3 : dst ≠ t3) (hd4 : dst ≠ t4)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h14 : t1 ≠ t4)
    (h23 : t2 ≠ t3) (h24 : t2 ≠ t4) (h34 : t3 ≠ t4)
    {m : ℕ} (S : Fin N → List (Option Bool))
    (hx : S x = unary m) (ht1 : S t1 = []) (ht2 : S t2 = []) (ht3 : S t3 = []) (ht4 : S t4 = []) :
    SExecLe f₁ T₁ f₂ T₂ (pEvalPolyUnary P x dst t1 t2 t3 t4) S
      (Function.update S dst (unary (P.eval m) ++ S dst))
      ((evalPolyBoundPoly P (P.natDegree + 1)).eval m) := by
  have h := pEvalPolyAux_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) P
    hxd hx1 hx2 hx3 hx4 hd1 hd2 hd3 hd4 h12 h13 h14 h23 h24 h34 (P.natDegree + 1) m S
    hx ht1 ht2 ht3 ht4
  rwa [← Polynomial.eval_eq_sum_range] at h

/-! ### 11. `pCmpLeUnary` and 12. `pSubUnary` -/

def pCmpLeUnary (a b flag tA tB : Fin N) : SProg N :=
  .seq (.push flag (some true))
    (.seq (.whileNE a
      (.branch b
        (.seq (.pop flag) (pMove1 a tA))
        (.seq (pMove1 a tA) (pMove1 b tB))
        (.seq (pMove1 a tA) (pMove1 b tB))
        (.seq (pMove1 a tA) (pMove1 b tB))))
      (.seq (pRevMove tA a) (pRevMove tB b)))

lemma pCmpLe_loop {a b flag tA tB : Fin N}
    (hab : a ≠ b) (haf : a ≠ flag) (haA : a ≠ tA) (haB : a ≠ tB)
    (hbf : b ≠ flag) (hbA : b ≠ tA) (hbB : b ≠ tB)
    (hfA : flag ≠ tA) (hfB : flag ≠ tB) (hAB : tA ≠ tB) :
    ∀ (xs ys : List (Option Bool)) (fl : Bool) (S : Fin N → List (Option Bool)),
      S a = xs → S b = ys → S flag = (if fl then [some true] else []) →
      SExecLe f₁ T₁ f₂ T₂
        (.whileNE a
          (.branch b
            (.seq (.pop flag) (pMove1 a tA))
            (.seq (pMove1 a tA) (pMove1 b tB))
            (.seq (pMove1 a tA) (pMove1 b tB))
            (.seq (pMove1 a tA) (pMove1 b tB))))
        S
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update S a [])
                b (ys.drop xs.length))
              tA (xs.reverse ++ S tA))
            tB ((ys.take xs.length).reverse ++ S tB))
          flag (if fl ∧ xs.length ≤ ys.length then [some true] else []))
        (8 * xs.length + 1)
  | [], ys, fl, S, ha, hb, hfl =>
      (SExecLe.while_nil ha).congr (by
        funext i
        by_cases hf : i = flag
        · subst hf; simp [Function.update, hfl]
        · by_cases hB : i = tB
          · subst hB; simp [Function.update, hf]
          · by_cases hA : i = tA
            · subst hA; simp [Function.update, hf, hB]
            · by_cases hb' : i = b
              · subst hb'; simp [Function.update, hf, hB, hA, hb]
              · by_cases ha' : i = a
                · subst ha'; simp [Function.update, hf, hB, hA, hb', ha]
                · simp [Function.update, hf, hB, hA, hb', ha'])
  | x :: xs, [], fl, S, ha, hb, hfl => by
      have hpop : SExecLe f₁ T₁ f₂ T₂ (.pop flag) S (Function.update S flag []) 1 := by
        have h := SExecLe.pop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) flag S
        cases fl <;> simpa [hfl] using h
      have hmv := pMove1_cons (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) haA
        (Function.update S flag []) (a := x) (xs := xs) (by simp [Function.update, haf, ha])
      have hstep :
          SExecLe f₁ T₁ f₂ T₂
            (.branch b
              (.seq (.pop flag) (pMove1 a tA))
              (.seq (pMove1 a tA) (pMove1 b tB))
              (.seq (pMove1 a tA) (pMove1 b tB))
              (.seq (pMove1 a tA) (pMove1 b tB)))
            S _ 5 := SExecLe.branch_nil hb (SExecLe.seq hpop hmv)
      have hrest := pCmpLe_loop hab haf haA haB hbf hbA hbB hfA hfB hAB xs [] false
        (Function.update (Function.update (Function.update S flag []) a xs) tA
          (x :: Function.update S flag [] tA))
        (by simp [Function.update, haA])
        (by simp [Function.update, hbA, hab.symm, hbf, hb])
        (by simp [Function.update, hfA, haf.symm])
      have hupd :
          Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update
                    (Function.update (Function.update (Function.update S flag []) a xs) tA
                      (x :: Function.update S flag [] tA))
                    a [])
                  b ([].drop xs.length))
                tA (xs.reverse ++ Function.update (Function.update (Function.update S flag []) a xs) tA
                  (x :: Function.update S flag [] tA) tA))
              tB (([].take xs.length).reverse ++
                Function.update (Function.update (Function.update S flag []) a xs) tA
                  (x :: Function.update S flag [] tA) tB))
            flag (if false ∧ xs.length ≤ ([] : List (Option Bool)).length then [some true] else []) =
          Function.update
            (Function.update
              (Function.update
                (Function.update (Function.update S a []) b ([].drop (x :: xs).length))
                tA ((x :: xs).reverse ++ S tA))
              tB (([].take (x :: xs).length).reverse ++ S tB))
            flag (if fl ∧ (x :: xs).length ≤ ([] : List (Option Bool)).length then [some true] else []) := by
        funext i
        by_cases hf : i = flag
        · subst hf; simp [Function.update]
        · by_cases hB : i = tB
          · subst hB; simp [Function.update, hf, hAB.symm, haB.symm]
          · by_cases hA : i = tA
            · subst hA; simp [Function.update, hf, hB]
            · by_cases hb' : i = b
              · subst hb'; simp [Function.update, hf, hB, hA]
              · by_cases ha' : i = a
                · subst ha'; simp [Function.update, hf, hB, hA, hb']
                · simp [Function.update, hf, hB, hA, hb', ha']
      exact ((SExecLe.while_cons ha hstep hrest).congr hupd).mono (by simp; omega)
  | x :: xs, y :: ys, fl, S, ha, hb, hfl => by
      have hm1 := pMove1_cons (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) haA S ha
      have hm2 := pMove1_cons (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) hbB
        (Function.update (Function.update S a xs) tA (x :: S tA)) (a := y) (xs := ys)
        (by simp [Function.update, hbA, hab.symm, hb])
      have hseq := SExecLe.seq hm1 hm2
      let S1 := Function.update (Function.update (Function.update (Function.update S a xs) tA (x :: S tA)) b ys)
        tB (y :: Function.update (Function.update S a xs) tA (x :: S tA) tB)
      have hstep :
          SExecLe f₁ T₁ f₂ T₂
            (.branch b
              (.seq (.pop flag) (pMove1 a tA))
              (.seq (pMove1 a tA) (pMove1 b tB))
              (.seq (pMove1 a tA) (pMove1 b tB))
              (.seq (pMove1 a tA) (pMove1 b tB)))
            S S1 7 := by
        cases y with
        | none => exact SExecLe.branch_none hb hseq
        | some bv =>
            cases bv with
            | false => exact SExecLe.branch_false hb hseq
            | true => exact SExecLe.branch_true hb hseq
      have hrest := pCmpLe_loop hab haf haA haB hbf hbA hbB hfA hfB hAB xs ys fl S1
        (by simp [S1, Function.update, haB, hab, haA])
        (by simp [S1, Function.update, hbB])
        (by simp [S1, Function.update, hfB, hbf.symm, hfA, haf.symm, hfl])
      have hupd :
          Function.update
            (Function.update
              (Function.update (Function.update (Function.update S1 a []) b (ys.drop xs.length))
                tA (xs.reverse ++ S1 tA))
              tB ((ys.take xs.length).reverse ++ S1 tB))
            flag (if fl ∧ xs.length ≤ ys.length then [some true] else []) =
          Function.update
            (Function.update
              (Function.update (Function.update (Function.update S a []) b ((y :: ys).drop (x :: xs).length))
                tA ((x :: xs).reverse ++ S tA))
              tB (((y :: ys).take (x :: xs).length).reverse ++ S tB))
            flag (if fl ∧ (x :: xs).length ≤ (y :: ys).length then [some true] else []) := by
        funext i
        by_cases hf : i = flag
        · subst hf; simp [Function.update]
        · by_cases hB : i = tB
          · subst hB; simp [S1, Function.update, hf, hAB.symm, haB.symm]
          · by_cases hA : i = tA
            · subst hA; simp [S1, Function.update, hf, hB, hbA.symm]
            · by_cases hb' : i = b
              · subst hb'; simp [Function.update, hf, hB, hA]
              · by_cases ha' : i = a
                · subst ha'; simp [Function.update, hf, hB, hA, hb']
                · simp [S1, Function.update, hf, hB, hA, hb', ha']
      exact ((SExecLe.while_cons ha hstep hrest).congr hupd).mono (by simp; omega)

lemma pCmpLeUnary_spec {a b flag tA tB : Fin N}
    (hab : a ≠ b) (haf : a ≠ flag) (haA : a ≠ tA) (haB : a ≠ tB)
    (hbf : b ≠ flag) (hbA : b ≠ tA) (hbB : b ≠ tB)
    (hfA : flag ≠ tA) (hfB : flag ≠ tB) (hAB : tA ≠ tB)
    (S : Fin N → List (Option Bool)) (hfl : S flag = []) (htA : S tA = []) (htB : S tB = []) :
    SExecLe f₁ T₁ f₂ T₂ (pCmpLeUnary a b flag tA tB) S
      (Function.update S flag (if (S a).length ≤ (S b).length then [some true] else []))
      (20 * ((S a).length + (S b).length) + 10) := by
  have h0 := SExecLe.push (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) flag (some true) S
  rw [hfl] at h0
  let S0 := Function.update S flag [some true]
  have h1 := pCmpLe_loop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂)
    hab haf haA haB hbf hbA hbB hfA hfB hAB (S a) (S b) true S0
    (by simp [S0, haf])
    (by simp [S0, hbf])
    (by simp [S0])
  let S1 := Function.update
    (Function.update
      (Function.update
        (Function.update (Function.update S0 a []) b ((S b).drop (S a).length))
        tA ((S a).reverse ++ S0 tA))
      tB (((S b).take (S a).length).reverse ++ S0 tB))
    flag (if true ∧ (S a).length ≤ (S b).length then [some true] else [])
  have hS0A : S0 tA = [] := by simp [S0, hfA.symm, htA]
  have hS0B : S0 tB = [] := by simp [S0, hfB.symm, htB]
  have h2 := pRevMove_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) haA.symm (S a).reverse S1
    (by simp [S1, Function.update, hfA.symm, hAB, hS0A])
  let S2 := Function.update (Function.update S1 tA []) a ((S a).reverse.reverse ++ S1 a)
  have h3 := pRevMove_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) hbB.symm
    ((S b).take (S a).length).reverse S2
    (by simp [S2, S1, Function.update, haB.symm, hAB.symm, hfB.symm, hS0B])
  have hupd :
      Function.update (Function.update S2 tB []) b
        (((S b).take (S a).length).reverse.reverse ++ S2 b) =
      Function.update S flag (if (S a).length ≤ (S b).length then [some true] else []) := by
    funext i
    by_cases hb' : i = b
    · subst hb'
      simp [S2, S1, S0, Function.update, hbf, hab.symm, hbA, hbB]
    · by_cases hB : i = tB
      · subst hB; simp [Function.update, hb', hfB.symm, htB]
      · by_cases ha' : i = a
        · subst ha'; simp [S2, S1, S0, Function.update, hb', hB, haf, haA]
        · by_cases hA : i = tA
          · subst hA; simp [S2, S1, S0, Function.update, hb', hB, ha', hfA.symm, htA]
          · by_cases hf : i = flag
            · subst hf; simp [S2, S1, S0, Function.update, hb', hB, ha', hA]
            · simp [S2, S1, S0, Function.update, hb', hB, ha', hA, hf]
  have htake_le : ((S b).take (S a).length).length ≤ (S a).length := by simp
  exact ((SExecLe.seq h0 (SExecLe.seq h1 (SExecLe.seq h2 h3))).congr hupd).mono (by
    simp only [List.length_reverse] at *; omega)

def pSubUnary (a b dst tA tB : Fin N) : SProg N :=
  .seq (.whileNE a
    (.branch b
      (.seq (pMove1 a tA) (.push dst (some true)))
      (.seq (pMove1 a tA) (pMove1 b tB))
      (.seq (pMove1 a tA) (pMove1 b tB))
      (.seq (pMove1 a tA) (pMove1 b tB))))
    (.seq (pRevMove tA a) (pRevMove tB b))

lemma pSubUnary_loop {a b dst tA tB : Fin N}
    (hab : a ≠ b) (had : a ≠ dst) (haA : a ≠ tA) (haB : a ≠ tB)
    (hbd : b ≠ dst) (hbA : b ≠ tA) (hbB : b ≠ tB)
    (hdA : dst ≠ tA) (hdB : dst ≠ tB) (hAB : tA ≠ tB) :
    ∀ (xs ys : List (Option Bool)) (S : Fin N → List (Option Bool)),
      S a = xs → S b = ys →
      SExecLe f₁ T₁ f₂ T₂
        (.whileNE a
          (.branch b
            (.seq (pMove1 a tA) (.push dst (some true)))
            (.seq (pMove1 a tA) (pMove1 b tB))
            (.seq (pMove1 a tA) (pMove1 b tB))
            (.seq (pMove1 a tA) (pMove1 b tB))))
        S
        (Function.update
          (Function.update
            (Function.update
              (Function.update (Function.update S a []) b (ys.drop xs.length))
              tA (xs.reverse ++ S tA))
            tB ((ys.take xs.length).reverse ++ S tB))
          dst (unary (xs.length - ys.length) ++ S dst))
        (8 * xs.length + 1)
  | [], ys, S, ha, hb =>
      (SExecLe.while_nil ha).congr (by
        funext i
        by_cases hd : i = dst
        · subst hd; simp [Function.update]
        · by_cases hB : i = tB
          · subst hB; simp [Function.update, hd]
          · by_cases hA : i = tA
            · subst hA; simp [Function.update, hd, hB]
            · by_cases hb' : i = b
              · subst hb'; simp [Function.update, hd, hB, hA, hb]
              · by_cases ha' : i = a
                · subst ha'; simp [Function.update, hd, hB, hA, hb', ha]
                · simp [Function.update, hd, hB, hA, hb', ha'])
  | x :: xs, [], S, ha, hb => by
      have hm1 := pMove1_cons (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) haA S ha
      have hpush : SExecLe f₁ T₁ f₂ T₂ (.push dst (some true))
          (Function.update (Function.update S a xs) tA (x :: S tA))
          (Function.update (Function.update (Function.update S a xs) tA (x :: S tA))
            dst (some true :: S dst)) 1 := by
        simpa [Function.update, had.symm, hdA] using
          SExecLe.push (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) dst (some true)
            (Function.update (Function.update S a xs) tA (x :: S tA))
      have hstep :
          SExecLe f₁ T₁ f₂ T₂
            (.branch b
              (.seq (pMove1 a tA) (.push dst (some true)))
              (.seq (pMove1 a tA) (pMove1 b tB))
              (.seq (pMove1 a tA) (pMove1 b tB))
              (.seq (pMove1 a tA) (pMove1 b tB)))
            S _ 5 := SExecLe.branch_nil hb (SExecLe.seq hm1 hpush)
      let S1 := Function.update (Function.update (Function.update S a xs) tA (x :: S tA))
        dst (some true :: S dst)
      have hrest := pSubUnary_loop hab had haA haB hbd hbA hbB hdA hdB hAB xs [] S1
        (by simp [S1, Function.update, had, haA])
        (by simp [S1, Function.update, hbd, hbA, hab.symm, hb])
      have hupd :
          Function.update
            (Function.update
              (Function.update (Function.update (Function.update S1 a []) b ([].drop xs.length))
                tA (xs.reverse ++ S1 tA))
              tB (([].take xs.length).reverse ++ S1 tB))
            dst (unary (xs.length - ([] : List (Option Bool)).length) ++ S1 dst) =
          Function.update
            (Function.update
              (Function.update (Function.update (Function.update S a []) b ([].drop (x :: xs).length))
                tA ((x :: xs).reverse ++ S tA))
              tB (([].take (x :: xs).length).reverse ++ S tB))
            dst (unary ((x :: xs).length - ([] : List (Option Bool)).length) ++ S dst) := by
        funext i
        by_cases hd : i = dst
        · have hun : unary xs.length ++ some true :: S dst = unary (xs.length + 1) ++ S dst := by
            rw [unary_add, List.append_assoc]; rfl
          subst hd; simp [S1, Function.update, hun]
        · by_cases hB : i = tB
          · subst hB; simp [S1, Function.update, hd, hAB.symm, haB.symm]
          · by_cases hA : i = tA
            · subst hA; simp [S1, Function.update, hd, hB]
            · by_cases hb' : i = b
              · subst hb'; simp [Function.update, hd, hB, hA]
              · by_cases ha' : i = a
                · subst ha'; simp [Function.update, hd, hB, hA, hb']
                · simp [S1, Function.update, hd, hB, hA, hb', ha']
      exact ((SExecLe.while_cons ha hstep hrest).congr hupd).mono (by simp; omega)
  | x :: xs, y :: ys, S, ha, hb => by
      have hm1 := pMove1_cons (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) haA S ha
      have hm2 := pMove1_cons (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) hbB
        (Function.update (Function.update S a xs) tA (x :: S tA)) (a := y) (xs := ys)
        (by simp [Function.update, hbA, hab.symm, hb])
      have hseq := SExecLe.seq hm1 hm2
      let S1 := Function.update (Function.update (Function.update (Function.update S a xs) tA (x :: S tA)) b ys)
        tB (y :: Function.update (Function.update S a xs) tA (x :: S tA) tB)
      have hstep :
          SExecLe f₁ T₁ f₂ T₂
            (.branch b
              (.seq (pMove1 a tA) (.push dst (some true)))
              (.seq (pMove1 a tA) (pMove1 b tB))
              (.seq (pMove1 a tA) (pMove1 b tB))
              (.seq (pMove1 a tA) (pMove1 b tB)))
            S S1 7 := by
        cases y with
        | none => exact SExecLe.branch_none hb hseq
        | some bv =>
            cases bv with
            | false => exact SExecLe.branch_false hb hseq
            | true => exact SExecLe.branch_true hb hseq
      have hrest := pSubUnary_loop hab had haA haB hbd hbA hbB hdA hdB hAB xs ys S1
        (by simp [S1, Function.update, haB, hab, haA])
        (by simp [S1, Function.update, hbB])
      have hupd :
          Function.update
            (Function.update
              (Function.update (Function.update (Function.update S1 a []) b (ys.drop xs.length))
                tA (xs.reverse ++ S1 tA))
              tB ((ys.take xs.length).reverse ++ S1 tB))
            dst (unary (xs.length - ys.length) ++ S1 dst) =
          Function.update
            (Function.update
              (Function.update (Function.update (Function.update S a []) b ((y :: ys).drop (x :: xs).length))
                tA ((x :: xs).reverse ++ S tA))
              tB (((y :: ys).take (x :: xs).length).reverse ++ S tB))
            dst (unary ((x :: xs).length - (y :: ys).length) ++ S dst) := by
        funext i
        by_cases hd : i = dst
        · subst hd; simp [S1, Function.update, hdB, hbd.symm, hdA, had.symm]
        · by_cases hB : i = tB
          · subst hB; simp [S1, Function.update, hd, hAB.symm, haB.symm]
          · by_cases hA : i = tA
            · subst hA; simp [S1, Function.update, hd, hB, hbA.symm]
            · by_cases hb' : i = b
              · subst hb'; simp [Function.update, hd, hB, hA]
              · by_cases ha' : i = a
                · subst ha'; simp [Function.update, hd, hB, hA, hb']
                · simp [S1, Function.update, hd, hB, hA, hb', ha']
      exact ((SExecLe.while_cons ha hstep hrest).congr hupd).mono (by simp; omega)

lemma pSubUnary_spec {a b dst tA tB : Fin N}
    (hab : a ≠ b) (had : a ≠ dst) (haA : a ≠ tA) (haB : a ≠ tB)
    (hbd : b ≠ dst) (hbA : b ≠ tA) (hbB : b ≠ tB)
    (hdA : dst ≠ tA) (hdB : dst ≠ tB) (hAB : tA ≠ tB)
    (S : Fin N → List (Option Bool)) (htA : S tA = []) (htB : S tB = []) :
    SExecLe f₁ T₁ f₂ T₂ (pSubUnary a b dst tA tB) S
      (Function.update S dst (unary ((S a).length - (S b).length) ++ S dst))
      (20 * ((S a).length + (S b).length) + 10) := by
  have h1 := pSubUnary_loop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂)
    hab had haA haB hbd hbA hbB hdA hdB hAB (S a) (S b) S rfl rfl
  let S1 := Function.update
    (Function.update
      (Function.update (Function.update (Function.update S a []) b ((S b).drop (S a).length))
        tA ((S a).reverse ++ S tA))
      tB (((S b).take (S a).length).reverse ++ S tB))
    dst (unary ((S a).length - (S b).length) ++ S dst)
  have h2 := pRevMove_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) haA.symm (S a).reverse S1
    (by simp [S1, Function.update, hdA.symm, hAB, htA])
  let S2 := Function.update (Function.update S1 tA []) a ((S a).reverse.reverse ++ S1 a)
  have h3 := pRevMove_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) hbB.symm
    ((S b).take (S a).length).reverse S2
    (by simp [S2, S1, Function.update, haB.symm, hAB.symm, hdB.symm, htB])
  have hupd :
      Function.update (Function.update S2 tB []) b
        (((S b).take (S a).length).reverse.reverse ++ S2 b) =
      Function.update S dst (unary ((S a).length - (S b).length) ++ S dst) := by
    funext i
    by_cases hb' : i = b
    · subst hb'; simp [S2, S1, Function.update, hbd, hab.symm, hbA, hbB]
    · by_cases hB : i = tB
      · subst hB; simp [Function.update, hb', hdB.symm, htB]
      · by_cases ha' : i = a
        · subst ha'; simp [S2, S1, Function.update, hb', hB, had, haA]
        · by_cases hA : i = tA
          · subst hA; simp [S2, S1, Function.update, hb', hB, ha', hdA.symm, htA]
          · by_cases hd : i = dst
            · subst hd; simp [S2, S1, Function.update, hb', hB, ha', hA]
            · simp [S2, S1, Function.update, hb', hB, ha', hA, hd]
  have htake_le : ((S b).take (S a).length).length ≤ (S a).length := by simp
  exact ((SExecLe.seq h1 (SExecLe.seq h2 h3)).congr hupd).mono (by
    simp only [List.length_reverse] at *; omega)

/-! ### 13. `pTakeRevMove`, 14. `pTakeMove`, and 15. `pDrop` -/

def pTakeRevMove (cnt src acc tC : Fin N) : SProg N :=
  .seq (.whileNE cnt (.seq (pMove1 cnt tC) (pMove1 src acc))) (pRevMove tC cnt)

lemma pTakeRevMove_loop {cnt src acc tC : Fin N}
    (hcs : cnt ≠ src) (hca : cnt ≠ acc) (hcC : cnt ≠ tC)
    (hsa : src ≠ acc) (hsC : src ≠ tC) (haC : acc ≠ tC) :
    ∀ (cs xs : List (Option Bool)) (S : Fin N → List (Option Bool)),
      S cnt = cs → S src = xs →
      SExecLe f₁ T₁ f₂ T₂ (.whileNE cnt (.seq (pMove1 cnt tC) (pMove1 src acc))) S
        (Function.update
          (Function.update
            (Function.update (Function.update S cnt []) tC (cs.reverse ++ S tC))
            src (xs.drop cs.length))
          acc ((xs.take cs.length).reverse ++ S acc))
        (7 * cs.length + 1)
  | [], xs, S, hc, hs =>
      (SExecLe.while_nil hc).congr (by
        funext i
        by_cases ha : i = acc
        · subst ha; simp [Function.update]
        · by_cases hs' : i = src
          · subst hs'; simp [Function.update, ha, hs]
          · by_cases hC : i = tC
            · subst hC; simp [Function.update, ha, hs']
            · by_cases hc' : i = cnt
              · subst hc'; simp [Function.update, ha, hs', hC, hc]
              · simp [Function.update, ha, hs', hC, hc'])
  | c :: cs, [], S, hc, hs => by
      have h1 := pMove1_cons (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) hcC S hc
      have h2 := pMove1_nil (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) (src := src) (dst := acc)
        (Function.update (Function.update S cnt cs) tC (c :: S tC))
        (by simp [Function.update, hsC, hcs.symm, hs])
      let S1 := Function.update (Function.update S cnt cs) tC (c :: S tC)
      have hrest := pTakeRevMove_loop hcs hca hcC hsa hsC haC cs [] S1
        (by simp [S1, Function.update, hcC])
        (by simp [S1, Function.update, hsC, hcs.symm, hs])
      have hupd :
          Function.update
            (Function.update
              (Function.update (Function.update S1 cnt []) tC (cs.reverse ++ S1 tC))
              src ([].drop cs.length))
            acc (([].take cs.length).reverse ++ S1 acc) =
          Function.update
            (Function.update
              (Function.update (Function.update S cnt []) tC ((c :: cs).reverse ++ S tC))
              src ([].drop (c :: cs).length))
            acc (([].take (c :: cs).length).reverse ++ S acc) := by
        funext i
        by_cases ha : i = acc
        · subst ha; simp [S1, Function.update, haC, hca.symm]
        · by_cases hs' : i = src
          · subst hs'; simp [Function.update, ha]
          · by_cases hC : i = tC
            · subst hC; simp [S1, Function.update, ha, hs']
            · by_cases hc' : i = cnt
              · subst hc'; simp [Function.update, ha, hs', hC]
              · simp [S1, Function.update, ha, hs', hC, hc']
      exact ((SExecLe.while_cons hc (SExecLe.seq h1 h2) hrest).congr hupd).mono (by simp; omega)
  | c :: cs, x :: xs, S, hc, hs => by
      have h1 := pMove1_cons (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) hcC S hc
      have h2 := pMove1_cons (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) hsa
        (Function.update (Function.update S cnt cs) tC (c :: S tC)) (a := x) (xs := xs)
        (by simp [Function.update, hsC, hcs.symm, hs])
      let S1 := Function.update
        (Function.update (Function.update (Function.update S cnt cs) tC (c :: S tC)) src xs)
        acc (x :: Function.update (Function.update S cnt cs) tC (c :: S tC) acc)
      have hrest := pTakeRevMove_loop hcs hca hcC hsa hsC haC cs xs S1
        (by simp [S1, Function.update, hca, hcs, hcC])
        (by simp [S1, Function.update, hsa])
      have hupd :
          Function.update
            (Function.update
              (Function.update (Function.update S1 cnt []) tC (cs.reverse ++ S1 tC))
              src (xs.drop cs.length))
            acc ((xs.take cs.length).reverse ++ S1 acc) =
          Function.update
            (Function.update
              (Function.update (Function.update S cnt []) tC ((c :: cs).reverse ++ S tC))
              src ((x :: xs).drop (c :: cs).length))
            acc (((x :: xs).take (c :: cs).length).reverse ++ S acc) := by
        funext i
        by_cases ha : i = acc
        · subst ha; simp [S1, Function.update, haC, hca.symm]
        · by_cases hs' : i = src
          · subst hs'; simp [Function.update, ha]
          · by_cases hC : i = tC
            · subst hC; simp [S1, Function.update, ha, hs']
            · by_cases hc' : i = cnt
              · subst hc'; simp [Function.update, ha, hs', hC]
              · simp [S1, Function.update, ha, hs', hC, hc']
      exact ((SExecLe.while_cons hc (SExecLe.seq h1 h2) hrest).congr hupd).mono (by simp; omega)

lemma pTakeRevMove_spec {cnt src acc tC : Fin N}
    (hcs : cnt ≠ src) (hca : cnt ≠ acc) (hcC : cnt ≠ tC)
    (hsa : src ≠ acc) (hsC : src ≠ tC) (haC : acc ≠ tC)
    (S : Fin N → List (Option Bool)) (htC : S tC = []) :
    SExecLe f₁ T₁ f₂ T₂ (pTakeRevMove cnt src acc tC) S
      (Function.update (Function.update S src ((S src).drop (S cnt).length))
        acc (((S src).take (S cnt).length).reverse ++ S acc))
      (12 * (S cnt).length + 2) := by
  have h1 := pTakeRevMove_loop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂)
    hcs hca hcC hsa hsC haC (S cnt) (S src) S rfl rfl
  let S1 := Function.update
    (Function.update
      (Function.update (Function.update S cnt []) tC ((S cnt).reverse ++ S tC))
      src ((S src).drop (S cnt).length))
    acc (((S src).take (S cnt).length).reverse ++ S acc)
  have h2 := pRevMove_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) hcC.symm (S cnt).reverse S1
    (by simp [S1, Function.update, haC.symm, hsC.symm, htC])
  have hupd :
      Function.update (Function.update S1 tC []) cnt ((S cnt).reverse.reverse ++ S1 cnt) =
      Function.update (Function.update S src ((S src).drop (S cnt).length))
        acc (((S src).take (S cnt).length).reverse ++ S acc) := by
    funext i
    by_cases hc' : i = cnt
    · subst hc'; simp [S1, Function.update, hca, hcs, hcC]
    · by_cases hC : i = tC
      · subst hC; simp [Function.update, hc', haC.symm, hsC.symm, htC]
      · by_cases ha : i = acc
        · subst ha; simp [S1, Function.update, hc', hC]
        · by_cases hs' : i = src
          · subst hs'; simp [S1, Function.update, hc', hC, ha]
          · simp [S1, Function.update, hc', hC, ha, hs']
  exact ((SExecLe.seq h1 h2).congr hupd).mono (by simp; omega)

def pTakeMove (cnt src dst tC tS : Fin N) : SProg N :=
  .seq (pTakeRevMove cnt src tS tC) (pRevMove tS dst)

lemma pTakeMove_spec {cnt src dst tC tS : Fin N}
    (hcs : cnt ≠ src) (hcd : cnt ≠ dst) (hcC : cnt ≠ tC) (hcS : cnt ≠ tS)
    (hsd : src ≠ dst) (hsC : src ≠ tC) (hsS : src ≠ tS)
    (hdC : dst ≠ tC) (hdS : dst ≠ tS) (hCS : tC ≠ tS)
    (S : Fin N → List (Option Bool)) (htC : S tC = []) (htS : S tS = []) :
    SExecLe f₁ T₁ f₂ T₂ (pTakeMove cnt src dst tC tS) S
      (Function.update (Function.update S src ((S src).drop (S cnt).length))
        dst ((S src).take (S cnt).length ++ S dst))
      (16 * (S cnt).length + 3) := by
  have h1 := pTakeRevMove_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂)
    hcs hcS hcC hsS hsC hCS.symm S htC
  simp only [htS, List.append_nil] at h1
  let S1 := Function.update (Function.update S src ((S src).drop (S cnt).length))
    tS ((S src).take (S cnt).length).reverse
  have h2 := pRevMove_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) hdS.symm
    ((S src).take (S cnt).length).reverse S1 (by simp [S1])
  have hupd :
      Function.update (Function.update S1 tS []) dst
        (((S src).take (S cnt).length).reverse.reverse ++ S1 dst) =
      Function.update (Function.update S src ((S src).drop (S cnt).length))
        dst ((S src).take (S cnt).length ++ S dst) := by
    funext i
    by_cases hd : i = dst
    · subst hd; simp [S1, Function.update, hdS, hsd.symm]
    · by_cases hS : i = tS
      · subst hS; simp [Function.update, hd, hsS.symm, htS]
      · by_cases hs' : i = src
        · subst hs'; simp [S1, Function.update, hd, hS]
        · simp [S1, Function.update, hd, hS, hs']
  have htake : ((S src).take (S cnt).length).length ≤ (S cnt).length := by simp
  exact ((SExecLe.seq h1 h2).congr hupd).mono (by simp only [List.length_reverse] at *; omega)

def pDrop (cnt src tC : Fin N) : SProg N :=
  .seq (.whileNE cnt (.seq (pMove1 cnt tC) (.pop src))) (pRevMove tC cnt)

lemma pDrop_loop {cnt src tC : Fin N} (hcs : cnt ≠ src) (hcC : cnt ≠ tC) (hsC : src ≠ tC) :
    ∀ (cs xs : List (Option Bool)) (S : Fin N → List (Option Bool)),
      S cnt = cs → S src = xs →
      SExecLe f₁ T₁ f₂ T₂ (.whileNE cnt (.seq (pMove1 cnt tC) (.pop src))) S
        (Function.update
          (Function.update (Function.update S cnt []) tC (cs.reverse ++ S tC))
          src (xs.drop cs.length))
        (5 * cs.length + 1)
  | [], xs, S, hc, hs =>
      (SExecLe.while_nil hc).congr (by
        funext i
        by_cases hs' : i = src
        · subst hs'; simp [Function.update, hs]
        · by_cases hC : i = tC
          · subst hC; simp [Function.update, hs']
          · by_cases hc' : i = cnt
            · subst hc'; simp [Function.update, hs', hC, hc]
            · simp [Function.update, hs', hC, hc'])
  | c :: cs, xs, S, hc, hs => by
      have h1 := pMove1_cons (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) hcC S hc
      have h2 := SExecLe.pop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) src
        (Function.update (Function.update S cnt cs) tC (c :: S tC))
      let S1 := Function.update (Function.update (Function.update S cnt cs) tC (c :: S tC))
        src xs.tail
      have h2' : SExecLe f₁ T₁ f₂ T₂ (.pop src)
          (Function.update (Function.update S cnt cs) tC (c :: S tC)) S1 1 := by
        simpa [S1, Function.update, hsC, hcs.symm, hs] using h2
      have hrest := pDrop_loop hcs hcC hsC cs xs.tail S1
        (by simp [S1, Function.update, hcs, hcC]) (by simp [S1])
      have hdrop : xs.tail.drop cs.length = xs.drop (cs.length + 1) := by
        cases xs <;> simp
      have hupd :
          Function.update
            (Function.update (Function.update S1 cnt []) tC (cs.reverse ++ S1 tC))
            src (xs.tail.drop cs.length) =
          Function.update
            (Function.update (Function.update S cnt []) tC ((c :: cs).reverse ++ S tC))
            src (xs.drop (c :: cs).length) := by
        funext i
        by_cases hs' : i = src
        · subst hs'; simp [Function.update, hdrop]
        · by_cases hC : i = tC
          · subst hC; simp [S1, Function.update, hs']
          · by_cases hc' : i = cnt
            · subst hc'; simp [Function.update, hs', hC]
            · simp [S1, Function.update, hs', hC, hc']
      exact ((SExecLe.while_cons hc (SExecLe.seq h1 h2') hrest).congr hupd).mono (by simp; omega)

lemma pDrop_spec {cnt src tC : Fin N} (hcs : cnt ≠ src) (hcC : cnt ≠ tC) (hsC : src ≠ tC)
    (S : Fin N → List (Option Bool)) (htC : S tC = []) :
    SExecLe f₁ T₁ f₂ T₂ (pDrop cnt src tC) S
      (Function.update S src ((S src).drop (S cnt).length))
      (10 * (S cnt).length + 2) := by
  have h1 := pDrop_loop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) hcs hcC hsC (S cnt) (S src) S rfl rfl
  let S1 := Function.update
    (Function.update (Function.update S cnt []) tC ((S cnt).reverse ++ S tC))
    src ((S src).drop (S cnt).length)
  have h2 := pRevMove_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) hcC.symm (S cnt).reverse S1
    (by simp [S1, Function.update, hsC.symm, htC])
  have hupd :
      Function.update (Function.update S1 tC []) cnt ((S cnt).reverse.reverse ++ S1 cnt) =
      Function.update S src ((S src).drop (S cnt).length) := by
    funext i
    by_cases hc' : i = cnt
    · subst hc'; simp [S1, Function.update, hcs, hcC]
    · by_cases hC : i = tC
      · subst hC; simp [Function.update, hc', hsC.symm, htC]
      · by_cases hs' : i = src
        · subst hs'; simp [S1, Function.update, hc', hC]
        · simp [S1, Function.update, hc', hC, hs']
  exact ((SExecLe.seq h1 h2).congr hupd).mono (by simp; omega)

/-! ### 16. `pStreamEncBits` -/

def pStreamEncBits (src acc : Fin N) : SProg N :=
  .seq (.whileNE src
    (.branch src .nop (.pop src)
      (.seq (.pop src) (.seq (.push acc (some true)) (.push acc (some false))))
      (.seq (.pop src) (.seq (.push acc (some true)) (.push acc (some true))))))
    (.seq (.push acc (some false)) (.push acc (some false)))

lemma pStreamEncBits_loop {src acc : Fin N} (hne : src ≠ acc) :
    ∀ (s : List Bool) (S : Fin N → List (Option Bool)),
      S src = s.map some →
      SExecLe f₁ T₁ f₂ T₂
        (.whileNE src
          (.branch src .nop (.pop src)
            (.seq (.pop src) (.seq (.push acc (some true)) (.push acc (some false))))
            (.seq (.pop src) (.seq (.push acc (some true)) (.push acc (some true))))))
        S
        (Function.update (Function.update S src []) acc
          ((s.flatMap (fun b => [true, b]) |>.map some).reverse ++ S acc))
        (5 * s.length + 1)
  | [], S, hs =>
      (SExecLe.while_nil hs).congr (by
        funext i
        by_cases ha : i = acc
        · subst ha; simp [Function.update]
        · by_cases hs' : i = src
          · subst hs'; simp [Function.update, ha, hs]
          · simp [Function.update, ha, hs'])
  | b :: s, S, hs => by
      have hp : SExecLe f₁ T₁ f₂ T₂ (.pop src) S (Function.update S src (s.map some)) 1 := by
        simpa [hs] using SExecLe.pop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) src S
      have hq1 : SExecLe f₁ T₁ f₂ T₂ (.push acc (some true)) (Function.update S src (s.map some))
          (Function.update (Function.update S src (s.map some)) acc (some true :: S acc)) 1 := by
        simpa [Function.update, hne.symm] using
          SExecLe.push (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) acc (some true)
            (Function.update S src (s.map some))
      have hq2 : SExecLe f₁ T₁ f₂ T₂ (.push acc (some b))
          (Function.update (Function.update S src (s.map some)) acc (some true :: S acc))
          (Function.update (Function.update S src (s.map some)) acc (some b :: some true :: S acc)) 1 := by
        simpa [Function.update] using
          SExecLe.push (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) acc (some b)
            (Function.update (Function.update S src (s.map some)) acc (some true :: S acc))
      have hstep :
          SExecLe f₁ T₁ f₂ T₂
            (.branch src .nop (.pop src)
              (.seq (.pop src) (.seq (.push acc (some true)) (.push acc (some false))))
              (.seq (.pop src) (.seq (.push acc (some true)) (.push acc (some true)))))
            S (Function.update (Function.update S src (s.map some)) acc (some b :: some true :: S acc)) 4 := by
        cases b with
        | false => exact SExecLe.branch_false hs (SExecLe.seq hp (SExecLe.seq hq1 hq2))
        | true => exact SExecLe.branch_true hs (SExecLe.seq hp (SExecLe.seq hq1 hq2))
      let S1 := Function.update (Function.update S src (s.map some)) acc (some b :: some true :: S acc)
      have hrest := pStreamEncBits_loop hne s S1 (by simp [S1, Function.update, hne])
      have hupd :
          Function.update (Function.update S1 src []) acc
            ((s.flatMap (fun b => [true, b]) |>.map some).reverse ++ S1 acc) =
          Function.update (Function.update S src []) acc
            (((b :: s).flatMap (fun b => [true, b]) |>.map some).reverse ++ S acc) := by
        funext i
        by_cases ha : i = acc
        · subst ha
          simp [S1, Function.update, List.flatMap_cons, 
            List.append_assoc]
        · by_cases hs' : i = src
          · subst hs'; simp [Function.update, ha]
          · simp [S1, Function.update, ha, hs']
      exact ((SExecLe.while_cons hs hstep hrest).congr hupd).mono (by simp; omega)

lemma pStreamEncBits_spec {src acc : Fin N} (hne : src ≠ acc)
    (s : List Bool) (S : Fin N → List (Option Bool)) (hs : S src = s.map some) :
    SExecLe f₁ T₁ f₂ T₂ (pStreamEncBits src acc) S
      (Function.update (Function.update S src []) acc
        (((s.flatMap (fun b => [true, b]) ++ [false, false]).map some).reverse ++ S acc))
      (5 * s.length + 3) := by
  have h1 := pStreamEncBits_loop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) hne s S hs
  let S1 := Function.update (Function.update S src []) acc
    ((s.flatMap (fun b => [true, b]) |>.map some).reverse ++ S acc)
  have h2 := SExecLe.push (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) acc (some false) S1
  have h3 := SExecLe.push (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) acc (some false)
    (Function.update S1 acc (some false :: S1 acc))
  have hupd :
      Function.update (Function.update S1 acc (some false :: S1 acc)) acc
        (some false :: Function.update S1 acc (some false :: S1 acc) acc) =
      Function.update (Function.update S src []) acc
        (((s.flatMap (fun b => [true, b]) ++ [false, false]).map some).reverse ++ S acc) := by
    funext i
    by_cases ha : i = acc
    · subst ha
      simp [S1, Function.update, List.map_append, List.reverse_append]
    · by_cases hs' : i = src
      · subst hs'; simp [S1, Function.update, ha]
      · simp [S1, Function.update, ha, hs']
  exact ((SExecLe.seq h1 (SExecLe.seq h2 h3)).congr hupd).mono (by omega)

/-! ### 17. `pEqList` -/

def pEqStep (a b flag tA tB : Fin N) : SProg N :=
  let ok := SProg.seq (pMove1 a tA) (pMove1 b tB)
  let bad := SProg.seq (.pop flag) (pMove1 a tA)
  .branch a .nop
    (.branch b bad ok bad bad)
    (.branch b bad bad ok bad)
    (.branch b bad bad bad ok)

def pEqList (a b flag tA tB : Fin N) : SProg N :=
  .seq (.push flag (some true))
    (.seq (.whileNE a (pEqStep a b flag tA tB))
      (.seq (.branch b .nop (.pop flag) (.pop flag) (.pop flag))
        (.seq (pRevMove tA a) (pRevMove tB b))))

lemma pEqList_loop {a b flag tA tB : Fin N}
    (hab : a ≠ b) (haf : a ≠ flag) (haA : a ≠ tA) (haB : a ≠ tB)
    (hbf : b ≠ flag) (hbA : b ≠ tA) (hbB : b ≠ tB)
    (hfA : flag ≠ tA) (hfB : flag ≠ tB) (hAB : tA ≠ tB) :
    ∀ (xs ys : List (Option Bool)) (fl : Bool) (S : Fin N → List (Option Bool)),
      S a = xs → S b = ys → S flag = (if fl then [some true] else []) →
      ∃ ys1 ys2,
        ys1 ++ ys2 = ys ∧
        (fl ∧ xs = ys ↔ fl ∧ xs = ys1 ∧ ys2 = []) ∧
        SExecLe f₁ T₁ f₂ T₂ (.whileNE a (pEqStep a b flag tA tB)) S
          (Function.update
            (Function.update
              (Function.update
                (Function.update (Function.update S a []) b ys2)
                tA (xs.reverse ++ S tA))
              tB (ys1.reverse ++ S tB))
            flag (if fl ∧ xs = ys1 then [some true] else []))
          (9 * xs.length + 1)
  | [], ys, fl, S, ha, hb, hfl =>
      ⟨[], ys, rfl, by simp,
        (SExecLe.while_nil ha).congr (by
          funext i
          by_cases hf : i = flag
          · subst hf; simp [Function.update, hfl]
          · by_cases hB : i = tB
            · subst hB; simp [Function.update, hf]
            · by_cases hA : i = tA
              · subst hA; simp [Function.update, hf, hB]
              · by_cases hb' : i = b
                · subst hb'; simp [Function.update, hf, hB, hA, hb]
                · by_cases ha' : i = a
                  · subst ha'; simp [Function.update, hf, hB, hA, hb', ha]
                  · simp [Function.update, hf, hB, hA, hb', ha'])⟩
  | x :: xs, ys, fl, S, ha, hb, hfl => by
      have hbadStep : ∀ (p : SProg N),
          p = .seq (.pop flag) (pMove1 a tA) →
          SExecLe f₁ T₁ f₂ T₂ p S
            (Function.update (Function.update (Function.update S flag []) a xs) tA
              (x :: Function.update S flag [] tA)) 4 := by
        intro p hp; subst hp
        have hpop : SExecLe f₁ T₁ f₂ T₂ (.pop flag) S (Function.update S flag []) 1 := by
          have h := SExecLe.pop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) flag S
          cases fl <;> simpa [hfl] using h
        have hmv := pMove1_cons (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) haA
          (Function.update S flag []) (a := x) (xs := xs) (by simp [Function.update, haf, ha])
        exact SExecLe.seq hpop hmv
      cases ys with
      | nil =>
          have hstep : SExecLe f₁ T₁ f₂ T₂ (pEqStep a b flag tA tB) S
              (Function.update (Function.update (Function.update S flag []) a xs) tA
                (x :: Function.update S flag [] tA)) 6 := by
            cases x with
            | none => exact SExecLe.branch_none ha (SExecLe.branch_nil hb (hbadStep _ rfl))
            | some bv => cases bv with
              | false => exact SExecLe.branch_false ha (SExecLe.branch_nil hb (hbadStep _ rfl))
              | true => exact SExecLe.branch_true ha (SExecLe.branch_nil hb (hbadStep _ rfl))
          let S1 := Function.update (Function.update (Function.update S flag []) a xs) tA
            (x :: Function.update S flag [] tA)
          obtain ⟨ys1, ys2, hys, hiff, hrest⟩ :=
            pEqList_loop hab haf haA haB hbf hbA hbB hfA hfB hAB xs [] false S1
              (by simp [S1, Function.update, haA])
              (by simp [S1, Function.update, hbA, hab.symm, hbf, hb])
              (by simp [S1, Function.update, hfA, haf.symm])
          have hys1 : ys1 = [] := by cases ys1 <;> simp at hys; rfl
          have hys2 : ys2 = [] := by subst hys1; simpa using hys
          subst hys1 hys2
          refine ⟨[], [], rfl, by simp, ((SExecLe.while_cons ha hstep hrest).congr ?_).mono (by simp; omega)⟩
          funext i
          by_cases hf : i = flag
          · subst hf; simp [Function.update]
          · by_cases hB : i = tB
            · subst hB; simp [S1, Function.update, hf, hAB.symm, haB.symm]
            · by_cases hA : i = tA
              · subst hA; simp [S1, Function.update, hf, hB]
              · by_cases hb' : i = b
                · subst hb'; simp [Function.update, hf, hB, hA]
                · by_cases ha' : i = a
                  · subst ha'; simp [Function.update, hf, hB, hA, hb']
                  · simp [S1, Function.update, hf, hB, hA, hb', ha']
      | cons y ys =>
          by_cases hxy : x = y
          · subst hxy
            have hm1 := pMove1_cons (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) haA S ha
            have hm2 := pMove1_cons (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) hbB
              (Function.update (Function.update S a xs) tA (x :: S tA)) (a := x) (xs := ys)
              (by simp [Function.update, hbA, hab.symm, hb])
            have hok := SExecLe.seq hm1 hm2
            let S1 := Function.update
              (Function.update (Function.update (Function.update S a xs) tA (x :: S tA)) b ys)
              tB (x :: Function.update (Function.update S a xs) tA (x :: S tA) tB)
            have hstep : SExecLe f₁ T₁ f₂ T₂ (pEqStep a b flag tA tB) S S1 8 := by
              cases x with
              | none => exact SExecLe.branch_none ha (SExecLe.branch_none hb hok)
              | some bv => cases bv with
                | false => exact SExecLe.branch_false ha (SExecLe.branch_false hb hok)
                | true => exact SExecLe.branch_true ha (SExecLe.branch_true hb hok)
            obtain ⟨ys1, ys2, hys, hiff, hrest⟩ :=
              pEqList_loop hab haf haA haB hbf hbA hbB hfA hfB hAB xs ys fl S1
                (by simp [S1, Function.update, haB, hab, haA])
                (by simp [S1, Function.update, hbB])
                (by simp [S1, Function.update, hfB, hbf.symm, hfA, haf.symm, hfl])
            refine ⟨x :: ys1, ys2, by simp [hys], ?_,
              ((SExecLe.while_cons ha hstep hrest).congr ?_).mono (by simp; omega)⟩
            · simp only [List.cons.injEq, true_and]; exact hiff
            · funext i
              by_cases hf : i = flag
              · subst hf; simp [Function.update]
              · by_cases hB : i = tB
                · subst hB; simp [S1, Function.update, hf, hAB.symm, haB.symm]
                · by_cases hA : i = tA
                  · subst hA; simp [S1, Function.update, hf, hB, hbA.symm]
                  · by_cases hb' : i = b
                    · subst hb'; simp [Function.update, hf, hB, hA]
                    · by_cases ha' : i = a
                      · subst ha'; simp [Function.update, hf, hB, hA, hb']
                      · simp [S1, Function.update, hf, hB, hA, hb', ha']
          · have hstep : SExecLe f₁ T₁ f₂ T₂ (pEqStep a b flag tA tB) S
                (Function.update (Function.update (Function.update S flag []) a xs) tA
                  (x :: Function.update S flag [] tA)) 6 := by
              have hbad := hbadStep _ rfl
              cases x with
              | none =>
                  cases y with
                  | none => exact absurd rfl hxy
                  | some bv => cases bv with
                    | false => exact SExecLe.branch_none ha (SExecLe.branch_false hb hbad)
                    | true => exact SExecLe.branch_none ha (SExecLe.branch_true hb hbad)
              | some bx =>
                  cases bx with
                  | false =>
                      cases y with
                      | none => exact SExecLe.branch_false ha (SExecLe.branch_none hb hbad)
                      | some bv => cases bv with
                        | false => exact absurd rfl hxy
                        | true => exact SExecLe.branch_false ha (SExecLe.branch_true hb hbad)
                  | true =>
                      cases y with
                      | none => exact SExecLe.branch_true ha (SExecLe.branch_none hb hbad)
                      | some bv => cases bv with
                        | false => exact SExecLe.branch_true ha (SExecLe.branch_false hb hbad)
                        | true => exact absurd rfl hxy
            let S1 := Function.update (Function.update (Function.update S flag []) a xs) tA
              (x :: Function.update S flag [] tA)
            obtain ⟨ys1, ys2, hys, hiff, hrest⟩ :=
              pEqList_loop hab haf haA haB hbf hbA hbB hfA hfB hAB xs (y :: ys) false S1
                (by simp [S1, Function.update, haA])
                (by simp [S1, Function.update, hbA, hab.symm, hbf, hb])
                (by simp [S1, Function.update, hfA, haf.symm])
            have hne_cons : x :: xs ≠ ys1 := by
              intro heq
              cases ys1 with
              | nil => cases heq
              | cons z zs =>
                  simp only [List.cons.injEq] at heq
                  have hzy : z = y := by simpa using congrArg List.head? hys
                  exact hxy (heq.1.trans hzy)
            refine ⟨ys1, ys2, hys, by simp [hxy, hne_cons],
              ((SExecLe.while_cons ha hstep hrest).congr ?_).mono (by simp; omega)⟩
            funext i
            by_cases hf : i = flag
            · subst hf; simp [Function.update, hne_cons]
            · by_cases hB : i = tB
              · subst hB; simp [S1, Function.update, hf, hAB.symm, haB.symm]
              · by_cases hA : i = tA
                · subst hA; simp [S1, Function.update, hf, hB]
                · by_cases hb' : i = b
                  · subst hb'; simp [Function.update, hf, hB, hA]
                  · by_cases ha' : i = a
                    · subst ha'; simp [Function.update, hf, hB, hA, hb']
                    · simp [S1, Function.update, hf, hB, hA, hb', ha']

lemma pEqList_spec {a b flag tA tB : Fin N}
    (hab : a ≠ b) (haf : a ≠ flag) (haA : a ≠ tA) (haB : a ≠ tB)
    (hbf : b ≠ flag) (hbA : b ≠ tA) (hbB : b ≠ tB)
    (hfA : flag ≠ tA) (hfB : flag ≠ tB) (hAB : tA ≠ tB)
    (S : Fin N → List (Option Bool)) (hfl : S flag = []) (htA : S tA = []) (htB : S tB = []) :
    SExecLe f₁ T₁ f₂ T₂ (pEqList a b flag tA tB) S
      (Function.update S flag (if S a = S b then [some true] else []))
      (20 * ((S a).length + (S b).length) + 10) := by
  have h0 := SExecLe.push (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) flag (some true) S
  rw [hfl] at h0
  let S0 := Function.update S flag [some true]
  obtain ⟨ys1, ys2, hys, hiff, h1⟩ :=
    pEqList_loop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂)
      hab haf haA haB hbf hbA hbB hfA hfB hAB (S a) (S b) true S0
      (by simp [S0, haf])
      (by simp [S0, hbf])
      (by simp [S0])
  let S1 := Function.update
    (Function.update
      (Function.update (Function.update (Function.update S0 a []) b ys2)
        tA ((S a).reverse ++ S0 tA))
      tB (ys1.reverse ++ S0 tB))
    flag (if true ∧ S a = ys1 then [some true] else [])
  have hS1b : S1 b = ys2 := by simp [S1, Function.update, hbf, hbB, hbA]
  have h2 :
      SExecLe f₁ T₁ f₂ T₂ (.branch b .nop (.pop flag) (.pop flag) (.pop flag)) S1
        (Function.update S1 flag (if S a = S b then [some true] else [])) 2 := by
    cases ys2 with
    | nil =>
        have heq : S a = S b ↔ S a = ys1 := by simpa using hiff
        refine (SExecLe.branch_nil hS1b (SExecLe.nop S1)).congr ?_
        funext i; by_cases hf : i = flag
        · subst hf; simp [S1, Function.update, heq]
        · simp [Function.update, hf]
    | cons z zs =>
        have hne : S a ≠ S b := by intro h; have := hiff.mp ⟨rfl, h⟩; cases this.2.2
        have hpop : SExecLe f₁ T₁ f₂ T₂ (.pop flag) S1 (Function.update S1 flag []) 1 := by
          have h := SExecLe.pop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) flag S1
          by_cases h' : S a = ys1 <;> simpa [S1, Function.update, h'] using h
        have hpop' : SExecLe f₁ T₁ f₂ T₂ (.pop flag) S1
            (Function.update S1 flag (if S a = S b then [some true] else [])) 1 := by
          simpa [hne] using hpop
        cases z with
        | none => exact SExecLe.branch_none hS1b hpop'
        | some bv => cases bv with
          | false => exact SExecLe.branch_false hS1b hpop'
          | true => exact SExecLe.branch_true hS1b hpop'
  let S2 := Function.update S1 flag (if S a = S b then [some true] else [])
  have hS0A : S0 tA = [] := by simp [S0, hfA.symm, htA]
  have hS0B : S0 tB = [] := by simp [S0, hfB.symm, htB]
  have h3 := pRevMove_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) haA.symm (S a).reverse S2
    (by simp [S2, S1, Function.update, hfA.symm, hAB, hS0A])
  let S3 := Function.update (Function.update S2 tA []) a ((S a).reverse.reverse ++ S2 a)
  have h4 := pRevMove_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) hbB.symm ys1.reverse S3
    (by simp [S3, S2, S1, Function.update, haB.symm, hAB.symm, hfB.symm, hS0B])
  have hupd :
      Function.update (Function.update S3 tB []) b (ys1.reverse.reverse ++ S3 b) =
      Function.update S flag (if S a = S b then [some true] else []) := by
    funext i
    by_cases hb' : i = b
    · subst hb'; simp [S3, S2, S1, S0, Function.update, hbf, hab.symm, hbA, hbB, hys]
    · by_cases hB : i = tB
      · subst hB; simp [Function.update, hb', hfB.symm, htB]
      · by_cases ha' : i = a
        · subst ha'; simp [S3, S2, S1, S0, Function.update, hb', hB, haf, haA]
        · by_cases hA : i = tA
          · subst hA; simp [S3, S2, S1, S0, Function.update, hb', hB, ha', hfA.symm, htA]
          · by_cases hf : i = flag
            · subst hf; simp [S3, S2, S1, S0, Function.update, hb', hB, ha', hA]
            · simp [S3, S2, S1, S0, Function.update, hb', hB, ha', hA, hf]
  have hys1_le : ys1.length ≤ (S b).length := by
    have := congrArg List.length hys; simp at this; omega
  exact ((SExecLe.seq h0 (SExecLe.seq h1 (SExecLe.seq h2 (SExecLe.seq h3 h4)))).congr hupd).mono (by
    simp only [List.length_reverse] at *; omega)

/-! ### 18. `pSplitOnNone` -/

def pSplitOnNone (src dst flag tmp : Fin N) : SProg N :=
  .seq (.push flag (some true))
    (.seq (.whileNE flag
      (.branch src (.pop flag)
        (.seq (.pop src) (.pop flag))
        (.seq (.pop src) (.push tmp (some false)))
        (.seq (.pop src) (.push tmp (some true)))))
      (pRevMove tmp dst))

lemma pSplitOnNone_loop {src flag tmp : Fin N}
    (hsf : src ≠ flag) (hst : src ≠ tmp) (hft : flag ≠ tmp) :
    ∀ (xs rest : List (Option Bool)) (S : Fin N → List (Option Bool)),
      (∀ a ∈ xs, a ≠ none) → S src = xs ++ none :: rest → S flag = [some true] →
      SExecLe f₁ T₁ f₂ T₂
        (.whileNE flag
          (.branch src (.pop flag)
            (.seq (.pop src) (.pop flag))
            (.seq (.pop src) (.push tmp (some false)))
            (.seq (.pop src) (.push tmp (some true)))))
        S
        (Function.update
          (Function.update (Function.update S src rest) flag [])
          tmp (xs.reverse ++ S tmp))
        (4 * xs.length + 5)
  | [], rest, S, _, hs, hfl => by
      have hp1 : SExecLe f₁ T₁ f₂ T₂ (.pop src) S (Function.update S src rest) 1 := by
        simpa [hs] using SExecLe.pop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) src S
      have hp2 : SExecLe f₁ T₁ f₂ T₂ (.pop flag) (Function.update S src rest)
          (Function.update (Function.update S src rest) flag []) 1 := by
        simpa [Function.update, hsf.symm, hfl] using
          SExecLe.pop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) flag (Function.update S src rest)
      have hstep :
          SExecLe f₁ T₁ f₂ T₂
            (.branch src (.pop flag)
              (.seq (.pop src) (.pop flag))
              (.seq (.pop src) (.push tmp (some false)))
              (.seq (.pop src) (.push tmp (some true))))
            S (Function.update (Function.update S src rest) flag []) 3 :=
        SExecLe.branch_none hs (SExecLe.seq hp1 hp2)
      have hnil :
          SExecLe f₁ T₁ f₂ T₂
            (.whileNE flag
              (.branch src (.pop flag)
                (.seq (.pop src) (.pop flag))
                (.seq (.pop src) (.push tmp (some false)))
                (.seq (.pop src) (.push tmp (some true)))))
            (Function.update (Function.update S src rest) flag [])
            (Function.update (Function.update S src rest) flag []) 1 :=
        SExecLe.while_nil (by simp)
      have hupd :
          Function.update (Function.update S src rest) flag [] =
          Function.update (Function.update (Function.update S src rest) flag []) tmp ([] ++ S tmp) := by
        funext i
        by_cases ht : i = tmp
        · subst ht; simp [Function.update, hft.symm, hst.symm]
        · simp [Function.update, ht]
      exact ((SExecLe.while_cons hfl hstep hnil).congr hupd).mono (by omega)
  | a :: xs, rest, S, hno, hs, hfl => by
      have ha_ne : a ≠ none := hno a (List.mem_cons_self ..)
      cases a with
      | none => exact absurd rfl ha_ne
      | some bv =>
          have hp1 : SExecLe f₁ T₁ f₂ T₂ (.pop src) S (Function.update S src (xs ++ none :: rest)) 1 := by
            simpa [hs] using SExecLe.pop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) src S
          have hp2 : SExecLe f₁ T₁ f₂ T₂ (.push tmp (some bv))
              (Function.update S src (xs ++ none :: rest))
              (Function.update (Function.update S src (xs ++ none :: rest)) tmp (some bv :: S tmp)) 1 := by
            simpa [Function.update, hst.symm] using
              SExecLe.push (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) tmp (some bv)
                (Function.update S src (xs ++ none :: rest))
          have hstep :
              SExecLe f₁ T₁ f₂ T₂
                (.branch src (.pop flag) (.seq (.pop src) (.pop flag))
                  (.seq (.pop src) (.push tmp (some false)))
                  (.seq (.pop src) (.push tmp (some true))))
                S (Function.update (Function.update S src (xs ++ none :: rest)) tmp (some bv :: S tmp)) 3 := by
            cases bv with
            | false => exact SExecLe.branch_false hs (SExecLe.seq hp1 hp2)
            | true => exact SExecLe.branch_true hs (SExecLe.seq hp1 hp2)
          let S1 := Function.update (Function.update S src (xs ++ none :: rest)) tmp (some bv :: S tmp)
          have hrest := pSplitOnNone_loop hsf hst hft xs rest S1
            (fun b hb => hno b (List.mem_cons_of_mem _ hb))
            (by simp [S1, Function.update, hst])
            (by simp [S1, Function.update, hft, hsf.symm, hfl])
          have hupd :
              Function.update (Function.update (Function.update S1 src rest) flag [])
                tmp (xs.reverse ++ S1 tmp) =
              Function.update (Function.update (Function.update S src rest) flag [])
                tmp ((some bv :: xs).reverse ++ S tmp) := by
            funext i
            by_cases ht : i = tmp
            · subst ht; simp [S1, Function.update]
            · by_cases hf : i = flag
              · subst hf; simp [Function.update, ht]
              · by_cases hs' : i = src
                · subst hs'; simp [Function.update, ht, hf]
                · simp [S1, Function.update, ht, hf, hs']
          exact ((SExecLe.while_cons hfl hstep hrest).congr hupd).mono (by simp; omega)

lemma pSplitOnNone_spec {src dst flag tmp : Fin N}
    (hsd : src ≠ dst) (hsf : src ≠ flag) (hst : src ≠ tmp)
    (hdf : dst ≠ flag) (hdt : dst ≠ tmp) (hft : flag ≠ tmp)
    (xs rest : List (Option Bool)) (S : Fin N → List (Option Bool))
    (hno : ∀ a ∈ xs, a ≠ none) (hs : S src = xs ++ none :: rest)
    (hdst : S dst = []) (hfl : S flag = []) (htmp : S tmp = []) :
    SExecLe f₁ T₁ f₂ T₂ (pSplitOnNone src dst flag tmp) S
      (Function.update (Function.update S src rest) dst xs)
      (8 * xs.length + 7) := by
  have h0 := SExecLe.push (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) flag (some true) S
  rw [hfl] at h0
  let S0 := Function.update S flag [some true]
  have h1 := pSplitOnNone_loop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) hsf hst hft xs rest S0
    hno (by simp [S0, hsf, hs]) (by simp [S0])
  have hS0t : S0 tmp = [] := by simp [S0, hft.symm, htmp]
  let S1 := Function.update (Function.update (Function.update S0 src rest) flag []) tmp (xs.reverse ++ S0 tmp)
  have h2 := pRevMove_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) hdt.symm xs.reverse S1
    (by simp [S1, hS0t])
  have hupd :
      Function.update (Function.update S1 tmp []) dst (xs.reverse.reverse ++ S1 dst) =
      Function.update (Function.update S src rest) dst xs := by
    funext i
    by_cases hd : i = dst
    · subst hd; simp [S1, S0, Function.update, hdt, hdf, hsd.symm, hdst]
    · by_cases ht : i = tmp
      · subst ht; simp [Function.update, hd, hst.symm, htmp]
      · by_cases hf : i = flag
        · subst hf; simp [S1, Function.update, hd, ht, hsf.symm, hfl]
        · by_cases hs' : i = src
          · subst hs'; simp [S1, S0, Function.update, hd, ht, hf]
          · simp [S1, S0, Function.update, hd, ht, hf, hs']
  exact ((SExecLe.seq h0 (SExecLe.seq h1 h2)).congr hupd).mono (by simp; omega)

end BasicRules

end SProgLib

/-! ## Stage 3: Polynomial-Time Computability of `gFn` -/

namespace YaoGPoly

open Turing StateTransition YaoOWF YaoSProg SProgLib

lemma SExecLe.call1 {N : ℕ} {f₁ : List Bool → List Bool} {T₁ : ℕ → ℕ}
    {f₂ : ℕ × List Bool × List Bool → List Bool} {T₂ : ℕ → ℕ}
    {inK outK : Fin N} {S : Fin N → List (Option Bool)} (x : List Bool)
    (h : S inK = x.map some) :
    SExecLe f₁ T₁ f₂ T₂ (.call1 inK outK) S
      (Function.update (Function.update S inK []) outK
        ((f₁ x).map some ++ (Function.update S inK []) outK))
      (2 * x.length + 2 * (f₁ x).length + T₁ x.length + 4) :=
  ⟨_, .call1 x h, le_rfl⟩

lemma SExecLe.call2 {N : ℕ} {f₁ : List Bool → List Bool} {T₁ : ℕ → ℕ}
    {f₂ : ℕ × List Bool × List Bool → List Bool} {T₂ : ℕ → ℕ}
    {inK outK : Fin N} {S : Fin N → List (Option Bool)} (a : ℕ × List Bool × List Bool)
    (h : S inK = encTuple a) :
    SExecLe f₁ T₁ f₂ T₂ (.call2 inK outK) S
      (Function.update (Function.update S inK []) outK
        ((f₂ a).map some ++ (Function.update S inK []) outK))
      (2 * (encTuple a).length + 2 * (f₂ a).length + T₂ (encTuple a).length + 4) :=
  ⟨_, .call2 a h, le_rfl⟩

abbrev gIn : Fin 12 := 0
abbrev gOut : Fin 12 := 1
abbrev gN : Fin 12 := 2
abbrev gEll : Fin 12 := 3
abbrev gT : Fin 12 := 4
abbrev gAcc : Fin 12 := 5
abbrev gBlk : Fin 12 := 6
abbrev gFOut : Fin 12 := 7
abbrev gT1 : Fin 12 := 8
abbrev gT2 : Fin 12 := 9
abbrev gT3 : Fin 12 := 10
abbrev gT4 : Fin 12 := 11

noncomputable def gEllStep (c : ℕ) : SProg 12 :=
  .seq (.pop gT)
    (.seq (.push gEll (some true))
      (.seq (pEvalPolyUnary (blockCapPoly c) gEll gAcc gT1 gT2 gT3 gT4)
        (.seq (pCmpLeUnary gAcc gN gT gT1 gT2)
          (.seq (pClear gAcc)
            (.branch gT (.pop gEll) .nop .nop .nop)))))

noncomputable def gEllOf (c : ℕ) : SProg 12 :=
  .seq (.push gT (some true)) (.whileNE gT (gEllStep c))

noncomputable def gEllStepPoly (c : ℕ) : Polynomial ℕ :=
  (evalPolyBoundPoly (blockCapPoly c) ((blockCapPoly c).natDegree + 1)).comp (Polynomial.X + 1) +
    Polynomial.C 25 * (nMaxPoly c + Polynomial.X + 1) + Polynomial.C 20

lemma gEllStep_eval (c n : ℕ) :
    (gEllStepPoly c).eval n =
      (evalPolyBoundPoly (blockCapPoly c) ((blockCapPoly c).natDegree + 1)).eval (n + 1) +
        25 * (blockCap c (n + 1) + n + 1) + 20 := by
  simp [gEllStepPoly, Polynomial.eval_comp, eval_nMaxPoly, nMax]

lemma gEllOf_loop {f₁ : List Bool → List Bool} {T₁ : ℕ → ℕ}
    {f₂ : ℕ × List Bool × List Bool → List Bool} {T₂ : ℕ → ℕ} (c n : ℕ) :
    ∀ (r m : ℕ) (S : Fin 12 → List (Option Bool)),
      m + r = ℓOf c n →
      S gN = unary n → S gEll = unary m → S gT = [some true] →
      S gAcc = [] → S gT1 = [] → S gT2 = [] → S gT3 = [] → S gT4 = [] →
      SExecLe f₁ T₁ f₂ T₂ (.whileNE gT (gEllStep c)) S
        (Function.update (Function.update S gT []) gEll (unary (ℓOf c n)))
        ((r + 1) * ((gEllStepPoly c).eval n + 2))
  | r, m, S, hmr, hN, hEll, hT, hAcc, h1, h2, h3, h4 => by
      have hm_le_n : m ≤ n := by
        have h1' : m ≤ ℓOf c n := by omega
        exact le_trans h1' (le_trans (le_blockCap c (ℓOf c n)) (blockCap_ℓOf_le c n))
      have hp1 : SExecLe f₁ T₁ f₂ T₂ (.pop gT) S (Function.update S gT []) 1 := by
        simpa [hT] using SExecLe.pop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) gT S
      let S1 := Function.update S gT []
      have hp2 : SExecLe f₁ T₁ f₂ T₂ (.push gEll (some true)) S1
          (Function.update S1 gEll (unary (m + 1))) 1 := by
        simpa [S1, Function.update, show gEll ≠ gT by decide, hEll, unary_succ] using
          SExecLe.push (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) gEll (some true) S1
      let S2 := Function.update S1 gEll (unary (m + 1))
      have hp3 := pEvalPolyUnary_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂)
        (blockCapPoly c) (x := gEll) (dst := gAcc) (t1 := gT1) (t2 := gT2) (t3 := gT3) (t4 := gT4)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (m := m + 1) S2 (by simp [S2])
        (by simp [S2, S1, Function.update, Fin.ext_iff, h1])
        (by simp [S2, S1, Function.update, Fin.ext_iff, h2])
        (by simp [S2, S1, Function.update, Fin.ext_iff, h3])
        (by simp [S2, S1, Function.update, Fin.ext_iff, h4])
      have hS2Acc : S2 gAcc = [] := by simp [S2, S1, Function.update, Fin.ext_iff, hAcc]
      rw [hS2Acc, List.append_nil, eval_blockCapPoly] at hp3
      let S3 := Function.update S2 gAcc (unary (blockCap c (m + 1)))
      have hp4 := pCmpLeUnary_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂)
        (a := gAcc) (b := gN) (flag := gT) (tA := gT1) (tB := gT2)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        S3 (by simp [S3, S2, S1, Function.update, Fin.ext_iff])
        (by simp [S3, S2, S1, Function.update, Fin.ext_iff, h1])
        (by simp [S3, S2, S1, Function.update, Fin.ext_iff, h2])
      have hS3Acc : S3 gAcc = unary (blockCap c (m + 1)) := by simp [S3]
      have hS3N : S3 gN = unary n := by simp [S3, S2, S1, Function.update, Fin.ext_iff, hN]
      rw [hS3Acc, hS3N, unary_length, unary_length] at hp4
      let S4 := Function.update S3 gT (if blockCap c (m + 1) ≤ n then [some true] else [])
      have hp5 := pClear_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) gAcc
        (unary (blockCap c (m + 1))) S4 (by simp [S4, S3, Function.update, Fin.ext_iff])
      let S5 := Function.update S4 gAcc []
      have hstep_bound :
          1 + (1 + ((evalPolyBoundPoly (blockCapPoly c) ((blockCapPoly c).natDegree + 1)).eval (m + 1) +
            (20 * (blockCap c (m + 1) + n) + 10 + (2 * (unary (blockCap c (m + 1))).length + 1 + 2)))) ≤
          (gEllStepPoly c).eval n := by
        rw [gEllStep_eval, unary_length]
        have he1 := poly_eval_mono (evalPolyBoundPoly (blockCapPoly c) ((blockCapPoly c).natDegree + 1))
          (show m + 1 ≤ n + 1 by omega)
        have he2 := blockCap_mono c (show m + 1 ≤ n + 1 by omega)
        omega
      cases r with
      | zero =>
          have hm_eq : m = ℓOf c n := by omega
          have hgt : ¬ blockCap c (m + 1) ≤ n := by
            rw [hm_eq]; exact Nat.not_le_of_gt (lt_blockCap_ℓOf_succ c n)
          have hS5T : S5 gT = [] := by simp [S5, S4, Function.update, Fin.ext_iff, hgt]
          have hp6p : SExecLe f₁ T₁ f₂ T₂ (.pop gEll) S5 (Function.update S5 gEll (unary m)) 1 := by
            simpa [S5, S4, S3, S2, Function.update, Fin.ext_iff, unary_succ] using
              SExecLe.pop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) gEll S5
          have hp6 : SExecLe f₁ T₁ f₂ T₂ (.branch gT (.pop gEll) .nop .nop .nop)
              S5 (Function.update S5 gEll (unary m)) 2 :=
            SExecLe.branch_nil hS5T hp6p
          have hbody := SExecLe.seq hp1 (SExecLe.seq hp2 (SExecLe.seq hp3 (SExecLe.seq hp4 (SExecLe.seq hp5 hp6))))
          let S6 := Function.update S5 gEll (unary m)
          have hnil : SExecLe f₁ T₁ f₂ T₂ (.whileNE gT (gEllStep c)) S6 S6 1 :=
            SExecLe.while_nil (by simp [S6, Fin.ext_iff, hS5T])
          have hupd : S6 = Function.update (Function.update S gT []) gEll (unary (ℓOf c n)) := by
            funext i
            by_cases hi1 : i = gEll
            · subst hi1; simp [S6, hm_eq]
            · by_cases hi2 : i = gT
              · subst hi2; simp [S6, Function.update, Fin.ext_iff, hS5T]
              · by_cases hi3 : i = gAcc
                · subst hi3; simp [S6, S5, Function.update, Fin.ext_iff, hAcc]
                · simp [S6, S5, S4, S3, S2, S1, Function.update, hi1, hi2, hi3]
          exact ((SExecLe.while_cons hT hbody hnil).congr hupd).mono (by omega)
      | succ r' =>
          have hle : blockCap c (m + 1) ≤ n := by
            exact le_trans (blockCap_mono c (by omega : m + 1 ≤ ℓOf c n)) (blockCap_ℓOf_le c n)
          have hS5T : S5 gT = [some true] := by simp [S5, S4, Function.update, Fin.ext_iff, hle]
          have hp6 : SExecLe f₁ T₁ f₂ T₂ (.branch gT (.pop gEll) .nop .nop .nop) S5 S5 2 :=
            (SExecLe.branch_true hS5T (SExecLe.nop S5)).mono (by omega)
          have hbody := SExecLe.seq hp1 (SExecLe.seq hp2 (SExecLe.seq hp3 (SExecLe.seq hp4 (SExecLe.seq hp5 hp6))))
          have hrest := gEllOf_loop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) c n r' (m + 1) S5
            (by omega) (by simp [S5, S4, S3, S2, S1, Function.update, Fin.ext_iff, hN])
            (by simp [S5, S4, S3, S2, Function.update, Fin.ext_iff]) hS5T
            (by simp [S5])
            (by simp [S5, S4, S3, S2, S1, Function.update, Fin.ext_iff, h1])
            (by simp [S5, S4, S3, S2, S1, Function.update, Fin.ext_iff, h2])
            (by simp [S5, S4, S3, S2, S1, Function.update, Fin.ext_iff, h3])
            (by simp [S5, S4, S3, S2, S1, Function.update, Fin.ext_iff, h4])
          have hupd :
              Function.update (Function.update S5 gT []) gEll (unary (ℓOf c n)) =
              Function.update (Function.update S gT []) gEll (unary (ℓOf c n)) := by
            funext i
            by_cases hi1 : i = gEll
            · subst hi1; simp
            · by_cases hi2 : i = gT
              · subst hi2; simp [hi1]
              · by_cases hi3 : i = gAcc
                · subst hi3; simp [S5, Function.update, Fin.ext_iff, hAcc]
                · simp [S5, S4, S3, S2, S1, Function.update, hi1, hi2, hi3]
          have hmul : (r' + 1 + 1) * ((gEllStepPoly c).eval n + 2) =
              ((gEllStepPoly c).eval n + 2) + (r' + 1) * ((gEllStepPoly c).eval n + 2) := by ring
          exact ((SExecLe.while_cons hT hbody hrest).congr hupd).mono (by omega)

lemma gEllOf_spec {f₁ : List Bool → List Bool} {T₁ : ℕ → ℕ}
    {f₂ : ℕ × List Bool × List Bool → List Bool} {T₂ : ℕ → ℕ} (c n : ℕ)
    (S : Fin 12 → List (Option Bool))
    (hN : S gN = unary n) (hEll : S gEll = []) (hT : S gT = [])
    (hAcc : S gAcc = []) (h1 : S gT1 = []) (h2 : S gT2 = []) (h3 : S gT3 = []) (h4 : S gT4 = []) :
    SExecLe f₁ T₁ f₂ T₂ (gEllOf c) S (Function.update S gEll (unary (ℓOf c n)))
      ((n + 1) * ((gEllStepPoly c).eval n + 2) + 1) := by
  have h0 : SExecLe f₁ T₁ f₂ T₂ (.push gT (some true)) S (Function.update S gT [some true]) 1 := by
    simpa [hT] using SExecLe.push (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) gT (some true) S
  let S0 := Function.update S gT [some true]
  have hloop := gEllOf_loop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) c n (ℓOf c n) 0 S0
    (by omega)
    (by simp [S0, Fin.ext_iff, hN])
    (by simp [S0, Fin.ext_iff, hEll])
    (by simp [S0])
    (by simp [S0, Fin.ext_iff, hAcc])
    (by simp [S0, Fin.ext_iff, h1])
    (by simp [S0, Fin.ext_iff, h2])
    (by simp [S0, Fin.ext_iff, h3])
    (by simp [S0, Fin.ext_iff, h4])
  have hupd :
      Function.update (Function.update S0 gT []) gEll (unary (ℓOf c n)) =
      Function.update S gEll (unary (ℓOf c n)) := by
    funext i
    by_cases hi1 : i = gEll
    · subst hi1; simp
    · by_cases hi2 : i = gT
      · subst hi2; simp [Function.update, Fin.ext_iff, hT]
      · simp [S0, Function.update, hi1, hi2]
  have hℓ_le : ℓOf c n ≤ n := le_trans (le_blockCap c (ℓOf c n)) (blockCap_ℓOf_le c n)
  have hmul : (ℓOf c n + 1) * ((gEllStepPoly c).eval n + 2) ≤ (n + 1) * ((gEllStepPoly c).eval n + 2) :=
    Nat.mul_le_mul_right _ (by omega)
  exact ((SExecLe.seq h0 hloop).congr hupd).mono (by omega)

def gBlockStep : SProg 12 :=
  .seq (.pop gT)
    (.seq (pTakeMove gEll gIn gBlk gT1 gT2)
      (.seq (.call1 gBlk gFOut)
        (pStreamEncBits gFOut gAcc)))

lemma gBlockLoop_spec {f₁ : List Bool → List Bool} {T₁P O₁ : Polynomial ℕ}
    {f₂ : ℕ × List Bool × List Bool → List Bool} {T₂ : ℕ → ℕ}
    (hO : ∀ s : List Bool, (f₁ s).length ≤ O₁.eval s.length)
    (ℓ n : ℕ) (hℓn : ℓ ≤ n) (x : List Bool) :
    ∀ (rem j : ℕ) (acc : List (Option Bool)) (S : Fin 12 → List (Option Bool)),
      S gT = unary rem → S gEll = unary ℓ →
      S gIn = (x.drop (j * ℓ)).map some → S gAcc = acc →
      S gBlk = [] → S gFOut = [] → S gT1 = [] → S gT2 = [] →
      SExecLe f₁ (fun m => T₁P.eval m) f₂ T₂ (.whileNE gT gBlockStep) S
        (Function.update
          (Function.update (Function.update S gT []) gIn ((x.drop ((j + rem) * ℓ)).map some))
          gAcc ((((List.range rem).flatMap (fun m => encBits (f₁ (block ℓ (j + m) x)))).map some).reverse ++ acc))
        (rem * (20 * n + 8 * O₁.eval n + T₁P.eval n + 15) + 1)
  | 0, j, acc, S, hT, _, hIn, hAcc, _, _, _, _ =>
      ((SExecLe.while_nil hT).congr (by
        funext i
        by_cases hi1 : i = gAcc
        · subst hi1; simp [hAcc]
        · by_cases hi2 : i = gIn
          · subst hi2; simp [Function.update, Fin.ext_iff, hIn]
          · by_cases hi3 : i = gT
            · subst hi3; simp [Function.update, Fin.ext_iff, hT]
            · simp [Function.update, hi1, hi2, hi3])).mono (by simp)
  | rem + 1, j, acc, S, hT, hEll, hIn, hAcc, hBlk, hFOut, h1, h2 => by
      have hp1 : SExecLe f₁ (fun m => T₁P.eval m) f₂ T₂ (.pop gT) S (Function.update S gT (unary rem)) 1 := by
        simpa [hT, unary_succ] using
          SExecLe.pop (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂) gT S
      let S1 := Function.update S gT (unary rem)
      have hp2 := pTakeMove_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂)
        (cnt := gEll) (src := gIn) (dst := gBlk) (tC := gT1) (tS := gT2)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        S1 (by simp [S1, Fin.ext_iff, h1])
        (by simp [S1, Fin.ext_iff, h2])
      have hS1Ell : S1 gEll = unary ℓ := by simp [S1, Fin.ext_iff, hEll]
      have hS1In : S1 gIn = (x.drop (j * ℓ)).map some := by simp [S1, Fin.ext_iff, hIn]
      have hS1Blk : S1 gBlk = [] := by simp [S1, Fin.ext_iff, hBlk]
      have hdrop : ((x.drop (j * ℓ)).map some).drop ℓ = (x.drop ((j + 1) * ℓ)).map some := by
        rw [← List.map_drop, List.drop_drop, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have htake : ((x.drop (j * ℓ)).map some).take ℓ = (block ℓ j x).map some := by
        rw [← List.map_take]; rfl
      rw [hS1Ell, hS1In, hS1Blk, unary_length, hdrop, htake, List.append_nil] at hp2
      let S2 := Function.update (Function.update S1 gIn ((x.drop ((j + 1) * ℓ)).map some))
        gBlk ((block ℓ j x).map some)
      have hp3 := SExecLe.call1 (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂)
        (inK := gBlk) (outK := gFOut) (S := S2) (block ℓ j x) (by simp [S2])
      have hS2FOut : Function.update S2 gBlk [] gFOut = [] := by
        simp [S2, S1, Function.update, Fin.ext_iff, hFOut]
      rw [hS2FOut, List.append_nil] at hp3
      let S3 := Function.update (Function.update S2 gBlk []) gFOut ((f₁ (block ℓ j x)).map some)
      have hp4 := pStreamEncBits_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂)
        (src := gFOut) (acc := gAcc) (by decide) (f₁ (block ℓ j x)) S3 (by simp [S3])
      let S4 := Function.update (Function.update S3 gFOut []) gAcc
        (((encBits (f₁ (block ℓ j x))).map some).reverse ++ acc)
      have hS3Acc : S3 gAcc = acc := by simp [S3, S2, S1, Function.update, Fin.ext_iff, hAcc]
      have hp4' : SExecLe f₁ (fun m => T₁P.eval m) f₂ T₂ (pStreamEncBits gFOut gAcc) S3 S4
          (5 * (f₁ (block ℓ j x)).length + 3) := by
        simpa [S4, encBits, hS3Acc] using hp4
      have hbody := SExecLe.seq hp1 (SExecLe.seq hp2 (SExecLe.seq hp3 hp4'))
      have hrest := gBlockLoop_spec (T₁P := T₁P) (f₂ := f₂) (T₂ := T₂) hO ℓ n hℓn x rem (j + 1)
        (((encBits (f₁ (block ℓ j x))).map some).reverse ++ acc) S4
        (by simp [S4, S3, S2, S1, Function.update, Fin.ext_iff])
        (by simp [S4, S3, S2, S1, Function.update, Fin.ext_iff, hEll])
        (by simp [S4, S3, S2, Function.update, Fin.ext_iff]) (by simp [S4])
        (by simp [S4, S3, Function.update, Fin.ext_iff]) (by simp [S4, Function.update, Fin.ext_iff])
        (by simp [S4, S3, S2, S1, Function.update, Fin.ext_iff, h1])
        (by simp [S4, S3, S2, S1, Function.update, Fin.ext_iff, h2])
      have hupd :
          Function.update
            (Function.update (Function.update S4 gT []) gIn ((x.drop ((j + 1 + rem) * ℓ)).map some))
            gAcc ((((List.range rem).flatMap (fun m => encBits (f₁ (block ℓ (j + 1 + m) x)))).map some).reverse ++
              (((encBits (f₁ (block ℓ j x))).map some).reverse ++ acc)) =
          Function.update
            (Function.update (Function.update S gT []) gIn ((x.drop ((j + (rem + 1)) * ℓ)).map some))
            gAcc ((((List.range (rem + 1)).flatMap (fun m => encBits (f₁ (block ℓ (j + m) x)))).map some).reverse ++ acc) := by
        funext i
        by_cases hi1 : i = gAcc
        · subst hi1
          have hrange :
              (List.range (rem + 1)).flatMap (fun m => encBits (f₁ (block ℓ (j + m) x))) =
              encBits (f₁ (block ℓ j x)) ++
                (List.range rem).flatMap (fun m => encBits (f₁ (block ℓ (j + 1 + m) x))) := by
            rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
            simp only [Nat.add_zero]
            congr 1
            apply List.flatMap_congr
            intro m _
            have : j + (m + 1) = j + 1 + m := by omega
            rw [this]
          simp [Function.update, hrange, List.map_append, List.reverse_append, List.append_assoc]
        · by_cases hi2 : i = gIn
          · subst hi2
            have : j + 1 + rem = j + (rem + 1) := by omega
            simp [Function.update, hi1, this]
          · by_cases hi3 : i = gT
            · subst hi3; simp [Function.update, hi1, hi2]
            · by_cases hi4 : i = gFOut
              · subst hi4; simp [S4, Function.update, Fin.ext_iff, hFOut]
              · by_cases hi5 : i = gBlk
                · subst hi5; simp [S4, S3, Function.update, Fin.ext_iff, hBlk]
                · simp [S4, S3, S2, S1, Function.update, hi1, hi2, hi3, hi4, hi5]
      have hblen : (block ℓ j x).length ≤ n := le_trans (by simp [block]) hℓn
      have hf_len : (f₁ (block ℓ j x)).length ≤ O₁.eval n :=
        le_trans (hO _) (poly_eval_mono O₁ hblen)
      have hT_le : T₁P.eval (block ℓ j x).length ≤ T₁P.eval n := poly_eval_mono T₁P hblen
      have hstep_mul :
          (rem + 1) * (20 * n + 8 * O₁.eval n + T₁P.eval n + 15) =
          (20 * n + 8 * O₁.eval n + T₁P.eval n + 15) + rem * (20 * n + 8 * O₁.eval n + T₁P.eval n + 15) := by ring
      exact ((SExecLe.while_cons hT hbody hrest).congr hupd).mono (by omega)

noncomputable def gBody (c : ℕ) : SProg 12 :=
  .seq (pEvalPolyUnary (tPoly c) gEll gT gT1 gT2 gT3 gT4)
    (.seq (pCopy gN gAcc gT1)
      (.seq (.push gAcc (some false))
        (.seq (.whileNE gT gBlockStep)
          (.seq (pRevMove gIn gAcc)
            (pRevMove gAcc gOut)))))

noncomputable def gProg (c : ℕ) : SProg 12 :=
  .seq (pLenUnary gIn gN gT1)
    (.seq (gEllOf c)
      (.branch gEll .nop (gBody c) (gBody c) (gBody c)))

noncomputable def gTimePoly (c : ℕ) (T₁P O₁ : Polynomial ℕ) : Polynomial ℕ :=
  (Polynomial.X + 1) * (gEllStepPoly c + Polynomial.C 2) +
  evalPolyBoundPoly (tPoly c) ((tPoly c).natDegree + 1) +
  Polynomial.X * (Polynomial.C 30 * Polynomial.X + Polynomial.C 20 * O₁ + T₁P + Polynomial.C 30) +
  Polynomial.C 50 * Polynomial.X + Polynomial.C 50

lemma gFn_length_le {f₁ : List Bool → List Bool} {O₁ : Polynomial ℕ}
    (hO : ∀ s : List Bool, (f₁ s).length ≤ O₁.eval s.length) (c : ℕ) (x : List Bool) :
    (gFn f₁ c x).length ≤ x.length * (2 * O₁.eval x.length + 2) + 2 * x.length + 1 := by
  dsimp only [gFn]
  split_ifs with h0
  · simp
  · set n := x.length
    set ℓ := ℓOf c n
    set t := tOf c ℓ
    have hℓn : ℓ ≤ n := le_trans (le_blockCap c ℓ) (blockCap_ℓOf_le c n)
    have htn : t ≤ n := by
      have hℓ1 : 1 ≤ ℓ := Nat.pos_of_ne_zero h0
      have h1 : t ≤ ℓ * t := Nat.le_mul_of_pos_left t hℓ1
      exact le_trans h1 (blockCap_ℓOf_le c n)
    have hflat :
        ((List.range t).flatMap (fun j => encBits (f₁ (block ℓ j x)))).length ≤
          t * (2 * O₁.eval n + 2) := by
      rw [List.length_flatMap]
      have hmap : ∀ j ∈ List.range t, (encBits (f₁ (block ℓ j x))).length ≤ 2 * O₁.eval n + 2 := by
        intro j _
        have hbl : (block ℓ j x).length ≤ n := le_trans (by simp [block]) hℓn
        have hfl : (f₁ (block ℓ j x)).length ≤ O₁.eval n := le_trans (hO _) (poly_eval_mono O₁ hbl)
        have henc : ∀ s : List Bool, (encBits s).length = 2 * s.length + 2 := by
          intro s; simp [encBits, List.length_flatMap]; ring
        rw [henc]; omega
      calc ((List.range t).map (fun j => (encBits (f₁ (block ℓ j x))).length)).sum
          ≤ ((List.range t).map (fun _ => 2 * O₁.eval n + 2)).sum := by
            apply List.sum_le_sum; intro j hj; exact hmap j hj
        _ = t * (2 * O₁.eval n + 2) := by simp
    have hmul : t * (2 * O₁.eval n + 2) ≤ n * (2 * O₁.eval n + 2) :=
      Nat.mul_le_mul_right _ htn
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
      List.length_drop]
    omega

lemma gProg_spec {f₁ : List Bool → List Bool} {T₁P O₁ : Polynomial ℕ}
    {f₂ : ℕ × List Bool × List Bool → List Bool} {T₂ : ℕ → ℕ}
    (hO : ∀ s : List Bool, (f₁ s).length ≤ O₁.eval s.length) (c : ℕ) (x : List Bool) :
    ∃ S',
      SExecLe f₁ (fun m => T₁P.eval m) f₂ T₂ (gProg c)
        (initUserStacks (by decide : 2 ≤ 12) (x.map some)) S'
        ((gTimePoly c T₁P O₁).eval x.length) ∧
      S' gOut = (gFn f₁ c x).map some := by
  let S0 := initUserStacks (by decide : 2 ≤ 12) (x.map some)
  set n := x.length
  set ℓ := ℓOf c n
  have hS0 : ∀ k : Fin 12, k ≠ gIn → S0 k = [] := by
    intro k hk
    simp [S0, initUserStacks, hk]
  have hS0In : S0 gIn = x.map some := by simp [S0, initUserStacks]
  have hp1 := pLenUnary_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂)
    (src := gIn) (dst := gN) (tmp := gT1) (by decide) (by decide) (by decide) S0
    (hS0 gT1 (by decide))
  rw [hS0In, hS0 gN (by decide), List.append_nil, List.length_map] at hp1
  let S1 := Function.update S0 gN (unary n)
  have hp2 := gEllOf_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂) c n S1
    (by simp [S1])
    (by simp [S1, Fin.ext_iff, hS0 gEll (by decide)])
    (by simp [S1, Fin.ext_iff, hS0 gT (by decide)])
    (by simp [S1, Fin.ext_iff, hS0 gAcc (by decide)])
    (by simp [S1, Fin.ext_iff, hS0 gT1 (by decide)])
    (by simp [S1, Fin.ext_iff, hS0 gT2 (by decide)])
    (by simp [S1, Fin.ext_iff, hS0 gT3 (by decide)])
    (by simp [S1, Fin.ext_iff, hS0 gT4 (by decide)])
  let S2 := Function.update S1 gEll (unary ℓ)
  by_cases hℓ0 : ℓ = 0
  · refine ⟨S2, ?_, ?_⟩
    · have hp3 : SExecLe f₁ (fun m => T₁P.eval m) f₂ T₂
          (.branch gEll .nop (gBody c) (gBody c) (gBody c)) S2 S2 2 :=
        SExecLe.branch_nil (by simp [S2, hℓ0]) (SExecLe.nop S2)
      refine (SExecLe.seq hp1 (SExecLe.seq hp2 hp3)).mono ?_
      simp only [gTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_one]
      omega
    · simp [S2, S1, Fin.ext_iff, hS0 gOut (by decide), gFn, n, ℓ, hℓ0]
  · have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero hℓ0
    have hℓn : ℓ ≤ n := le_trans (le_blockCap c ℓ) (blockCap_ℓOf_le c n)
    set t := tOf c ℓ
    have htn : t ≤ n := le_trans (Nat.le_mul_of_pos_left t hℓpos) (blockCap_ℓOf_le c n)
    have hb1 := pEvalPolyUnary_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂)
      (tPoly c) (x := gEll) (dst := gT) (t1 := gT1) (t2 := gT2) (t3 := gT3) (t4 := gT4)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (m := ℓ) S2
      (by simp [S2])
      (by simp [S2, S1, Fin.ext_iff, hS0 gT1 (by decide)])
      (by simp [S2, S1, Fin.ext_iff, hS0 gT2 (by decide)])
      (by simp [S2, S1, Fin.ext_iff, hS0 gT3 (by decide)])
      (by simp [S2, S1, Fin.ext_iff, hS0 gT4 (by decide)])
    have hS2T : S2 gT = [] := by simp [S2, S1, Fin.ext_iff, hS0 gT (by decide)]
    rw [hS2T, List.append_nil, eval_tPoly] at hb1
    let S3 := Function.update S2 gT (unary t)
    have hb2 := pCopy_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂)
      (src := gN) (dst := gAcc) (tmp := gT1) (by decide) (by decide) (by decide) S3
      (by simp [S3, S2, S1, Fin.ext_iff, hS0 gT1 (by decide)])
    have hS3N : S3 gN = unary n := by simp [S3, S2, S1, Fin.ext_iff]
    have hS3Acc : S3 gAcc = [] := by simp [S3, S2, S1, Fin.ext_iff, hS0 gAcc (by decide)]
    rw [hS3N, hS3Acc, List.append_nil, unary_length] at hb2
    let S4 := Function.update S3 gAcc (unary n)
    have hb3 : SExecLe f₁ (fun m => T₁P.eval m) f₂ T₂ (.push gAcc (some false)) S4
        (Function.update S4 gAcc (some false :: unary n)) 1 := by
      simpa [S4] using
        SExecLe.push (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂) gAcc (some false) S4
    let S5 := Function.update S4 gAcc (some false :: unary n)
    have hb4 := gBlockLoop_spec (f₁ := f₁) (T₁P := T₁P) (O₁ := O₁) (f₂ := f₂) (T₂ := T₂)
      hO ℓ n hℓn x t 0 (some false :: unary n) S5
      (by simp [S5, S4, S3, Fin.ext_iff])
      (by simp [S5, S4, S3, S2, Fin.ext_iff])
      (by simp [S5, S4, S3, S2, S1, Fin.ext_iff, hS0In]) (by simp [S5])
      (by simp [S5, S4, S3, S2, S1, Fin.ext_iff, hS0 gBlk (by decide)])
      (by simp [S5, S4, S3, S2, S1, Fin.ext_iff, hS0 gFOut (by decide)])
      (by simp [S5, S4, S3, S2, S1, Fin.ext_iff, hS0 gT1 (by decide)])
      (by simp [S5, S4, S3, S2, S1, Fin.ext_iff, hS0 gT2 (by decide)])
    let pref := List.replicate n true ++ [false] ++
      (List.range t).flatMap (fun m => encBits (f₁ (block ℓ m x)))
    have hpref_rev :
        (((List.range t).flatMap (fun m => encBits (f₁ (block ℓ (0 + m) x)))).map some).reverse ++
          (some false :: unary n) =
        (pref.map some).reverse := by
      simp only [Nat.zero_add, pref, List.map_append, List.reverse_append, List.append_assoc]
      congr 1
      have hrep : ((List.replicate n true).map some).reverse = unary n := by
        rw [List.map_replicate, ← unary_reverse]
      simp
    let S6 := Function.update
      (Function.update (Function.update S5 gT []) gIn ((x.drop (t * ℓ)).map some))
      gAcc (pref.map some).reverse
    have hb4' : SExecLe f₁ (fun m => T₁P.eval m) f₂ T₂ (.whileNE gT gBlockStep) S5 S6
        (t * (20 * n + 8 * O₁.eval n + T₁P.eval n + 15) + 1) :=
      hb4.congr (by dsimp only [S6]; rw [hpref_rev, Nat.zero_add])
    have hb5 := pRevMove_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂)
      (src := gIn) (dst := gAcc) (by decide) ((x.drop (t * ℓ)).map some) S6
      (by simp [S6, Fin.ext_iff])
    let S7 := Function.update (Function.update S6 gIn []) gAcc ((gFn f₁ c x).map some).reverse
    have hg_eq : ((x.drop (t * ℓ)).map some).reverse ++ S6 gAcc = ((gFn f₁ c x).map some).reverse := by
      have hS6Acc : S6 gAcc = (pref.map some).reverse := by simp [S6]
      have hg_def : gFn f₁ c x = pref ++ x.drop (t * ℓ) := by
        dsimp only [gFn, pref]
        have hne : ℓOf c x.length ≠ 0 := hℓ0
        simp only [hne, ↓reduceIte, n, ℓ, t]
      rw [hS6Acc, hg_def]
      simp [List.map_append, List.reverse_append]
    have hb5' : SExecLe f₁ (fun m => T₁P.eval m) f₂ T₂ (pRevMove gIn gAcc) S6 S7
        (4 * (x.drop (t * ℓ)).length + 1) :=
      (hb5.congr (by simp only [S7, hg_eq])).mono (by simp)
    have hb6 := pRevMove_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂)
      (src := gAcc) (dst := gOut) (by decide) ((gFn f₁ c x).map some).reverse S7 (by simp [S7])
    let S8 := Function.update (Function.update S7 gAcc []) gOut ((gFn f₁ c x).map some)
    have hS7Out : S7 gOut = [] := by
      simp [S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 gOut (by decide)]
    have hb6' : SExecLe f₁ (fun m => T₁P.eval m) f₂ T₂ (pRevMove gAcc gOut) S7 S8
        (4 * (gFn f₁ c x).length + 1) :=
      (hb6.congr (by simp only [S8, hS7Out, List.reverse_reverse, List.append_nil])).mono (by simp)
    have hbody := SExecLe.seq hb1 (SExecLe.seq hb2 (SExecLe.seq hb3 (SExecLe.seq hb4' (SExecLe.seq hb5' hb6'))))
    have hS2Ell : S2 gEll = some true :: unary (ℓ - 1) := by
      have hS2 : S2 gEll = unary ℓ := by simp [S2]
      have hsub : ℓ = (ℓ - 1) + 1 := by omega
      rw [hS2]; conv_lhs => rw [hsub]
      rfl
    have hp3 : SExecLe f₁ (fun m => T₁P.eval m) f₂ T₂
        (.branch gEll .nop (gBody c) (gBody c) (gBody c)) S2 S8 _ :=
      SExecLe.branch_true hS2Ell hbody
    refine ⟨S8, (SExecLe.seq hp1 (SExecLe.seq hp2 hp3)).mono ?_, by simp [S8]⟩
    simp only [gTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_one]
    have ht_poly := poly_eval_mono (evalPolyBoundPoly (tPoly c) ((tPoly c).natDegree + 1)) hℓn
    have hmul_loop : t * (20 * n + 8 * O₁.eval n + T₁P.eval n + 15) ≤
        n * (20 * n + 8 * O₁.eval n + T₁P.eval n + 15) := Nat.mul_le_mul_right _ htn
    have hglen := gFn_length_le hO c x
    have hdrop_len : (x.drop (t * ℓ)).length ≤ n := by simp [n]
    nlinarith

theorem gFn_polyTime (f : List Bool → List Bool) (c : ℕ)
    (hf : Nonempty (TM2ComputableInPolyTime id id f)) :
    Nonempty (TM2ComputableInPolyTime id id (gFn f c)) := by
  rcases hf with ⟨hM₁⟩
  refine ⟨compileToPolyTime (by decide : 2 ≤ 12) id some hM₁ dummyM2 (gProg c) (gFn f c)
    (gTimePoly c hM₁.time (tmOutputPoly hM₁)) ?_⟩
  intro x
  obtain ⟨S', ⟨t, ht, htle⟩, hout⟩ :=
    gProg_spec (f₁ := f) (T₁P := hM₁.time) (O₁ := tmOutputPoly hM₁)
      (f₂ := fun _ => []) (T₂ := fun m => dummyM2.time.eval m)
      (tmOutput_length_le hM₁) c x
  exact ⟨S', t, ht, hout, htle⟩

end YaoGPoly

/-! ## Stage 4: Polynomial-Time Computability of `invertFn` and Main Theorem `H2` -/

namespace YaoInvPoly

open Turing StateTransition YaoOWF YaoSProg SProgLib YaoGPoly

abbrev iIn : Fin 28 := 0
abbrev iOut : Fin 28 := 1
abbrev iEll : Fin 28 := 2
abbrev iY : Fin 28 := 3
abbrev iR : Fin 28 := 4
abbrev iT : Fin 28 := 5
abbrev iNLo : Fin 28 := 6
abbrev iNHi : Fin 28 := 7
abbrev iNRem : Fin 28 := 8
abbrev iD : Fin 28 := 9
abbrev iN : Fin 28 := 10
abbrev iS : Fin 28 := 11
abbrev iCA : Fin 28 := 12
abbrev iRCur : Fin 28 := 13
abbrev iJ : Fin 28 := 14
abbrev iJRem : Fin 28 := 15
abbrev iSRem : Fin 28 := 16
abbrev iMCnt : Fin 28 := 17
abbrev iAcc : Fin 28 := 18
abbrev iAIn : Fin 28 := 19
abbrev iAOut : Fin 28 := 20
abbrev iCand : Fin 28 := 21
abbrev iBest : Fin 28 := 22
abbrev iFlag : Fin 28 := 23
abbrev iBlk : Fin 28 := 24
abbrev iFOut : Fin 28 := 25
abbrev iT1 : Fin 28 := 26
abbrev iT2 : Fin 28 := 27

def invBlockStep : SProg 28 :=
  .seq (.pop iMCnt)
    (.seq (pTakeMove iEll iRCur iBlk iT1 iT2)
      (.seq (.call1 iBlk iFOut)
        (pStreamEncBits iFOut iAcc)))

lemma invBlockLoop_spec {f₁ : List Bool → List Bool} {T₁P O₁ : Polynomial ℕ}
    {f₂ : ℕ × List Bool × List Bool → List Bool} {T₂ : ℕ → ℕ}
    (hO₁ : ∀ s : List Bool, (f₁ s).length ≤ O₁.eval s.length)
    (ℓ L : ℕ) (hℓL : ℓ ≤ L) (r : List Bool) :
    ∀ (rem idx : ℕ) (acc : List (Option Bool)) (S : Fin 28 → List (Option Bool)),
      S iMCnt = unary rem → S iEll = unary ℓ →
      S iRCur = (r.drop (idx * ℓ)).map some → S iAcc = acc →
      S iBlk = [] → S iFOut = [] → S iT1 = [] → S iT2 = [] →
      SExecLe f₁ (fun m => T₁P.eval m) f₂ T₂ (.whileNE iMCnt invBlockStep) S
        (Function.update
          (Function.update (Function.update S iMCnt []) iRCur ((r.drop ((idx + rem) * ℓ)).map some))
          iAcc ((((List.range rem).flatMap (fun m => encBits (f₁ (block ℓ (idx + m) r)))).map some).reverse ++ acc))
        (rem * (20 * L + 8 * O₁.eval L + T₁P.eval L + 15) + 1)
  | 0, idx, acc, S, hM, _, hR, hAcc, _, _, _, _ =>
      ((SExecLe.while_nil hM).congr (by
        funext i
        by_cases hi1 : i = iAcc
        · subst hi1; simp [hAcc]
        · by_cases hi2 : i = iRCur
          · subst hi2; simp [Fin.ext_iff, hR]
          · by_cases hi3 : i = iMCnt
            · subst hi3; simp [Fin.ext_iff, hM]
            · simp [Function.update, hi1, hi2, hi3])).mono (by simp)
  | rem + 1, idx, acc, S, hM, hEll, hR, hAcc, hBlk, hFOut, h1, h2 => by
      have hp1 : SExecLe f₁ (fun m => T₁P.eval m) f₂ T₂ (.pop iMCnt) S
          (Function.update S iMCnt (unary rem)) 1 := by
        simpa [hM, unary_succ] using
          SExecLe.pop (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂) iMCnt S
      let S1 := Function.update S iMCnt (unary rem)
      have hp2 := pTakeMove_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂)
        (cnt := iEll) (src := iRCur) (dst := iBlk) (tC := iT1) (tS := iT2)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        S1 (by simp [S1, Fin.ext_iff, h1]) (by simp [S1, Fin.ext_iff, h2])
      have hS1Ell : S1 iEll = unary ℓ := by simp [S1, Fin.ext_iff, hEll]
      have hS1R : S1 iRCur = (r.drop (idx * ℓ)).map some := by simp [S1, Fin.ext_iff, hR]
      have hS1Blk : S1 iBlk = [] := by simp [S1, Fin.ext_iff, hBlk]
      have hdrop : ((r.drop (idx * ℓ)).map some).drop ℓ = (r.drop ((idx + 1) * ℓ)).map some := by
        rw [← List.map_drop, List.drop_drop, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have htake : ((r.drop (idx * ℓ)).map some).take ℓ = (block ℓ idx r).map some := by
        rw [← List.map_take]; rfl
      rw [hS1Ell, hS1R, hS1Blk, unary_length, hdrop, htake, List.append_nil] at hp2
      let S2 := Function.update (Function.update S1 iRCur ((r.drop ((idx + 1) * ℓ)).map some))
        iBlk ((block ℓ idx r).map some)
      have hp3 := SExecLe.call1 (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂)
        (inK := iBlk) (outK := iFOut) (S := S2) (block ℓ idx r) (by simp [S2])
      have hS2FOut : Function.update S2 iBlk [] iFOut = [] := by simp [S2, S1, Fin.ext_iff, hFOut]
      rw [hS2FOut, List.append_nil] at hp3
      let S3 := Function.update (Function.update S2 iBlk []) iFOut ((f₁ (block ℓ idx r)).map some)
      have hp4 := pStreamEncBits_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂)
        (src := iFOut) (acc := iAcc) (by decide) (f₁ (block ℓ idx r)) S3 (by simp [S3])
      let S4 := Function.update (Function.update S3 iFOut []) iAcc
        (((encBits (f₁ (block ℓ idx r))).map some).reverse ++ acc)
      have hS3Acc : S3 iAcc = acc := by simp [S3, S2, S1, Fin.ext_iff, hAcc]
      have hp4' : SExecLe f₁ (fun m => T₁P.eval m) f₂ T₂ (pStreamEncBits iFOut iAcc) S3 S4
          (5 * (f₁ (block ℓ idx r)).length + 3) := by
        simpa [S4, encBits, hS3Acc] using hp4
      have hbody := SExecLe.seq hp1 (SExecLe.seq hp2 (SExecLe.seq hp3 hp4'))
      have hrest := invBlockLoop_spec (T₁P := T₁P) (f₂ := f₂) (T₂ := T₂) hO₁ ℓ L hℓL r rem (idx + 1)
        (((encBits (f₁ (block ℓ idx r))).map some).reverse ++ acc) S4
        (by simp [S4, S3, S2, S1, Fin.ext_iff])
        (by simp [S4, S3, S2, S1, Fin.ext_iff, hEll])
        (by simp [S4, S3, S2, Fin.ext_iff]) (by simp [S4])
        (by simp [S4, S3, Fin.ext_iff]) (by simp [S4, Fin.ext_iff])
        (by simp [S4, S3, S2, S1, Fin.ext_iff, h1])
        (by simp [S4, S3, S2, S1, Fin.ext_iff, h2])
      have hupd :
          Function.update
            (Function.update (Function.update S4 iMCnt []) iRCur ((r.drop ((idx + 1 + rem) * ℓ)).map some))
            iAcc ((((List.range rem).flatMap (fun m => encBits (f₁ (block ℓ (idx + 1 + m) r)))).map some).reverse ++
              (((encBits (f₁ (block ℓ idx r))).map some).reverse ++ acc)) =
          Function.update
            (Function.update (Function.update S iMCnt []) iRCur ((r.drop ((idx + (rem + 1)) * ℓ)).map some))
            iAcc ((((List.range (rem + 1)).flatMap (fun m => encBits (f₁ (block ℓ (idx + m) r)))).map some).reverse ++ acc) := by
        funext i
        by_cases hi1 : i = iAcc
        · subst hi1
          have hrange :
              (List.range (rem + 1)).flatMap (fun m => encBits (f₁ (block ℓ (idx + m) r))) =
              encBits (f₁ (block ℓ idx r)) ++
                (List.range rem).flatMap (fun m => encBits (f₁ (block ℓ (idx + 1 + m) r))) := by
            rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
            simp only [Nat.add_zero]
            congr 1
            apply List.flatMap_congr
            intro m _
            have : idx + (m + 1) = idx + 1 + m := by omega
            rw [this]
          simp [Function.update, hrange, List.map_append, List.reverse_append, List.append_assoc]
        · by_cases hi2 : i = iRCur
          · subst hi2
            have : idx + 1 + rem = idx + (rem + 1) := by omega
            simp [Function.update, hi1, this]
          · by_cases hi3 : i = iMCnt
            · subst hi3; simp [Function.update, hi1, hi2]
            · by_cases hi4 : i = iFOut
              · subst hi4; simp [S4, Fin.ext_iff, hFOut]
              · by_cases hi5 : i = iBlk
                · subst hi5; simp [S4, S3, Fin.ext_iff, hBlk]
                · simp [S4, S3, S2, S1, Function.update, hi1, hi2, hi3, hi4, hi5]
      have hblen : (block ℓ idx r).length ≤ L := le_trans (by simp [block]) hℓL
      have hf_len : (f₁ (block ℓ idx r)).length ≤ O₁.eval L :=
        le_trans (hO₁ _) (poly_eval_mono O₁ hblen)
      have hT_le : T₁P.eval (block ℓ idx r).length ≤ T₁P.eval L := poly_eval_mono T₁P hblen
      have hstep_mul :
          (rem + 1) * (20 * L + 8 * O₁.eval L + T₁P.eval L + 15) =
          (20 * L + 8 * O₁.eval L + T₁P.eval L + 15) + rem * (20 * L + 8 * O₁.eval L + T₁P.eval L + 15) := by ring
      exact ((SExecLe.while_cons hM hbody hrest).congr hupd).mono (by omega)

def invDropBlocks : SProg 28 :=
  .whileNE iMCnt (.seq (.pop iMCnt) (pDrop iEll iAOut iT1))

lemma invDropBlocks_spec {f₁ : List Bool → List Bool} {T₁ : ℕ → ℕ}
    {f₂ : ℕ × List Bool × List Bool → List Bool} {T₂ : ℕ → ℕ}
    (ℓ : ℕ) (u : List Bool) :
    ∀ (rem idx : ℕ) (S : Fin 28 → List (Option Bool)),
      S iMCnt = unary rem → S iEll = unary ℓ →
      S iAOut = (u.drop (idx * ℓ)).map some → S iT1 = [] →
      SExecLe f₁ T₁ f₂ T₂ invDropBlocks S
        (Function.update (Function.update S iMCnt []) iAOut ((u.drop ((idx + rem) * ℓ)).map some))
        (rem * (10 * ℓ + 4) + 1)
  | 0, idx, S, hM, _, hA, _ =>
      ((SExecLe.while_nil hM).congr (by
        funext i
        by_cases hi1 : i = iAOut
        · subst hi1; simp [hA]
        · by_cases hi2 : i = iMCnt
          · subst hi2; simp [Fin.ext_iff, hM]
          · simp [Function.update, hi1, hi2])).mono (by simp)
  | rem + 1, idx, S, hM, hEll, hA, h1 => by
      have hp1 : SExecLe f₁ T₁ f₂ T₂ (.pop iMCnt) S (Function.update S iMCnt (unary rem)) 1 := by
        simpa [hM, unary_succ] using SExecLe.pop (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) iMCnt S
      let S1 := Function.update S iMCnt (unary rem)
      have hp2 := pDrop_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂)
        (cnt := iEll) (src := iAOut) (tC := iT1) (by decide) (by decide) (by decide) S1
        (by simp [S1, Fin.ext_iff, h1])
      have hS1Ell : S1 iEll = unary ℓ := by simp [S1, Fin.ext_iff, hEll]
      have hS1A : S1 iAOut = (u.drop (idx * ℓ)).map some := by simp [S1, Fin.ext_iff, hA]
      have hdrop : ((u.drop (idx * ℓ)).map some).drop ℓ = (u.drop ((idx + 1) * ℓ)).map some := by
        rw [← List.map_drop, List.drop_drop, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hS1Ell, hS1A, unary_length, hdrop] at hp2
      let S2 := Function.update S1 iAOut ((u.drop ((idx + 1) * ℓ)).map some)
      have hrest := invDropBlocks_spec (f₁ := f₁) (T₁ := T₁) (f₂ := f₂) (T₂ := T₂) ℓ u rem (idx + 1) S2
        (by simp [S2, S1, Fin.ext_iff]) (by simp [S2, S1, Fin.ext_iff, hEll])
        (by simp [S2]) (by simp [S2, S1, Fin.ext_iff, h1])
      have hupd :
          Function.update (Function.update S2 iMCnt []) iAOut ((u.drop ((idx + 1 + rem) * ℓ)).map some) =
          Function.update (Function.update S iMCnt []) iAOut ((u.drop ((idx + (rem + 1)) * ℓ)).map some) := by
        funext i
        by_cases hi1 : i = iAOut
        · subst hi1
          have : idx + 1 + rem = idx + (rem + 1) := by omega
          simp [Function.update, this]
        · by_cases hi2 : i = iMCnt
          · subst hi2; simp [Function.update, hi1]
          · simp [S2, S1, Function.update, hi1, hi2]
      have hmul : (rem + 1) * (10 * ℓ + 4) = (10 * ℓ + 4) + rem * (10 * ℓ + 4) := by ring
      exact ((SExecLe.while_cons hM (SExecLe.seq hp1 hp2) hrest).congr hupd).mono (by omega)

lemma trialQuery_blocks_split (f₁ : List Bool → List Bool) (ℓ t j jRem : ℕ)
    (ht : j + 1 + jRem = t) (y rCur : List Bool) :
    (List.range t).flatMap (fun m => encBits (if m = j then y else f₁ (block ℓ m rCur))) =
      (List.range j).flatMap (fun m => encBits (f₁ (block ℓ m rCur))) ++
        encBits y ++
        (List.range jRem).flatMap (fun m => encBits (f₁ (block ℓ (j + 1 + m) rCur))) := by
  subst ht
  rw [List.range_add, List.flatMap_append, List.range_succ, List.flatMap_append,
    List.flatMap_singleton, if_pos rfl]
  congr 1
  · congr 1
    apply List.flatMap_congr
    intro m hm
    have hne : m ≠ j := by have := List.mem_range.mp hm; omega
    simp [hne]
  · rw [List.flatMap_map]
    apply List.flatMap_congr
    intro m _
    have hne : j + 1 + m ≠ j := by omega
    simp [hne]

lemma encTuple_trial_length_le {f₁ : List Bool → List Bool} {O₁ : Polynomial ℕ}
    (hO₁ : ∀ s : List Bool, (f₁ s).length ≤ O₁.eval s.length)
    {ℓ t n d cA j L tB nB cAB : ℕ} {y rCur : List Bool}
    (hℓL : ℓ ≤ L) (hyL : y.length ≤ L) (htB : t ≤ tB) (hnB : n ≤ nB) (hdB : d ≤ nB) (hcAB : cA ≤ cAB) :
    (encTuple (n, trialQuery f₁ ℓ t n d j y rCur, (rCur.drop (t * ℓ + d)).take cA)).length ≤
      3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3 := by
  have henc_len : ∀ s : List Bool, (encBits s).length = 2 * s.length + 2 := by
    intro s; simp [encBits, List.length_flatMap]; ring
  have hflat :
      ((List.range t).flatMap (fun m => encBits (if m = j then y else f₁ (block ℓ m rCur)))).length ≤
        t * (2 * O₁.eval L + 2 * L + 2) := by
    rw [List.length_flatMap]
    have hmap : ∀ m ∈ List.range t,
        (encBits (if m = j then y else f₁ (block ℓ m rCur))).length ≤ 2 * O₁.eval L + 2 * L + 2 := by
      intro m _
      rw [henc_len]
      split_ifs
      · omega
      · have hbl : (block ℓ m rCur).length ≤ L := le_trans (by simp [block]) hℓL
        have hfl : (f₁ (block ℓ m rCur)).length ≤ O₁.eval L := le_trans (hO₁ _) (poly_eval_mono O₁ hbl)
        omega
    calc ((List.range t).map (fun m => (encBits (if m = j then y else f₁ (block ℓ m rCur))).length)).sum
        ≤ ((List.range t).map (fun _ => 2 * O₁.eval L + 2 * L + 2)).sum := by
          apply List.sum_le_sum; intro m hm; exact hmap m hm
      _ = t * (2 * O₁.eval L + 2 * L + 2) := by simp
  have hmul : t * (2 * O₁.eval L + 2 * L + 2) ≤ tB * (2 * O₁.eval L + 2 * L + 2) :=
    Nat.mul_le_mul_right _ htB
  have htake_d : ((rCur.drop (t * ℓ)).take d).length ≤ d := by simp
  have htake_cA : ((rCur.drop (t * ℓ + d)).take cA).length ≤ cA := by simp
  simp only [encTuple, trialQuery, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, List.length_map]
  omega

def invBuildQuery : SProg 28 :=
  .seq (pCopy iN iAcc iT1)
    (.seq (.push iAcc none)
      (.seq (pCopy iN iAcc iT1)
        (.seq (.push iAcc (some false))
          (.seq (pCopy iJ iMCnt iT1)
            (.seq (.whileNE iMCnt invBlockStep)
              (.seq (pDrop iEll iRCur iT1)
                (.seq (pCopy iY iFOut iT1)
                  (.seq (pStreamEncBits iFOut iAcc)
                    (.seq (pCopy iJRem iMCnt iT1)
                      (.seq (.whileNE iMCnt invBlockStep)
                        (.seq (pTakeRevMove iD iRCur iAcc iT1)
                          (.seq (.push iAcc none)
                            (.seq (pTakeRevMove iCA iRCur iAcc iT1)
                              (pRevMove iAcc iAIn))))))))))))))

def invBuildBound (L tB nB cAB blkB encB : ℕ) : ℕ :=
  30 * nB + 12 * cAB + 18 * tB + 24 * L + tB * blkB + 4 * encB + 40

lemma invBuildQuery_spec {f₁ : List Bool → List Bool} {T₁P O₁ : Polynomial ℕ}
    {f₂ : ℕ × List Bool × List Bool → List Bool} {T₂ : ℕ → ℕ}
    (hO₁ : ∀ s : List Bool, (f₁ s).length ≤ O₁.eval s.length)
    {ℓ t n d cA j jRem L tB nB cAB : ℕ} {y rCur : List Bool}
    (ht : j + 1 + jRem = t)
    (hℓL : ℓ ≤ L) (hyL : y.length ≤ L) (htB : t ≤ tB) (hnB : n ≤ nB) (hdB : d ≤ nB) (hcAB : cA ≤ cAB)
    (S : Fin 28 → List (Option Bool))
    (hEll : S iEll = unary ℓ) (hY : S iY = y.map some) (hN : S iN = unary n)
    (hD : S iD = unary d) (hCA : S iCA = unary cA) (hJ : S iJ = unary j) (hJRem : S iJRem = unary jRem)
    (hRCur : S iRCur = rCur.map some)
    (hMCnt : S iMCnt = []) (hAcc : S iAcc = []) (hAIn : S iAIn = [])
    (hBlk : S iBlk = []) (hFOut : S iFOut = []) (h1 : S iT1 = []) (h2 : S iT2 = []) :
    SExecLe f₁ (fun m => T₁P.eval m) f₂ T₂ invBuildQuery S
      (Function.update (Function.update S iRCur ((rCur.drop (t * ℓ + d + cA)).map some))
        iAIn (encTuple (n, trialQuery f₁ ℓ t n d j y rCur, (rCur.drop (t * ℓ + d)).take cA)))
      (invBuildBound L tB nB cAB
        (20 * L + 8 * O₁.eval L + T₁P.eval L + 15)
        (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3)) := by
  let blkB := 20 * L + 8 * O₁.eval L + T₁P.eval L + 15
  let encB := 3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3
  -- 1. pCopy iN iAcc iT1
  have h01 := pCopy_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂)
    (src := iN) (dst := iAcc) (tmp := iT1) (by decide) (by decide) (by decide) S h1
  rw [hN, hAcc, List.append_nil, unary_length] at h01
  let S1 := Function.update S iAcc (unary n)
  -- 2. push iAcc none
  have h02 : SExecLe f₁ (fun m => T₁P.eval m) f₂ T₂ (.push iAcc none) S1
      (Function.update S1 iAcc (none :: unary n)) 1 := by
    simpa [S1] using SExecLe.push (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂) iAcc none S1
  let S2 := Function.update S1 iAcc (none :: unary n)
  -- 3. pCopy iN iAcc iT1
  have h03 := pCopy_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂)
    (src := iN) (dst := iAcc) (tmp := iT1) (by decide) (by decide) (by decide) S2
    (by simp [S2, S1, Fin.ext_iff, h1])
  have hS2N : S2 iN = unary n := by simp [S2, S1, Fin.ext_iff, hN]
  have hS2Acc : S2 iAcc = none :: unary n := by simp [S2]
  rw [hS2N, hS2Acc, unary_length] at h03
  let S3 := Function.update S2 iAcc (unary n ++ none :: unary n)
  -- 4. push iAcc (some false)
  have h04 : SExecLe f₁ (fun m => T₁P.eval m) f₂ T₂ (.push iAcc (some false)) S3
      (Function.update S3 iAcc (some false :: (unary n ++ none :: unary n))) 1 := by
    simpa [S3] using
      SExecLe.push (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂) iAcc (some false) S3
  let acc0 := some false :: (unary n ++ none :: unary n)
  let S4 := Function.update S3 iAcc acc0
  -- 5. pCopy iJ iMCnt iT1
  have h05 := pCopy_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂)
    (src := iJ) (dst := iMCnt) (tmp := iT1) (by decide) (by decide) (by decide) S4
    (by simp [S4, S3, S2, S1, Fin.ext_iff, h1])
  have hS4J : S4 iJ = unary j := by simp [S4, S3, S2, S1, Fin.ext_iff, hJ]
  have hS4M : S4 iMCnt = [] := by simp [S4, S3, S2, S1, Fin.ext_iff, hMCnt]
  rw [hS4J, hS4M, List.append_nil, unary_length] at h05
  let S5 := Function.update S4 iMCnt (unary j)
  -- 6. invBlockLoop (0 .. j - 1)
  have h06 := invBlockLoop_spec (f₁ := f₁) (T₁P := T₁P) (O₁ := O₁) (f₂ := f₂) (T₂ := T₂)
    hO₁ ℓ L hℓL rCur j 0 acc0 S5
    (by simp [S5]) (by simp [S5, S4, S3, S2, S1, Fin.ext_iff, hEll])
    (by simp [S5, S4, S3, S2, S1, Fin.ext_iff, hRCur]) (by simp [S5, S4, Fin.ext_iff])
    (by simp [S5, S4, S3, S2, S1, Fin.ext_iff, hBlk]) (by simp [S5, S4, S3, S2, S1, Fin.ext_iff, hFOut])
    (by simp [S5, S4, S3, S2, S1, Fin.ext_iff, h1]) (by simp [S5, S4, S3, S2, S1, Fin.ext_iff, h2])
  let acc1 := (((List.range j).flatMap (fun m => encBits (f₁ (block ℓ m rCur)))).map some).reverse ++ acc0
  let S6 := Function.update
    (Function.update (Function.update S5 iMCnt []) iRCur ((rCur.drop (j * ℓ)).map some)) iAcc acc1
  have h06' : SExecLe f₁ (fun m => T₁P.eval m) f₂ T₂ (.whileNE iMCnt invBlockStep) S5 S6 (j * blkB + 1) :=
    h06.congr (by simp only [S6, acc1, Nat.zero_add])
  -- 7. pDrop iEll iRCur iT1
  have h07 := pDrop_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂)
    (cnt := iEll) (src := iRCur) (tC := iT1) (by decide) (by decide) (by decide) S6
    (by simp [S6, S5, S4, S3, S2, S1, Fin.ext_iff, h1])
  have hS6Ell : S6 iEll = unary ℓ := by simp [S6, S5, S4, S3, S2, S1, Fin.ext_iff, hEll]
  have hS6R : S6 iRCur = (rCur.drop (j * ℓ)).map some := by simp [S6, Fin.ext_iff]
  have hdrop1 : ((rCur.drop (j * ℓ)).map some).drop ℓ = (rCur.drop ((j + 1) * ℓ)).map some := by
    rw [← List.map_drop, List.drop_drop, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [hS6Ell, hS6R, unary_length, hdrop1] at h07
  let S7 := Function.update S6 iRCur ((rCur.drop ((j + 1) * ℓ)).map some)
  -- 8. pCopy iY iFOut iT1
  have h08 := pCopy_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂)
    (src := iY) (dst := iFOut) (tmp := iT1) (by decide) (by decide) (by decide) S7
    (by simp [S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, h1])
  have hS7Y : S7 iY = y.map some := by simp [S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hY]
  have hS7FOut : S7 iFOut = [] := by simp [S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hFOut]
  rw [hS7Y, hS7FOut, List.append_nil, List.length_map] at h08
  let S8 := Function.update S7 iFOut (y.map some)
  -- 9. pStreamEncBits iFOut iAcc
  have h09 := pStreamEncBits_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂)
    (src := iFOut) (acc := iAcc) (by decide) y S8 (by simp [S8])
  let acc2 := ((encBits y).map some).reverse ++ acc1
  let S9 := Function.update (Function.update S8 iFOut []) iAcc acc2
  have hS8Acc : S8 iAcc = acc1 := by simp [S8, S7, S6, Fin.ext_iff]
  have h09' : SExecLe f₁ (fun m => T₁P.eval m) f₂ T₂ (pStreamEncBits iFOut iAcc) S8 S9 (5 * y.length + 3) := by
    simpa [S9, acc2, encBits, hS8Acc] using h09
  -- 10. pCopy iJRem iMCnt iT1
  have h10 := pCopy_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂)
    (src := iJRem) (dst := iMCnt) (tmp := iT1) (by decide) (by decide) (by decide) S9
    (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, h1])
  have hS9JRem : S9 iJRem = unary jRem := by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hJRem]
  have hS9M : S9 iMCnt = [] := by simp [S9, S8, S7, S6, Fin.ext_iff]
  rw [hS9JRem, hS9M, List.append_nil, unary_length] at h10
  let S10 := Function.update S9 iMCnt (unary jRem)
  -- 11. invBlockLoop (j + 1 .. t - 1)
  have h11 := invBlockLoop_spec (f₁ := f₁) (T₁P := T₁P) (O₁ := O₁) (f₂ := f₂) (T₂ := T₂)
    hO₁ ℓ L hℓL rCur jRem (j + 1) acc2 S10
    (by simp [S10]) (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hEll])
    (by simp [S10, S9, S8, S7, Fin.ext_iff]) (by simp [S10, S9, Fin.ext_iff])
    (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hBlk])
    (by simp [S10, S9, Fin.ext_iff])
    (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, h1])
    (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, h2])
  let acc3 := (((List.range jRem).flatMap (fun m => encBits (f₁ (block ℓ (j + 1 + m) rCur)))).map some).reverse ++ acc2
  let S11 := Function.update
    (Function.update (Function.update S10 iMCnt []) iRCur ((rCur.drop (t * ℓ)).map some)) iAcc acc3
  have h11' : SExecLe f₁ (fun m => T₁P.eval m) f₂ T₂ (.whileNE iMCnt invBlockStep) S10 S11 (jRem * blkB + 1) :=
    h11.congr (by simp only [S11, acc3, ht])
  -- 12. pTakeRevMove iD iRCur iAcc iT1
  have h12 := pTakeRevMove_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂)
    (cnt := iD) (src := iRCur) (acc := iAcc) (tC := iT1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) S11
    (by simp [S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, h1])
  have hS11D : S11 iD = unary d := by simp [S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hD]
  have hS11R : S11 iRCur = (rCur.drop (t * ℓ)).map some := by simp [S11, Fin.ext_iff]
  have hS11Acc : S11 iAcc = acc3 := by simp [S11]
  have hdrop2 : ((rCur.drop (t * ℓ)).map some).drop d = (rCur.drop (t * ℓ + d)).map some := by
    rw [← List.map_drop, List.drop_drop, Nat.add_comm]
  have htake2 : ((rCur.drop (t * ℓ)).map some).take d = ((rCur.drop (t * ℓ)).take d).map some := by
    rw [← List.map_take]
  rw [hS11D, hS11R, hS11Acc, unary_length, hdrop2, htake2] at h12
  let acc4 := (((rCur.drop (t * ℓ)).take d).map some).reverse ++ acc3
  let S12 := Function.update (Function.update S11 iRCur ((rCur.drop (t * ℓ + d)).map some)) iAcc acc4
  -- 13. push iAcc none
  have h13 : SExecLe f₁ (fun m => T₁P.eval m) f₂ T₂ (.push iAcc none) S12
      (Function.update S12 iAcc (none :: acc4)) 1 := by
    simpa [S12] using SExecLe.push (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂) iAcc none S12
  let S13 := Function.update S12 iAcc (none :: acc4)
  -- 14. pTakeRevMove iCA iRCur iAcc iT1
  have h14 := pTakeRevMove_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂)
    (cnt := iCA) (src := iRCur) (acc := iAcc) (tC := iT1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) S13
    (by simp [S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, h1])
  have hS13CA : S13 iCA = unary cA := by
    simp [S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hCA]
  have hS13R : S13 iRCur = (rCur.drop (t * ℓ + d)).map some := by simp [S13, S12, Fin.ext_iff]
  have hS13Acc : S13 iAcc = none :: acc4 := by simp [S13]
  have hdrop3 : ((rCur.drop (t * ℓ + d)).map some).drop cA = (rCur.drop (t * ℓ + d + cA)).map some := by
    rw [← List.map_drop, List.drop_drop, Nat.add_comm]
  have htake3 : ((rCur.drop (t * ℓ + d)).map some).take cA = ((rCur.drop (t * ℓ + d)).take cA).map some := by
    rw [← List.map_take]
  rw [hS13CA, hS13R, hS13Acc, unary_length, hdrop3, htake3] at h14
  let encVal := encTuple (n, trialQuery f₁ ℓ t n d j y rCur, (rCur.drop (t * ℓ + d)).take cA)
  have henc_rev :
      (((rCur.drop (t * ℓ + d)).take cA).map some).reverse ++ (none :: acc4) = encVal.reverse := by
    have hsplit := trialQuery_blocks_split f₁ ℓ t j jRem ht y rCur
    have hrep : (List.replicate n (some true)).reverse = unary n := by
      rw [← unary_reverse]
    have hrep2 : ((List.replicate n true).map some).reverse = unary n := by
      rw [List.map_replicate, ← unary_reverse]
    simp only [encVal, encTuple, trialQuery, hsplit, acc4, acc3, acc2, acc1, acc0,
      List.map_append, List.reverse_append, List.append_assoc, List.reverse_cons,
      List.nil_append, List.map_cons, List.cons_append, hrep, hrep2]
  let S14 := Function.update (Function.update S13 iRCur ((rCur.drop (t * ℓ + d + cA)).map some))
    iAcc encVal.reverse
  have h14' : SExecLe f₁ (fun m => T₁P.eval m) f₂ T₂ (pTakeRevMove iCA iRCur iAcc iT1) S13 S14 (12 * cA + 2) :=
    h14.congr (by simp only [S14, henc_rev])
  -- 15. pRevMove iAcc iAIn
  have h15 := pRevMove_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := T₂)
    (src := iAcc) (dst := iAIn) (by decide) encVal.reverse S14 (by simp [S14])
  have hS14AIn : S14 iAIn = [] := by
    simp [S14, S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hAIn]
  have hupd :
      Function.update (Function.update S14 iAcc []) iAIn (encVal.reverse.reverse ++ S14 iAIn) =
      Function.update (Function.update S iRCur ((rCur.drop (t * ℓ + d + cA)).map some)) iAIn encVal := by
    funext i
    by_cases hi1 : i = iAIn
    · subst hi1; simp [hS14AIn]
    · by_cases hi2 : i = iRCur
      · subst hi2; simp [S14, Fin.ext_iff, hi1]
      · by_cases hi3 : i = iAcc
        · subst hi3; simp [Fin.ext_iff, hi1, hAcc]
        · by_cases hi4 : i = iMCnt
          · subst hi4; simp [S14, S13, S12, S11, Fin.ext_iff, hi1, hi3, hMCnt]
          · by_cases hi5 : i = iFOut
            · subst hi5; simp [S14, S13, S12, S11, S10, S9, Fin.ext_iff, hi1, hi3, hFOut]
            · simp [S14, S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1,
                Function.update, hi1, hi2, hi3, hi4, hi5]
  have hall := SExecLe.seq h01 (SExecLe.seq h02 (SExecLe.seq h03 (SExecLe.seq h04
    (SExecLe.seq h05 (SExecLe.seq h06' (SExecLe.seq h07 (SExecLe.seq h08
      (SExecLe.seq h09' (SExecLe.seq h10 (SExecLe.seq h11' (SExecLe.seq h12
        (SExecLe.seq h13 (SExecLe.seq h14' h15)))))))))))))
  have henc_le : encVal.length ≤ encB :=
    encTuple_trial_length_le hO₁ hℓL hyL htB hnB hdB hcAB
  have hjj : j + jRem ≤ tB := by omega
  have hmul_jj : j * blkB + jRem * blkB ≤ tB * blkB := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right blkB hjj
  exact (hall.congr hupd).mono (by
    simp only [invBuildBound, List.length_reverse]
    dsimp only [blkB, encB] at henc_le hmul_jj ⊢
    omega)

def invEvalAndUpdate : SProg 28 :=
  .seq (.call2 iAIn iAOut)
    (.seq (pCopy iJ iMCnt iT1)
      (.seq invDropBlocks
        (.seq (pTakeMove iEll iAOut iCand iT1 iT2)
          (.seq (pClear iAOut)
            (.seq (pCopy iCand iBlk iT1)
              (.seq (.call1 iBlk iFOut)
                (.seq (pEqList iFOut iY iFlag iT1 iT2)
                  (.seq (pClear iFOut)
                    (.seq
                      (.branch iFlag (pClear iCand) .nop .nop
                        (.seq (pClear iBest) (.seq (pRevMove iCand iT1) (pRevMove iT1 iBest))))
                      (pClear iFlag))))))))))

def invEvalBound (L tB encB O₁L T₁L O₂E T₂E : ℕ) : ℕ :=
  2 * encB + 4 * O₂E + T₂E + 9 * tB + tB * (10 * L + 4) + 57 * L + 24 * O₁L + T₁L + 50

lemma invEvalAndUpdate_spec {f₁ : List Bool → List Bool} {T₁P O₁ : Polynomial ℕ}
    {f₂ : ℕ × List Bool × List Bool → List Bool} {T₂P O₂ : Polynomial ℕ}
    (hO₁ : ∀ s : List Bool, (f₁ s).length ≤ O₁.eval s.length)
    (hO₂ : ∀ a : ℕ × List Bool × List Bool, (f₂ a).length ≤ O₂.eval (encTuple a).length)
    {ℓ j L tB encB : ℕ} {y best : List Bool} {a : ℕ × List Bool × List Bool}
    (hℓL : ℓ ≤ L) (hyL : y.length ≤ L) (hjB : j ≤ tB) (hbest : best.length ≤ ℓ)
    (henc : (encTuple a).length ≤ encB)
    (S : Fin 28 → List (Option Bool))
    (hAIn : S iAIn = encTuple a) (hEll : S iEll = unary ℓ) (hY : S iY = y.map some)
    (hJ : S iJ = unary j) (hBest : S iBest = best.map some)
    (hMCnt : S iMCnt = []) (hAOut : S iAOut = []) (hCand : S iCand = [])
    (hFlag : S iFlag = []) (hBlk : S iBlk = []) (hFOut : S iFOut = [])
    (h1 : S iT1 = []) (h2 : S iT2 = []) :
    SExecLe f₁ (fun m => T₁P.eval m) f₂ (fun m => T₂P.eval m) invEvalAndUpdate S
      (Function.update (Function.update S iAIn []) iBest
        ((if f₁ (block ℓ j (f₂ a)) == y then block ℓ j (f₂ a) else best).map some))
      (invEvalBound L tB encB (O₁.eval L) (T₁P.eval L) (O₂.eval encB) (T₂P.eval encB)) := by
  let u := f₂ a
  let cand := block ℓ j u
  -- 1. call2 iAIn iAOut
  have h01 := SExecLe.call2 (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
    (f₂ := f₂) (T₂ := fun m => T₂P.eval m) (inK := iAIn) (outK := iAOut) (S := S) a hAIn
  have hSAOut : Function.update S iAIn [] iAOut = [] := by simp [Fin.ext_iff, hAOut]
  rw [hSAOut, List.append_nil] at h01
  let S1 := Function.update (Function.update S iAIn []) iAOut (u.map some)
  -- 2. pCopy iJ iMCnt iT1
  have h02 := pCopy_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
    (f₂ := f₂) (T₂ := fun m => T₂P.eval m) (src := iJ) (dst := iMCnt) (tmp := iT1)
    (by decide) (by decide) (by decide) S1 (by simp [S1, Fin.ext_iff, h1])
  have hS1J : S1 iJ = unary j := by simp [S1, Fin.ext_iff, hJ]
  have hS1M : S1 iMCnt = [] := by simp [S1, Fin.ext_iff, hMCnt]
  rw [hS1J, hS1M, List.append_nil, unary_length] at h02
  let S2 := Function.update S1 iMCnt (unary j)
  -- 3. invDropBlocks
  have h03 := invDropBlocks_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
    (f₂ := f₂) (T₂ := fun m => T₂P.eval m) ℓ u j 0 S2
    (by simp [S2]) (by simp [S2, S1, Fin.ext_iff, hEll])
    (by simp [S2, S1, Fin.ext_iff]) (by simp [S2, S1, Fin.ext_iff, h1])
  let S3 := Function.update (Function.update S2 iMCnt []) iAOut ((u.drop (j * ℓ)).map some)
  have h03' : SExecLe f₁ (fun m => T₁P.eval m) f₂ (fun m => T₂P.eval m) invDropBlocks S2 S3
      (j * (10 * ℓ + 4) + 1) := h03.congr (by simp only [S3, Nat.zero_add])
  -- 4. pTakeMove iEll iAOut iCand iT1 iT2
  have h04 := pTakeMove_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
    (f₂ := f₂) (T₂ := fun m => T₂P.eval m)
    (cnt := iEll) (src := iAOut) (dst := iCand) (tC := iT1) (tS := iT2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    S3 (by simp [S3, S2, S1, Fin.ext_iff, h1]) (by simp [S3, S2, S1, Fin.ext_iff, h2])
  have hS3Ell : S3 iEll = unary ℓ := by simp [S3, S2, S1, Fin.ext_iff, hEll]
  have hS3A : S3 iAOut = (u.drop (j * ℓ)).map some := by simp [S3]
  have hS3Cand : S3 iCand = [] := by simp [S3, S2, S1, Fin.ext_iff, hCand]
  have htakeC : ((u.drop (j * ℓ)).map some).take ℓ = cand.map some := by
    rw [← List.map_take]; rfl
  rw [hS3Ell, hS3A, hS3Cand, unary_length, htakeC, List.append_nil] at h04
  let S4 := Function.update (Function.update S3 iAOut (((u.drop (j * ℓ)).map some).drop ℓ))
    iCand (cand.map some)
  -- 5. pClear iAOut
  have h05 := pClear_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
    (f₂ := f₂) (T₂ := fun m => T₂P.eval m) iAOut (((u.drop (j * ℓ)).map some).drop ℓ) S4
    (by simp [S4, Fin.ext_iff])
  let S5 := Function.update S4 iAOut []
  -- 6. pCopy iCand iBlk iT1
  have h06 := pCopy_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
    (f₂ := f₂) (T₂ := fun m => T₂P.eval m) (src := iCand) (dst := iBlk) (tmp := iT1)
    (by decide) (by decide) (by decide) S5 (by simp [S5, S4, S3, S2, S1, Fin.ext_iff, h1])
  have hS5Cand : S5 iCand = cand.map some := by simp [S5, S4, Fin.ext_iff]
  have hS5Blk : S5 iBlk = [] := by simp [S5, S4, S3, S2, S1, Fin.ext_iff, hBlk]
  rw [hS5Cand, hS5Blk, List.append_nil, List.length_map] at h06
  let S6 := Function.update S5 iBlk (cand.map some)
  -- 7. call1 iBlk iFOut
  have h07 := SExecLe.call1 (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
    (f₂ := f₂) (T₂ := fun m => T₂P.eval m) (inK := iBlk) (outK := iFOut) (S := S6) cand
    (by simp [S6])
  have hS6FOut : Function.update S6 iBlk [] iFOut = [] := by
    simp [S6, S5, S4, S3, S2, S1, Fin.ext_iff, hFOut]
  rw [hS6FOut, List.append_nil] at h07
  let S7 := Function.update (Function.update S6 iBlk []) iFOut ((f₁ cand).map some)
  -- 8. pEqList iFOut iY iFlag iT1 iT2
  have h08 := pEqList_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
    (f₂ := f₂) (T₂ := fun m => T₂P.eval m)
    (a := iFOut) (b := iY) (flag := iFlag) (tA := iT1) (tB := iT2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) S7
    (by simp [S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hFlag])
    (by simp [S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, h1])
    (by simp [S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, h2])
  have hS7FOut : S7 iFOut = (f₁ cand).map some := by simp [S7]
  have hS7Y : S7 iY = y.map some := by simp [S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hY]
  have heq_iff : ((f₁ cand).map some = y.map some) ↔ (f₁ cand = y) :=
    (List.map_injective_iff.mpr (Option.some_injective Bool)).eq_iff
  rw [hS7FOut, hS7Y, List.length_map, List.length_map] at h08
  let S8 := Function.update S7 iFlag (if f₁ cand = y then [some true] else [])
  have h08' : SExecLe f₁ (fun m => T₁P.eval m) f₂ (fun m => T₂P.eval m)
      (pEqList iFOut iY iFlag iT1 iT2) S7 S8 (20 * ((f₁ cand).length + y.length) + 10) :=
    h08.congr (by simp only [S8, heq_iff])
  -- 9. pClear iFOut
  have h09 := pClear_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
    (f₂ := f₂) (T₂ := fun m => T₂P.eval m) iFOut ((f₁ cand).map some) S8
    (by simp [S8, S7, Fin.ext_iff])
  let S9 := Function.update S8 iFOut []
  -- 10. branch iFlag
  let best' := if f₁ cand == y then cand else best
  let S10 := Function.update (Function.update S9 iCand []) iBest (best'.map some)
  have hcand_le : cand.length ≤ ℓ := by simp [cand, block]
  have h10 : SExecLe f₁ (fun m => T₁P.eval m) f₂ (fun m => T₂P.eval m)
      (.branch iFlag (pClear iCand) .nop .nop
        (.seq (pClear iBest) (.seq (pRevMove iCand iT1) (pRevMove iT1 iBest)))) S9 S10
      (10 * ℓ + 4) := by
    by_cases hhit : f₁ cand = y
    · have hS9Fl : S9 iFlag = [some true] := by simp [S9, S8, Fin.ext_iff, hhit]
      have hc1 := pClear_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
        (f₂ := f₂) (T₂ := fun m => T₂P.eval m) iBest (best.map some) S9
        (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hBest])
      let Sa := Function.update S9 iBest []
      have hc2 := pRevMove_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
        (f₂ := f₂) (T₂ := fun m => T₂P.eval m) (src := iCand) (dst := iT1) (by decide)
        (cand.map some) Sa (by simp [Sa, S9, S8, S7, S6, S5, S4, Fin.ext_iff])
      have hSaT1 : Sa iT1 = [] := by
        simp [Sa, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, h1]
      rw [hSaT1, List.append_nil, List.length_map] at hc2
      let Sb := Function.update (Function.update Sa iCand []) iT1 (cand.map some).reverse
      have hc3 := pRevMove_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
        (f₂ := f₂) (T₂ := fun m => T₂P.eval m) (src := iT1) (dst := iBest) (by decide)
        (cand.map some).reverse Sb (by simp [Sb])
      have hupdB :
          Function.update (Function.update Sb iT1 []) iBest ((cand.map some).reverse.reverse ++ Sb iBest) = S10 := by
        funext i
        by_cases hi1 : i = iBest
        · subst hi1; simp [S10, Sb, Sa, Fin.ext_iff, best', hhit]
        · by_cases hi2 : i = iCand
          · subst hi2; simp [S10, Sb, Fin.ext_iff, hi1]
          · by_cases hi3 : i = iT1
            · subst hi3; simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hi1, hi2, h1]
            · simp [S10, Sb, Sa, Function.update, hi1, hi2, hi3]
      exact ((SExecLe.branch_true hS9Fl (SExecLe.seq hc1 (SExecLe.seq hc2 hc3))).congr hupdB).mono
        (by simp only [List.length_reverse, List.length_map]; omega)
    · have hS9Fl : S9 iFlag = [] := by simp [S9, S8, Fin.ext_iff, hhit]
      have hc1 := pClear_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
        (f₂ := f₂) (T₂ := fun m => T₂P.eval m) iCand (cand.map some) S9
        (by simp [S9, S8, S7, S6, S5, S4, Fin.ext_iff])
      have hupdB : Function.update S9 iCand [] = S10 := by
        funext i
        by_cases hi1 : i = iBest
        · subst hi1
          have hbeq : (f₁ cand == y) = false := beq_false_of_ne hhit
          simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, best', hbeq, hBest]
        · by_cases hi2 : i = iCand
          · subst hi2; simp [S10, hi1]
          · simp [S10, Function.update, hi1, hi2]
      exact ((SExecLe.branch_nil hS9Fl hc1).congr hupdB).mono (by simp only [List.length_map]; omega)
  -- 11. pClear iFlag
  have h11 := pClear_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
    (f₂ := f₂) (T₂ := fun m => T₂P.eval m) iFlag (if f₁ cand = y then [some true] else []) S10
    (by simp [S10, S9, S8, Fin.ext_iff])
  have hupd :
      Function.update S10 iFlag [] =
      Function.update (Function.update S iAIn []) iBest (best'.map some) := by
    funext i
    by_cases hi1 : i = iBest
    · subst hi1; simp [S10, Fin.ext_iff]
    · by_cases hi2 : i = iAIn
      · subst hi2; simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hi1]
      · by_cases hi3 : i = iFlag
        · subst hi3; simp [hi1, hi2, hFlag]
        · by_cases hi4 : i = iCand
          · subst hi4; simp [S10, hi1, hi2, hi3, hCand]
          · by_cases hi5 : i = iFOut
            · subst hi5; simp [S10, S9, hi1, hi2, hi3, hi4, hFOut]
            · by_cases hi6 : i = iBlk
              · subst hi6; simp [S10, S9, S8, S7, hi1, hi2, hi3, hi4, hi5, hBlk]
              · by_cases hi7 : i = iAOut
                · subst hi7; simp [S10, S9, S8, S7, S6, S5, hi1, hi2, hi3, hi4, hi5, hi6, hAOut]
                · by_cases hi8 : i = iMCnt
                  · subst hi8
                    simp [S10, S9, S8, S7, S6, S5, S4, S3, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hMCnt]
                  · simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Function.update,
                      hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8]
  have hall := SExecLe.seq h01 (SExecLe.seq h02 (SExecLe.seq h03' (SExecLe.seq h04
    (SExecLe.seq h05 (SExecLe.seq h06 (SExecLe.seq h07 (SExecLe.seq h08'
      (SExecLe.seq h09 (SExecLe.seq h10 h11)))))))))
  have hu_le : u.length ≤ O₂.eval encB := le_trans (hO₂ a) (poly_eval_mono O₂ henc)
  have hT2_le : T₂P.eval (encTuple a).length ≤ T₂P.eval encB := poly_eval_mono T₂P henc
  have hcandL : cand.length ≤ L := le_trans hcand_le hℓL
  have hf1_le : (f₁ cand).length ≤ O₁.eval L := le_trans (hO₁ cand) (poly_eval_mono O₁ hcandL)
  have hT1_le : T₁P.eval cand.length ≤ T₁P.eval L := poly_eval_mono T₁P hcandL
  have hdrop_le : (((u.drop (j * ℓ)).map some).drop ℓ).length ≤ u.length := by simp
  have hmul_j : j * (10 * ℓ + 4) ≤ tB * (10 * L + 4) :=
    Nat.mul_le_mul hjB (by omega)
  have hfl_le : (if f₁ cand = y then [some true] else ([] : List (Option Bool))).length ≤ 1 := by
    split_ifs <;> simp
  exact (hall.congr hupd).mono (by
    dsimp only [u, cand] at hu_le hcandL hf1_le hT1_le hdrop_le hfl_le ⊢
    simp only [invEvalBound, List.length_map] at *
    omega)

/-! ### Nested Trial Loops (`invSLoop`, `invJLoop`, `invNLoop`) -/

def invSLoop : SProg 28 :=
  .whileNE iSRem (.seq (.pop iSRem) (.seq invBuildQuery invEvalAndUpdate))

lemma runTrialsS_snd_length_le (f₁ : List Bool → List Bool)
    (f₂ : ℕ × List Bool × List Bool → List Bool) (ℓ t n d cA j : ℕ) (y : List Bool) :
    ∀ s rCur best, best.length ≤ ℓ →
      (runTrialsS f₁ f₂ ℓ t n d cA j y s rCur best).2.length ≤ ℓ
  | 0, _, _, hb => hb
  | s + 1, rCur, best, hb => by
      simp only [runTrialsS]
      apply runTrialsS_snd_length_le
      split_ifs
      · simp [block]
      · exact hb

lemma invSLoop_spec {f₁ : List Bool → List Bool} {T₁P O₁ : Polynomial ℕ}
    {f₂ : ℕ × List Bool × List Bool → List Bool} {T₂P O₂ : Polynomial ℕ}
    (hO₁ : ∀ s : List Bool, (f₁ s).length ≤ O₁.eval s.length)
    (hO₂ : ∀ a : ℕ × List Bool × List Bool, (f₂ a).length ≤ O₂.eval (encTuple a).length)
    {ℓ t n d cA j jRem L tB nB cAB : ℕ} {y : List Bool}
    (ht : j + 1 + jRem = t)
    (hℓL : ℓ ≤ L) (hyL : y.length ≤ L) (htB : t ≤ tB) (hnB : n ≤ nB) (hdB : d ≤ nB) (hcAB : cA ≤ cAB) :
    ∀ (s : ℕ) (rCur best : List Bool) (S : Fin 28 → List (Option Bool)),
      best.length ≤ ℓ →
      S iSRem = unary s → S iEll = unary ℓ → S iY = y.map some → S iN = unary n →
      S iD = unary d → S iCA = unary cA → S iJ = unary j → S iJRem = unary jRem →
      S iRCur = rCur.map some → S iBest = best.map some →
      S iMCnt = [] → S iAcc = [] → S iAIn = [] → S iAOut = [] → S iCand = [] →
      S iFlag = [] → S iBlk = [] → S iFOut = [] → S iT1 = [] → S iT2 = [] →
      SExecLe f₁ (fun m => T₁P.eval m) f₂ (fun m => T₂P.eval m) invSLoop S
        (Function.update
          (Function.update (Function.update S iSRem []) iRCur
            ((runTrialsS f₁ f₂ ℓ t n d cA j y s rCur best).1.map some))
          iBest ((runTrialsS f₁ f₂ ℓ t n d cA j y s rCur best).2.map some))
        (s * (invBuildBound L tB nB cAB
            (20 * L + 8 * O₁.eval L + T₁P.eval L + 15)
            (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3) +
          invEvalBound L tB
            (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3)
            (O₁.eval L) (T₁P.eval L)
            (O₂.eval (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3))
            (T₂P.eval (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3)) + 2) + 1)
  | 0, rCur, best, S, _, hSRem, _, _, _, _, _, _, _, hRCur, hBest, _, _, _, _, _, _, _, _, _, _ =>
      ((SExecLe.while_nil hSRem).congr (by
        funext i
        by_cases hi1 : i = iBest
        · subst hi1; simp [runTrialsS, hBest]
        · by_cases hi2 : i = iRCur
          · subst hi2; simp [Fin.ext_iff, runTrialsS, hRCur]
          · by_cases hi3 : i = iSRem
            · subst hi3; simp [Fin.ext_iff, hSRem]
            · simp [Function.update, hi1, hi2, hi3])).mono (by simp)
  | s + 1, rCur, best, S, hbest, hSRem, hEll, hY, hN, hD, hCA, hJ, hJRem, hRCur, hBest,
      hMCnt, hAcc, hAIn, hAOut, hCand, hFlag, hBlk, hFOut, h1, h2 => by
      have hp1 : SExecLe f₁ (fun m => T₁P.eval m) f₂ (fun m => T₂P.eval m) (.pop iSRem) S
          (Function.update S iSRem (unary s)) 1 := by
        simpa [hSRem, unary_succ] using
          SExecLe.pop (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := fun m => T₂P.eval m) iSRem S
      let S1 := Function.update S iSRem (unary s)
      let a := (n, trialQuery f₁ ℓ t n d j y rCur, (rCur.drop (t * ℓ + d)).take cA)
      let rNext := rCur.drop (t * ℓ + d + cA)
      have hp2 := invBuildQuery_spec (f₁ := f₁) (T₁P := T₁P) (O₁ := O₁)
        (f₂ := f₂) (T₂ := fun m => T₂P.eval m) (rCur := rCur) hO₁ ht hℓL hyL htB hnB hdB hcAB S1
        (by simp [S1, Fin.ext_iff, hEll]) (by simp [S1, Fin.ext_iff, hY])
        (by simp [S1, Fin.ext_iff, hN]) (by simp [S1, Fin.ext_iff, hD])
        (by simp [S1, Fin.ext_iff, hCA]) (by simp [S1, Fin.ext_iff, hJ])
        (by simp [S1, Fin.ext_iff, hJRem]) (by simp [S1, Fin.ext_iff, hRCur])
        (by simp [S1, Fin.ext_iff, hMCnt]) (by simp [S1, Fin.ext_iff, hAcc])
        (by simp [S1, Fin.ext_iff, hAIn]) (by simp [S1, Fin.ext_iff, hBlk])
        (by simp [S1, Fin.ext_iff, hFOut]) (by simp [S1, Fin.ext_iff, h1])
        (by simp [S1, Fin.ext_iff, h2])
      let S2 := Function.update (Function.update S1 iRCur (rNext.map some)) iAIn (encTuple a)
      have henc : (encTuple a).length ≤ 3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3 :=
        encTuple_trial_length_le hO₁ hℓL hyL htB hnB hdB hcAB
      have hp3 := invEvalAndUpdate_spec (f₁ := f₁) (T₁P := T₁P) (O₁ := O₁)
        (f₂ := f₂) (T₂P := T₂P) (O₂ := O₂) hO₁ hO₂ hℓL hyL (by omega : j ≤ tB) hbest henc S2
        (by simp [S2]) (by simp [S2, S1, Fin.ext_iff, hEll])
        (by simp [S2, S1, Fin.ext_iff, hY]) (by simp [S2, S1, Fin.ext_iff, hJ])
        (by simp [S2, S1, Fin.ext_iff, hBest]) (by simp [S2, S1, Fin.ext_iff, hMCnt])
        (by simp [S2, S1, Fin.ext_iff, hAOut]) (by simp [S2, S1, Fin.ext_iff, hCand])
        (by simp [S2, S1, Fin.ext_iff, hFlag]) (by simp [S2, S1, Fin.ext_iff, hBlk])
        (by simp [S2, S1, Fin.ext_iff, hFOut]) (by simp [S2, S1, Fin.ext_iff, h1])
        (by simp [S2, S1, Fin.ext_iff, h2])
      let best' := if f₁ (block ℓ j (f₂ a)) == y then block ℓ j (f₂ a) else best
      have hbest' : best'.length ≤ ℓ := by
        dsimp only [best']; split_ifs
        · simp [block]
        · exact hbest
      let S3 := Function.update (Function.update S2 iAIn []) iBest (best'.map some)
      have hrest := invSLoop_spec (T₁P := T₁P) (T₂P := T₂P) hO₁ hO₂ ht hℓL hyL htB hnB hdB hcAB
        s rNext best' S3 hbest'
        (by simp [S3, S2, S1, Fin.ext_iff]) (by simp [S3, S2, S1, Fin.ext_iff, hEll])
        (by simp [S3, S2, S1, Fin.ext_iff, hY]) (by simp [S3, S2, S1, Fin.ext_iff, hN])
        (by simp [S3, S2, S1, Fin.ext_iff, hD]) (by simp [S3, S2, S1, Fin.ext_iff, hCA])
        (by simp [S3, S2, S1, Fin.ext_iff, hJ]) (by simp [S3, S2, S1, Fin.ext_iff, hJRem])
        (by simp [S3, S2, Fin.ext_iff]) (by simp [S3])
        (by simp [S3, S2, S1, Fin.ext_iff, hMCnt]) (by simp [S3, S2, S1, Fin.ext_iff, hAcc])
        (by simp [S3, Fin.ext_iff]) (by simp [S3, S2, S1, Fin.ext_iff, hAOut])
        (by simp [S3, S2, S1, Fin.ext_iff, hCand]) (by simp [S3, S2, S1, Fin.ext_iff, hFlag])
        (by simp [S3, S2, S1, Fin.ext_iff, hBlk]) (by simp [S3, S2, S1, Fin.ext_iff, hFOut])
        (by simp [S3, S2, S1, Fin.ext_iff, h1]) (by simp [S3, S2, S1, Fin.ext_iff, h2])
      have hupd :
          Function.update
            (Function.update (Function.update S3 iSRem []) iRCur
              ((runTrialsS f₁ f₂ ℓ t n d cA j y s rNext best').1.map some))
            iBest ((runTrialsS f₁ f₂ ℓ t n d cA j y s rNext best').2.map some) =
          Function.update
            (Function.update (Function.update S iSRem []) iRCur
              ((runTrialsS f₁ f₂ ℓ t n d cA j y (s + 1) rCur best).1.map some))
            iBest ((runTrialsS f₁ f₂ ℓ t n d cA j y (s + 1) rCur best).2.map some) := by
        funext i
        by_cases hi1 : i = iBest
        · subst hi1; simp [runTrialsS, a, rNext, best']
        · by_cases hi2 : i = iRCur
          · subst hi2; simp [hi1, runTrialsS, a, rNext, best']
          · by_cases hi3 : i = iSRem
            · subst hi3; simp [hi1, hi2]
            · by_cases hi4 : i = iAIn
              · subst hi4; simp [S3, hi1, hi2, hi3, hAIn]
              · simp [S3, S2, S1, Function.update, hi1, hi2, hi3, hi4]
      set stepB := invBuildBound L tB nB cAB
            (20 * L + 8 * O₁.eval L + T₁P.eval L + 15)
            (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3) +
          invEvalBound L tB
            (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3)
            (O₁.eval L) (T₁P.eval L)
            (O₂.eval (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3))
            (T₂P.eval (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3)) + 2
      have hmul : (s + 1) * stepB = stepB + s * stepB := by ring
      exact ((SExecLe.while_cons hSRem (SExecLe.seq hp1 (SExecLe.seq hp2 hp3)) hrest).congr hupd).mono
        (by omega)

def invJLoop : SProg 28 :=
  .whileNE iJRem
    (.seq (.pop iJRem)
      (.seq (pCopy iS iSRem iT1)
        (.seq invSLoop
          (.push iJ (some true)))))

lemma runTrialsJ_snd_length_le (f₁ : List Bool → List Bool)
    (f₂ : ℕ × List Bool × List Bool → List Bool) (ℓ t n d cA sCnt : ℕ) (y : List Bool) :
    ∀ rem j rCur best, best.length ≤ ℓ →
      (runTrialsJ f₁ f₂ ℓ t n d cA sCnt y rem j rCur best).2.length ≤ ℓ
  | 0, _, _, _, hb => hb
  | rem + 1, j, rCur, best, hb => by
      simp only [runTrialsJ]
      exact runTrialsJ_snd_length_le f₁ f₂ ℓ t n d cA sCnt y rem (j + 1) _ _
        (runTrialsS_snd_length_le f₁ f₂ ℓ t n d cA j y sCnt rCur best hb)

lemma runTrialsJ_fst_length_le (f₁ : List Bool → List Bool)
    (f₂ : ℕ × List Bool × List Bool → List Bool) (ℓ t n d cA sCnt : ℕ) (y : List Bool) :
    ∀ rem j rCur best,
      (runTrialsJ f₁ f₂ ℓ t n d cA sCnt y rem j rCur best).1.length ≤ rCur.length
  | 0, _, _, _ => le_rfl
  | rem + 1, j, rCur, best => by
      simp only [runTrialsJ]
      have h1 := runTrialsJ_fst_length_le f₁ f₂ ℓ t n d cA sCnt y rem (j + 1)
        (runTrialsS f₁ f₂ ℓ t n d cA j y sCnt rCur best).1
        (runTrialsS f₁ f₂ ℓ t n d cA j y sCnt rCur best).2
      have h2 : (runTrialsS f₁ f₂ ℓ t n d cA j y sCnt rCur best).1.length ≤ rCur.length := by
        rw [runTrialsS_fst]; simp
      exact le_trans h1 h2

lemma invJLoop_spec {f₁ : List Bool → List Bool} {T₁P O₁ : Polynomial ℕ}
    {f₂ : ℕ × List Bool × List Bool → List Bool} {T₂P O₂ : Polynomial ℕ}
    (hO₁ : ∀ s : List Bool, (f₁ s).length ≤ O₁.eval s.length)
    (hO₂ : ∀ a : ℕ × List Bool × List Bool, (f₂ a).length ≤ O₂.eval (encTuple a).length)
    {ℓ t n d cA sCnt L tB nB cAB sB : ℕ} {y : List Bool}
    (hℓL : ℓ ≤ L) (hyL : y.length ≤ L) (htB : t ≤ tB) (hnB : n ≤ nB) (hdB : d ≤ nB)
    (hcAB : cA ≤ cAB) (hsB : sCnt ≤ sB) :
    ∀ (rem j : ℕ) (rCur best : List Bool) (S : Fin 28 → List (Option Bool)),
      j + rem = t → best.length ≤ ℓ →
      S iJRem = unary rem → S iJ = unary j → S iS = unary sCnt →
      S iEll = unary ℓ → S iY = y.map some → S iN = unary n →
      S iD = unary d → S iCA = unary cA →
      S iRCur = rCur.map some → S iBest = best.map some →
      S iSRem = [] → S iMCnt = [] → S iAcc = [] → S iAIn = [] → S iAOut = [] →
      S iCand = [] → S iFlag = [] → S iBlk = [] → S iFOut = [] → S iT1 = [] → S iT2 = [] →
      SExecLe f₁ (fun m => T₁P.eval m) f₂ (fun m => T₂P.eval m) invJLoop S
        (Function.update
          (Function.update
            (Function.update (Function.update S iJRem []) iJ (unary t))
            iRCur ((runTrialsJ f₁ f₂ ℓ t n d cA sCnt y rem j rCur best).1.map some))
          iBest ((runTrialsJ f₁ f₂ ℓ t n d cA sCnt y rem j rCur best).2.map some))
        (rem * (9 * sB + sB * (invBuildBound L tB nB cAB
              (20 * L + 8 * O₁.eval L + T₁P.eval L + 15)
              (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3) +
            invEvalBound L tB
              (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3)
              (O₁.eval L) (T₁P.eval L)
              (O₂.eval (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3))
              (T₂P.eval (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3)) + 2) + 8) + 1)
  | 0, j, rCur, best, S, hjt, _, hJRem, hJ, _, _, _, _, _, _, hRCur, hBest,
      _, _, _, _, _, _, _, _, _, _, _ =>
      ((SExecLe.while_nil hJRem).congr (by
        have hj_eq : j = t := by omega
        funext i
        by_cases hi1 : i = iBest
        · subst hi1; simp [runTrialsJ, hBest]
        · by_cases hi2 : i = iRCur
          · subst hi2; simp [Fin.ext_iff, runTrialsJ, hRCur]
          · by_cases hi3 : i = iJ
            · subst hi3; simp [Fin.ext_iff, hJ, hj_eq]
            · by_cases hi4 : i = iJRem
              · subst hi4; simp [Fin.ext_iff, hJRem]
              · simp [Function.update, hi1, hi2, hi3, hi4])).mono (by simp)
  | rem + 1, j, rCur, best, S, hjt, hbest, hJRem, hJ, hS, hEll, hY, hN, hD, hCA, hRCur, hBest,
      hSRem, hMCnt, hAcc, hAIn, hAOut, hCand, hFlag, hBlk, hFOut, h1, h2 => by
      have hp1 : SExecLe f₁ (fun m => T₁P.eval m) f₂ (fun m => T₂P.eval m) (.pop iJRem) S
          (Function.update S iJRem (unary rem)) 1 := by
        simpa [hJRem, unary_succ] using
          SExecLe.pop (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := fun m => T₂P.eval m) iJRem S
      let S1 := Function.update S iJRem (unary rem)
      have hp2 := pCopy_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
        (f₂ := f₂) (T₂ := fun m => T₂P.eval m) (src := iS) (dst := iSRem) (tmp := iT1)
        (by decide) (by decide) (by decide) S1 (by simp [S1, Fin.ext_iff, h1])
      have hS1S : S1 iS = unary sCnt := by simp [S1, Fin.ext_iff, hS]
      have hS1SRem : S1 iSRem = [] := by simp [S1, Fin.ext_iff, hSRem]
      rw [hS1S, hS1SRem, List.append_nil, unary_length] at hp2
      let S2 := Function.update S1 iSRem (unary sCnt)
      have hp3 := invSLoop_spec (f₁ := f₁) (T₁P := T₁P) (O₁ := O₁)
        (f₂ := f₂) (T₂P := T₂P) (O₂ := O₂) hO₁ hO₂
        (by omega : j + 1 + rem = t) hℓL hyL htB hnB hdB hcAB sCnt rCur best S2 hbest
        (by simp [S2]) (by simp [S2, S1, Fin.ext_iff, hEll])
        (by simp [S2, S1, Fin.ext_iff, hY]) (by simp [S2, S1, Fin.ext_iff, hN])
        (by simp [S2, S1, Fin.ext_iff, hD]) (by simp [S2, S1, Fin.ext_iff, hCA])
        (by simp [S2, S1, Fin.ext_iff, hJ]) (by simp [S2, S1, Fin.ext_iff])
        (by simp [S2, S1, Fin.ext_iff, hRCur]) (by simp [S2, S1, Fin.ext_iff, hBest])
        (by simp [S2, S1, Fin.ext_iff, hMCnt]) (by simp [S2, S1, Fin.ext_iff, hAcc])
        (by simp [S2, S1, Fin.ext_iff, hAIn]) (by simp [S2, S1, Fin.ext_iff, hAOut])
        (by simp [S2, S1, Fin.ext_iff, hCand]) (by simp [S2, S1, Fin.ext_iff, hFlag])
        (by simp [S2, S1, Fin.ext_iff, hBlk]) (by simp [S2, S1, Fin.ext_iff, hFOut])
        (by simp [S2, S1, Fin.ext_iff, h1]) (by simp [S2, S1, Fin.ext_iff, h2])
      let res := runTrialsS f₁ f₂ ℓ t n d cA j y sCnt rCur best
      let S3 := Function.update
        (Function.update (Function.update S2 iSRem []) iRCur (res.1.map some)) iBest (res.2.map some)
      have hp4 : SExecLe f₁ (fun m => T₁P.eval m) f₂ (fun m => T₂P.eval m) (.push iJ (some true)) S3
          (Function.update S3 iJ (unary (j + 1))) 1 := by
        simpa [S3, S2, S1, Fin.ext_iff, hJ, unary_succ] using
          SExecLe.push (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := fun m => T₂P.eval m)
            iJ (some true) S3
      let S4 := Function.update S3 iJ (unary (j + 1))
      have hrest := invJLoop_spec (T₁P := T₁P) (T₂P := T₂P) hO₁ hO₂
        hℓL hyL htB hnB hdB hcAB hsB rem (j + 1) res.1 res.2 S4
        (by omega) (runTrialsS_snd_length_le f₁ f₂ ℓ t n d cA j y sCnt rCur best hbest)
        (by simp [S4, S3, S2, S1, Fin.ext_iff]) (by simp [S4])
        (by simp [S4, S3, S2, S1, Fin.ext_iff, hS]) (by simp [S4, S3, S2, S1, Fin.ext_iff, hEll])
        (by simp [S4, S3, S2, S1, Fin.ext_iff, hY]) (by simp [S4, S3, S2, S1, Fin.ext_iff, hN])
        (by simp [S4, S3, S2, S1, Fin.ext_iff, hD]) (by simp [S4, S3, S2, S1, Fin.ext_iff, hCA])
        (by simp [S4, S3, Fin.ext_iff]) (by simp [S4, S3, Fin.ext_iff])
        (by simp [S4, S3, Fin.ext_iff]) (by simp [S4, S3, S2, S1, Fin.ext_iff, hMCnt])
        (by simp [S4, S3, S2, S1, Fin.ext_iff, hAcc]) (by simp [S4, S3, S2, S1, Fin.ext_iff, hAIn])
        (by simp [S4, S3, S2, S1, Fin.ext_iff, hAOut]) (by simp [S4, S3, S2, S1, Fin.ext_iff, hCand])
        (by simp [S4, S3, S2, S1, Fin.ext_iff, hFlag]) (by simp [S4, S3, S2, S1, Fin.ext_iff, hBlk])
        (by simp [S4, S3, S2, S1, Fin.ext_iff, hFOut]) (by simp [S4, S3, S2, S1, Fin.ext_iff, h1])
        (by simp [S4, S3, S2, S1, Fin.ext_iff, h2])
      have hupd :
          Function.update
            (Function.update
              (Function.update (Function.update S4 iJRem []) iJ (unary t))
              iRCur ((runTrialsJ f₁ f₂ ℓ t n d cA sCnt y rem (j + 1) res.1 res.2).1.map some))
            iBest ((runTrialsJ f₁ f₂ ℓ t n d cA sCnt y rem (j + 1) res.1 res.2).2.map some) =
          Function.update
            (Function.update
              (Function.update (Function.update S iJRem []) iJ (unary t))
              iRCur ((runTrialsJ f₁ f₂ ℓ t n d cA sCnt y (rem + 1) j rCur best).1.map some))
            iBest ((runTrialsJ f₁ f₂ ℓ t n d cA sCnt y (rem + 1) j rCur best).2.map some) := by
        funext i
        by_cases hi1 : i = iBest
        · subst hi1; simp [runTrialsJ, res]
        · by_cases hi2 : i = iRCur
          · subst hi2; simp [hi1, runTrialsJ, res]
          · by_cases hi3 : i = iJ
            · subst hi3; simp [hi1, hi2]
            · by_cases hi4 : i = iJRem
              · subst hi4; simp [hi1, hi2, hi3]
              · by_cases hi5 : i = iSRem
                · subst hi5; simp [S4, S3, hi1, hi2, hi3, hi4, hSRem]
                · simp [S4, S3, S2, S1, Function.update, hi1, hi2, hi3, hi4, hi5]
      set trB := invBuildBound L tB nB cAB
            (20 * L + 8 * O₁.eval L + T₁P.eval L + 15)
            (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3) +
          invEvalBound L tB
            (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3)
            (O₁.eval L) (T₁P.eval L)
            (O₂.eval (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3))
            (T₂P.eval (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3)) + 2
      have hmul_s : sCnt * trB ≤ sB * trB := Nat.mul_le_mul_right trB hsB
      have hmul_r : (rem + 1) * (9 * sB + sB * trB + 8) =
          (9 * sB + sB * trB + 8) + rem * (9 * sB + sB * trB + 8) := by ring
      exact ((SExecLe.while_cons hJRem (SExecLe.seq hp1 (SExecLe.seq hp2 (SExecLe.seq hp3 hp4))) hrest).congr hupd).mono
        (by omega)

def invNLoop (coinsA : Polynomial ℕ) : SProg 28 :=
  .whileNE iNRem
    (.seq (.pop iNRem)
      (.seq (pEvalPolyUnary coinsA iN iCA iBlk iFOut iT1 iT2)
        (.seq (pCopy iR iRCur iT1)
          (.seq (pCopy iT iJRem iT1)
            (.seq invJLoop
              (.seq (pClear iRCur)
                (.seq (pClear iCA)
                  (.seq (pClear iJ)
                    (.seq (.push iD (some true))
                      (.push iN (some true)))))))))))

lemma invNLoop_spec {f₁ : List Bool → List Bool} {T₁P O₁ : Polynomial ℕ}
    {f₂ : ℕ × List Bool × List Bool → List Bool} {T₂P O₂ : Polynomial ℕ}
    (hO₁ : ∀ s : List Bool, (f₁ s).length ≤ O₁.eval s.length)
    (hO₂ : ∀ a : ℕ × List Bool × List Bool, (f₂ a).length ≤ O₂.eval (encTuple a).length)
    (coinsA : Polynomial ℕ)
    {ℓ t nLo sCnt L tB nB cAB sB : ℕ} {y r : List Bool}
    (hℓL : ℓ ≤ L) (hyL : y.length ≤ L) (hrL : r.length ≤ L)
    (htB : t ≤ tB) (hsB : sCnt ≤ sB) (hcAB : coinsA.eval nB ≤ cAB) :
    ∀ (rem d : ℕ) (best : List Bool) (S : Fin 28 → List (Option Bool)),
      nLo + d + rem ≤ nB → best.length ≤ ℓ →
      S iNRem = unary rem → S iD = unary d → S iN = unary (nLo + d) →
      S iT = unary t → S iS = unary sCnt → S iEll = unary ℓ →
      S iY = y.map some → S iR = r.map some → S iBest = best.map some →
      S iCA = [] → S iRCur = [] → S iJ = [] → S iJRem = [] → S iSRem = [] →
      S iMCnt = [] → S iAcc = [] → S iAIn = [] → S iAOut = [] → S iCand = [] →
      S iFlag = [] → S iBlk = [] → S iFOut = [] → S iT1 = [] → S iT2 = [] →
      SExecLe f₁ (fun m => T₁P.eval m) f₂ (fun m => T₂P.eval m) (invNLoop coinsA) S
        (Function.update
          (Function.update
            (Function.update (Function.update S iNRem []) iD (unary (d + rem)))
            iN (unary (nLo + d + rem)))
          iBest ((runTrialsN f₁ f₂ coinsA ℓ t nLo sCnt y r rem d best).map some))
        (rem * ((evalPolyBoundPoly coinsA (coinsA.natDegree + 1)).eval nB +
          11 * L + 11 * tB + 2 * cAB +
          tB * (9 * sB + sB * (invBuildBound L tB nB cAB
              (20 * L + 8 * O₁.eval L + T₁P.eval L + 15)
              (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3) +
            invEvalBound L tB
              (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3)
              (O₁.eval L) (T₁P.eval L)
              (O₂.eval (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3))
              (T₂P.eval (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3)) + 2) + 8) + 20) + 1)
  | 0, d, best, S, _, _, hNRem, hD, hN, _, _, _, _, _, hBest,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
      ((SExecLe.while_nil hNRem).congr (by
        funext i
        by_cases hi1 : i = iBest
        · subst hi1; simp [runTrialsN, hBest]
        · by_cases hi2 : i = iN
          · subst hi2; simp [Fin.ext_iff, hN]
          · by_cases hi3 : i = iD
            · subst hi3; simp [Fin.ext_iff, hD]
            · by_cases hi4 : i = iNRem
              · subst hi4; simp [Fin.ext_iff, hNRem]
              · simp [Function.update, hi1, hi2, hi3, hi4])).mono (by simp)
  | rem + 1, d, best, S, hnB, hbest, hNRem, hD, hN, hT, hS, hEll, hY, hR, hBest,
      hCA, hRCur, hJ, hJRem, hSRem, hMCnt, hAcc, hAIn, hAOut, hCand, hFlag, hBlk, hFOut, h1, h2 => by
      let n := nLo + d
      let cA := coinsA.eval n
      have hn_le : n ≤ nB := by omega
      have hd_le : d ≤ nB := by omega
      have hcA_le : cA ≤ cAB := le_trans (poly_eval_mono coinsA hn_le) hcAB
      have hp1 : SExecLe f₁ (fun m => T₁P.eval m) f₂ (fun m => T₂P.eval m) (.pop iNRem) S
          (Function.update S iNRem (unary rem)) 1 := by
        simpa [hNRem, unary_succ] using
          SExecLe.pop (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := fun m => T₂P.eval m) iNRem S
      let S1 := Function.update S iNRem (unary rem)
      have hp2 := pEvalPolyUnary_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
        (f₂ := f₂) (T₂ := fun m => T₂P.eval m) coinsA
        (x := iN) (dst := iCA) (t1 := iBlk) (t2 := iFOut) (t3 := iT1) (t4 := iT2)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (m := n) S1
        (by simp [S1, Fin.ext_iff, hN, n]) (by simp [S1, Fin.ext_iff, hBlk])
        (by simp [S1, Fin.ext_iff, hFOut]) (by simp [S1, Fin.ext_iff, h1])
        (by simp [S1, Fin.ext_iff, h2])
      have hS1CA : S1 iCA = [] := by simp [S1, Fin.ext_iff, hCA]
      rw [hS1CA, List.append_nil] at hp2
      let S2 := Function.update S1 iCA (unary cA)
      have hp3 := pCopy_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
        (f₂ := f₂) (T₂ := fun m => T₂P.eval m) (src := iR) (dst := iRCur) (tmp := iT1)
        (by decide) (by decide) (by decide) S2 (by simp [S2, S1, Fin.ext_iff, h1])
      have hS2R : S2 iR = r.map some := by simp [S2, S1, Fin.ext_iff, hR]
      have hS2RCur : S2 iRCur = [] := by simp [S2, S1, Fin.ext_iff, hRCur]
      rw [hS2R, hS2RCur, List.append_nil, List.length_map] at hp3
      let S3 := Function.update S2 iRCur (r.map some)
      have hp4 := pCopy_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
        (f₂ := f₂) (T₂ := fun m => T₂P.eval m) (src := iT) (dst := iJRem) (tmp := iT1)
        (by decide) (by decide) (by decide) S3 (by simp [S3, S2, S1, Fin.ext_iff, h1])
      have hS3T : S3 iT = unary t := by simp [S3, S2, S1, Fin.ext_iff, hT]
      have hS3JRem : S3 iJRem = [] := by simp [S3, S2, S1, Fin.ext_iff, hJRem]
      rw [hS3T, hS3JRem, List.append_nil, unary_length] at hp4
      let S4 := Function.update S3 iJRem (unary t)
      have hp5 := invJLoop_spec (f₁ := f₁) (T₁P := T₁P) (O₁ := O₁)
        (f₂ := f₂) (T₂P := T₂P) (O₂ := O₂) hO₁ hO₂
        hℓL hyL htB hn_le hd_le hcA_le hsB t 0 r best S4 (by omega) hbest
        (by simp [S4]) (by simp [S4, S3, S2, S1, Fin.ext_iff, hJ])
        (by simp [S4, S3, S2, S1, Fin.ext_iff, hS]) (by simp [S4, S3, S2, S1, Fin.ext_iff, hEll])
        (by simp [S4, S3, S2, S1, Fin.ext_iff, hY]) (by simp [S4, S3, S2, S1, Fin.ext_iff, hN, n])
        (by simp [S4, S3, S2, S1, Fin.ext_iff, hD]) (by simp [S4, S3, S2, Fin.ext_iff])
        (by simp [S4, S3, Fin.ext_iff]) (by simp [S4, S3, S2, S1, Fin.ext_iff, hBest])
        (by simp [S4, S3, S2, S1, Fin.ext_iff, hSRem]) (by simp [S4, S3, S2, S1, Fin.ext_iff, hMCnt])
        (by simp [S4, S3, S2, S1, Fin.ext_iff, hAcc]) (by simp [S4, S3, S2, S1, Fin.ext_iff, hAIn])
        (by simp [S4, S3, S2, S1, Fin.ext_iff, hAOut]) (by simp [S4, S3, S2, S1, Fin.ext_iff, hCand])
        (by simp [S4, S3, S2, S1, Fin.ext_iff, hFlag]) (by simp [S4, S3, S2, S1, Fin.ext_iff, hBlk])
        (by simp [S4, S3, S2, S1, Fin.ext_iff, hFOut]) (by simp [S4, S3, S2, S1, Fin.ext_iff, h1])
        (by simp [S4, S3, S2, S1, Fin.ext_iff, h2])
      let res := runTrialsJ f₁ f₂ ℓ t n d cA sCnt y t 0 r best
      let S5 := Function.update
        (Function.update
          (Function.update (Function.update S4 iJRem []) iJ (unary t))
          iRCur (res.1.map some))
        iBest (res.2.map some)
      have hp6 := pClear_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
        (f₂ := f₂) (T₂ := fun m => T₂P.eval m) iRCur (res.1.map some) S5 (by simp [S5, Fin.ext_iff])
      let S6 := Function.update S5 iRCur []
      have hp7 := pClear_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
        (f₂ := f₂) (T₂ := fun m => T₂P.eval m) iCA (unary cA) S6 (by simp [S6, S5, S4, S3, S2, Fin.ext_iff])
      let S7 := Function.update S6 iCA []
      have hp8 := pClear_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
        (f₂ := f₂) (T₂ := fun m => T₂P.eval m) iJ (unary t) S7 (by simp [S7, S6, S5, Fin.ext_iff])
      let S8 := Function.update S7 iJ []
      have hp9 : SExecLe f₁ (fun m => T₁P.eval m) f₂ (fun m => T₂P.eval m) (.push iD (some true)) S8
          (Function.update S8 iD (unary (d + 1))) 1 := by
        simpa [S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hD, unary_succ] using
          SExecLe.push (f₁ := f₁) (T₁ := fun m => T₁P.eval m) (f₂ := f₂) (T₂ := fun m => T₂P.eval m)
            iD (some true) S8
      let S9 := Function.update S8 iD (unary (d + 1))
      have hp10 : SExecLe f₁ (fun m => T₁P.eval m) f₂ (fun m => T₂P.eval m) (.push iN (some true)) S9
          (Function.update S9 iN (unary (nLo + (d + 1)))) 1 := by
        have hsn : nLo + (d + 1) = (nLo + d) + 1 := by omega
        have hS9N : S9 iN = unary (nLo + d) := by
          simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hN]
        have hp := SExecLe.push (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
          (f₂ := f₂) (T₂ := fun m => T₂P.eval m) iN (some true) S9
        rw [hS9N, ← unary_succ, ← hsn] at hp
        exact hp
      let S10 := Function.update S9 iN (unary (nLo + (d + 1)))
      have hbody := SExecLe.seq hp1 (SExecLe.seq hp2 (SExecLe.seq hp3 (SExecLe.seq hp4
        (SExecLe.seq hp5 (SExecLe.seq hp6 (SExecLe.seq hp7 (SExecLe.seq hp8 (SExecLe.seq hp9 hp10))))))))
      have hrest := invNLoop_spec (T₁P := T₁P) (T₂P := T₂P) (nLo := nLo) (nB := nB) hO₁ hO₂ coinsA
        hℓL hyL hrL htB hsB hcAB rem (d + 1) res.2 S10 (by omega)
        (runTrialsJ_snd_length_le f₁ f₂ ℓ t n d cA sCnt y t 0 r best hbest)
        (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff])
        (by simp [S10, S9, Fin.ext_iff]) (by simp [S10])
        (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hT])
        (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS])
        (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hEll])
        (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hY])
        (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hR])
        (by simp [S10, S9, S8, S7, S6, S5, Fin.ext_iff])
        (by simp [S10, S9, S8, S7, Fin.ext_iff]) (by simp [S10, S9, S8, S7, S6, Fin.ext_iff])
        (by simp [S10, S9, S8, Fin.ext_iff]) (by simp [S10, S9, S8, S7, S6, S5, Fin.ext_iff])
        (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hSRem])
        (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hMCnt])
        (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hAcc])
        (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hAIn])
        (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hAOut])
        (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hCand])
        (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hFlag])
        (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hBlk])
        (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hFOut])
        (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, h1])
        (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, h2])
      have hupd :
          Function.update
            (Function.update
              (Function.update (Function.update S10 iNRem []) iD (unary (d + 1 + rem)))
              iN (unary (nLo + (d + 1) + rem)))
            iBest ((runTrialsN f₁ f₂ coinsA ℓ t nLo sCnt y r rem (d + 1) res.2).map some) =
          Function.update
            (Function.update
              (Function.update (Function.update S iNRem []) iD (unary (d + (rem + 1))))
              iN (unary (nLo + d + (rem + 1))))
            iBest ((runTrialsN f₁ f₂ coinsA ℓ t nLo sCnt y r (rem + 1) d best).map some) := by
        funext i
        by_cases hi1 : i = iBest
        · subst hi1; simp [runTrialsN, res, n, cA]
        · by_cases hi2 : i = iN
          · subst hi2
            have : nLo + (d + 1) + rem = nLo + d + (rem + 1) := by omega
            simp [hi1, this]
          · by_cases hi3 : i = iD
            · subst hi3
              have : d + 1 + rem = d + (rem + 1) := by omega
              simp [hi1, hi2, this]
            · by_cases hi4 : i = iNRem
              · subst hi4; simp [hi1, hi2, hi3]
              · by_cases hi5 : i = iJ
                · subst hi5; simp [S10, S9, S8, hi1, hi2, hi3, hi4, hJ]
                · by_cases hi6 : i = iCA
                  · subst hi6; simp [S10, S9, S8, S7, hi1, hi2, hi3, hi4, hi5, hCA]
                  · by_cases hi7 : i = iRCur
                    · subst hi7; simp [S10, S9, S8, S7, S6, hi1, hi2, hi3, hi4, hi5, hi6, hRCur]
                    · by_cases hi8 : i = iJRem
                      · subst hi8
                        simp [S10, S9, S8, S7, S6, S5, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hJRem]
                      · simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Function.update,
                          hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8]
      set jStepB := 9 * sB + sB * (invBuildBound L tB nB cAB
              (20 * L + 8 * O₁.eval L + T₁P.eval L + 15)
              (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3) +
            invEvalBound L tB
              (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3)
              (O₁.eval L) (T₁P.eval L)
              (O₂.eval (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3))
              (T₂P.eval (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3)) + 2) + 8
      set nStepB := (evalPolyBoundPoly coinsA (coinsA.natDegree + 1)).eval nB +
        11 * L + 11 * tB + 2 * cAB + tB * jStepB + 20
      have hpoly_cA := poly_eval_mono (evalPolyBoundPoly coinsA (coinsA.natDegree + 1)) hn_le
      have hres1_le : res.1.length ≤ L :=
        le_trans (runTrialsJ_fst_length_le f₁ f₂ ℓ t n d cA sCnt y t 0 r best) hrL
      have hmul_t : t * jStepB ≤ tB * jStepB := Nat.mul_le_mul_right jStepB htB
      have hmul_n : (rem + 1) * nStepB = nStepB + rem * nStepB := by ring
      exact ((SExecLe.while_cons hNRem hbody hrest).congr hupd).mono (by
        simp only [List.length_map, unary_length] at *
        omega)

/-! ### Top-Level `invertProg` and `invertFn_polyTime` -/

noncomputable def invBody (c : ℕ) (coinsA : Polynomial ℕ) (k : ℕ) : SProg 28 :=
  .seq (pEvalPolyUnary (tPoly c) iEll iT iBlk iFOut iT1 iT2)
    (.seq (pEvalPolyUnary (blockCapPoly c) iEll iNLo iBlk iFOut iT1 iT2)
      (.seq (pEvalPolyUnary (nMaxPoly c) iEll iNHi iBlk iFOut iT1 iT2)
        (.seq (pSubUnary iNHi iNLo iNRem iT1 iT2)
          (.seq (pEvalPolyUnary (sTrialsPoly c k) iEll iS iBlk iFOut iT1 iT2)
            (.seq (pCopy iNLo iN iT1)
              (.seq (invNLoop coinsA)
                (pCopy iBest iOut iT1)))))))

noncomputable def invertProg (c : ℕ) (coinsA : Polynomial ℕ) (k : ℕ) : SProg 28 :=
  .seq (pSplitOnNone iIn iEll iFlag iT1)
    (.seq (pSplitOnNone iIn iY iFlag iT1)
      (.seq (pCopy iIn iR iT1)
        (.branch iEll .nop (invBody c coinsA k) (invBody c coinsA k) (invBody c coinsA k))))

noncomputable def encBPoly (c : ℕ) (coinsA O₁ : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 3 * nMaxPoly c + coinsA.comp (nMaxPoly c) +
    tPoly c * (Polynomial.C 2 * O₁ + Polynomial.C 2 * Polynomial.X + Polynomial.C 2) +
    Polynomial.C 3

noncomputable def blkBPoly (T₁P O₁ : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 20 * Polynomial.X + Polynomial.C 8 * O₁ + T₁P + Polynomial.C 15

noncomputable def invTrialPoly (c : ℕ) (coinsA T₁P O₁ T₂P O₂ : Polynomial ℕ) : Polynomial ℕ :=
  let eP := encBPoly c coinsA O₁
  let bP := blkBPoly T₁P O₁
  (Polynomial.C 30 * nMaxPoly c + Polynomial.C 12 * coinsA.comp (nMaxPoly c) +
    Polynomial.C 18 * tPoly c + Polynomial.C 24 * Polynomial.X +
    tPoly c * bP + Polynomial.C 4 * eP + Polynomial.C 40) +
  (Polynomial.C 2 * eP + Polynomial.C 4 * O₂.comp eP + T₂P.comp eP +
    Polynomial.C 9 * tPoly c + tPoly c * (Polynomial.C 10 * Polynomial.X + Polynomial.C 4) +
    Polynomial.C 57 * Polynomial.X + Polynomial.C 24 * O₁ + T₁P + Polynomial.C 50) +
  Polynomial.C 2

noncomputable def invTimePoly (c k : ℕ) (coinsA T₁P O₁ T₂P O₂ : Polynomial ℕ) : Polynomial ℕ :=
  let jStepP := Polynomial.C 9 * sTrialsPoly c k +
    sTrialsPoly c k * invTrialPoly c coinsA T₁P O₁ T₂P O₂ + Polynomial.C 8
  let nStepP := (evalPolyBoundPoly coinsA (coinsA.natDegree + 1)).comp (nMaxPoly c) +
    Polynomial.C 11 * Polynomial.X + Polynomial.C 11 * tPoly c +
    Polynomial.C 2 * coinsA.comp (nMaxPoly c) + tPoly c * jStepP + Polynomial.C 20
  Polynomial.C 40 * Polynomial.X +
    evalPolyBoundPoly (tPoly c) ((tPoly c).natDegree + 1) +
    evalPolyBoundPoly (blockCapPoly c) ((blockCapPoly c).natDegree + 1) +
    evalPolyBoundPoly (nMaxPoly c) ((nMaxPoly c).natDegree + 1) +
    evalPolyBoundPoly (sTrialsPoly c k) ((sTrialsPoly c k).natDegree + 1) +
    Polynomial.C 50 * nMaxPoly c +
    nMaxPoly c * nStepP + Polynomial.C 100

lemma invertProg_spec {f₁ : List Bool → List Bool} {T₁P O₁ : Polynomial ℕ}
    {f₂ : ℕ × List Bool × List Bool → List Bool} {T₂P O₂ : Polynomial ℕ}
    (hO₁ : ∀ s : List Bool, (f₁ s).length ≤ O₁.eval s.length)
    (hO₂ : ∀ a : ℕ × List Bool × List Bool, (f₂ a).length ≤ O₂.eval (encTuple a).length)
    (c k : ℕ) (coinsA : Polynomial ℕ) (p : ℕ × List Bool × List Bool) :
    ∃ S',
      SExecLe f₁ (fun m => T₁P.eval m) f₂ (fun m => T₂P.eval m) (invertProg c coinsA k)
        (initUserStacks (by decide : 2 ≤ 28) (encTuple p)) S'
        ((invTimePoly c k coinsA T₁P O₁ T₂P O₂).eval (encTuple p).length) ∧
      S' iOut = (invertFn f₁ c f₂ coinsA k p).map some := by
  rcases p with ⟨ℓ, y, r⟩
  let S0 := initUserStacks (by decide : 2 ≤ 28) (encTuple (ℓ, y, r))
  set L := (encTuple (ℓ, y, r)).length
  have hL_eq : L = ℓ + 1 + y.length + 1 + r.length := by
    simp [L, encTuple]; omega
  have hℓL : ℓ ≤ L := by omega
  have hyL : y.length ≤ L := by omega
  have hrL : r.length ≤ L := by omega
  have hS0 : ∀ q : Fin 28, q ≠ iIn → S0 q = [] := by
    intro q hq; simp [S0, initUserStacks, hq]
  have hS0In : S0 iIn = unary ℓ ++ none :: (y.map some ++ none :: r.map some) := by
    simp [S0, initUserStacks, encTuple, unary, List.append_assoc]
  -- 1. pSplitOnNone iIn iEll iFlag iT1
  have hp1 := pSplitOnNone_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
    (f₂ := f₂) (T₂ := fun m => T₂P.eval m)
    (src := iIn) (dst := iEll) (flag := iFlag) (tmp := iT1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (unary ℓ) (y.map some ++ none :: r.map some) S0
    (by intro a ha; simp [unary] at ha; simp [ha]) hS0In
    (hS0 iEll (by decide)) (hS0 iFlag (by decide)) (hS0 iT1 (by decide))
  let S1 := Function.update (Function.update S0 iIn (y.map some ++ none :: r.map some)) iEll (unary ℓ)
  -- 2. pSplitOnNone iIn iY iFlag iT1
  have hp2 := pSplitOnNone_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
    (f₂ := f₂) (T₂ := fun m => T₂P.eval m)
    (src := iIn) (dst := iY) (flag := iFlag) (tmp := iT1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (y.map some) (r.map some) S1
    (by intro a ha; rcases List.mem_map.mp ha with ⟨b, _, rfl⟩; simp)
    (by simp [S1, Fin.ext_iff])
    (by simp [S1, Fin.ext_iff, hS0 iY (by decide)])
    (by simp [S1, Fin.ext_iff, hS0 iFlag (by decide)])
    (by simp [S1, Fin.ext_iff, hS0 iT1 (by decide)])
  let S2 := Function.update (Function.update S1 iIn (r.map some)) iY (y.map some)
  -- 3. pCopy iIn iR iT1
  have hp3 := pCopy_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
    (f₂ := f₂) (T₂ := fun m => T₂P.eval m) (src := iIn) (dst := iR) (tmp := iT1)
    (by decide) (by decide) (by decide) S2 (by simp [S2, S1, Fin.ext_iff, hS0 iT1 (by decide)])
  have hS2In : S2 iIn = r.map some := by simp [S2, Fin.ext_iff]
  have hS2R : S2 iR = [] := by simp [S2, S1, Fin.ext_iff, hS0 iR (by decide)]
  rw [hS2In, hS2R, List.append_nil, List.length_map] at hp3
  let S3 := Function.update S2 iR (r.map some)
  by_cases hℓ0 : ℓ = 0
  · refine ⟨S3, ?_, ?_⟩
    · have hp4 : SExecLe f₁ (fun m => T₁P.eval m) f₂ (fun m => T₂P.eval m)
          (.branch iEll .nop (invBody c coinsA k) (invBody c coinsA k) (invBody c coinsA k)) S3 S3 2 :=
        SExecLe.branch_nil (by simp [S3, S2, S1, Fin.ext_iff, hℓ0]) (SExecLe.nop S3)
      refine (SExecLe.seq hp1 (SExecLe.seq hp2 (SExecLe.seq hp3 hp4))).mono ?_
      simp only [invTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, unary_length, List.length_map]
      omega
    · simp [S3, S2, S1, Fin.ext_iff, hS0 iOut (by decide), invertFn, hℓ0]
  · set t := tOf c ℓ
    set nLo := blockCap c ℓ
    set nHi := blockCap c (ℓ + 1)
    set sCnt := sTrials c k ℓ
    -- b1: tPoly
    have hb1 := pEvalPolyUnary_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
      (f₂ := f₂) (T₂ := fun m => T₂P.eval m) (tPoly c)
      (x := iEll) (dst := iT) (t1 := iBlk) (t2 := iFOut) (t3 := iT1) (t4 := iT2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (m := ℓ) S3
      (by simp [S3, S2, S1, Fin.ext_iff])
      (by simp [S3, S2, S1, Fin.ext_iff, hS0 iBlk (by decide)])
      (by simp [S3, S2, S1, Fin.ext_iff, hS0 iFOut (by decide)])
      (by simp [S3, S2, S1, Fin.ext_iff, hS0 iT1 (by decide)])
      (by simp [S3, S2, S1, Fin.ext_iff, hS0 iT2 (by decide)])
    have hS3T : S3 iT = [] := by simp [S3, S2, S1, Fin.ext_iff, hS0 iT (by decide)]
    rw [hS3T, List.append_nil, eval_tPoly] at hb1
    let S4 := Function.update S3 iT (unary t)
    -- b2: blockCapPoly
    have hb2 := pEvalPolyUnary_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
      (f₂ := f₂) (T₂ := fun m => T₂P.eval m) (blockCapPoly c)
      (x := iEll) (dst := iNLo) (t1 := iBlk) (t2 := iFOut) (t3 := iT1) (t4 := iT2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (m := ℓ) S4
      (by simp [S4, S3, S2, S1, Fin.ext_iff])
      (by simp [S4, S3, S2, S1, Fin.ext_iff, hS0 iBlk (by decide)])
      (by simp [S4, S3, S2, S1, Fin.ext_iff, hS0 iFOut (by decide)])
      (by simp [S4, S3, S2, S1, Fin.ext_iff, hS0 iT1 (by decide)])
      (by simp [S4, S3, S2, S1, Fin.ext_iff, hS0 iT2 (by decide)])
    have hS4NLo : S4 iNLo = [] := by simp [S4, S3, S2, S1, Fin.ext_iff, hS0 iNLo (by decide)]
    rw [hS4NLo, List.append_nil, eval_blockCapPoly] at hb2
    let S5 := Function.update S4 iNLo (unary nLo)
    -- b3: nMaxPoly
    have hb3 := pEvalPolyUnary_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
      (f₂ := f₂) (T₂ := fun m => T₂P.eval m) (nMaxPoly c)
      (x := iEll) (dst := iNHi) (t1 := iBlk) (t2 := iFOut) (t3 := iT1) (t4 := iT2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (m := ℓ) S5
      (by simp [S5, S4, S3, S2, S1, Fin.ext_iff])
      (by simp [S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iBlk (by decide)])
      (by simp [S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iFOut (by decide)])
      (by simp [S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iT1 (by decide)])
      (by simp [S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iT2 (by decide)])
    have hS5NHi : S5 iNHi = [] := by simp [S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iNHi (by decide)]
    rw [hS5NHi, List.append_nil, eval_nMaxPoly] at hb3
    let S6 := Function.update S5 iNHi (unary nHi)
    -- b4: pSubUnary iNHi iNLo iNRem iT1 iT2
    have hb4 := pSubUnary_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
      (f₂ := f₂) (T₂ := fun m => T₂P.eval m)
      (a := iNHi) (b := iNLo) (dst := iNRem) (tA := iT1) (tB := iT2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) S6
      (by simp [S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iT1 (by decide)])
      (by simp [S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iT2 (by decide)])
    have hS6NHi : S6 iNHi = unary nHi := by simp [S6]
    have hS6NLo : S6 iNLo = unary nLo := by simp [S6, S5, Fin.ext_iff]
    have hS6NRem : S6 iNRem = [] := by simp [S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iNRem (by decide)]
    rw [hS6NHi, hS6NLo, hS6NRem, unary_length, unary_length, List.append_nil] at hb4
    let S7 := Function.update S6 iNRem (unary (nHi - nLo))
    -- b5: sTrialsPoly
    have hb5 := pEvalPolyUnary_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
      (f₂ := f₂) (T₂ := fun m => T₂P.eval m) (sTrialsPoly c k)
      (x := iEll) (dst := iS) (t1 := iBlk) (t2 := iFOut) (t3 := iT1) (t4 := iT2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (m := ℓ) S7
      (by simp [S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff])
      (by simp [S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iBlk (by decide)])
      (by simp [S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iFOut (by decide)])
      (by simp [S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iT1 (by decide)])
      (by simp [S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iT2 (by decide)])
    have hS7S : S7 iS = [] := by simp [S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iS (by decide)]
    rw [hS7S, List.append_nil, eval_sTrialsPoly] at hb5
    let S8 := Function.update S7 iS (unary sCnt)
    -- b6: pCopy iNLo iN iT1
    have hb6 := pCopy_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
      (f₂ := f₂) (T₂ := fun m => T₂P.eval m) (src := iNLo) (dst := iN) (tmp := iT1)
      (by decide) (by decide) (by decide) S8
      (by simp [S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iT1 (by decide)])
    have hS8NLo : S8 iNLo = unary nLo := by simp [S8, S7, S6, S5, Fin.ext_iff]
    have hS8N : S8 iN = [] := by simp [S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iN (by decide)]
    rw [hS8NLo, hS8N, List.append_nil, unary_length] at hb6
    let S9 := Function.update S8 iN (unary nLo)
    -- b7: invNLoop
    set tB := (tPoly c).eval L
    set nB := (nMaxPoly c).eval L
    set sB := (sTrialsPoly c k).eval L
    set cAB := coinsA.eval nB
    have htB : t ≤ tB := by
      have : t = (tPoly c).eval ℓ := (eval_tPoly c ℓ).symm
      rw [this]; exact poly_eval_mono (tPoly c) hℓL
    have hnLo_le_nHi : nLo ≤ nHi := blockCap_mono c (Nat.le_succ ℓ)
    have hnHi_le : nHi ≤ nB := by
      have : nHi = (nMaxPoly c).eval ℓ := (eval_nMaxPoly c ℓ).symm
      rw [this]; exact poly_eval_mono (nMaxPoly c) hℓL
    have hsB : sCnt ≤ sB := by
      have : sCnt = (sTrialsPoly c k).eval ℓ := (eval_sTrialsPoly c k ℓ).symm
      rw [this]; exact poly_eval_mono (sTrialsPoly c k) hℓL
    have hb7 := invNLoop_spec (f₁ := f₁) (T₁P := T₁P) (O₁ := O₁)
      (f₂ := f₂) (T₂P := T₂P) (O₂ := O₂) (nLo := nLo) (nB := nB) hO₁ hO₂ coinsA
      hℓL hyL hrL htB hsB le_rfl (nHi - nLo) 0 [] S9 (by omega) (by simp)
      (by simp [S9, S8, S7, Fin.ext_iff])
      (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iD (by decide)])
      (by simp [S9]) (by simp [S9, S8, S7, S6, S5, S4, Fin.ext_iff])
      (by simp [S9, S8, Fin.ext_iff]) (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff])
      (by simp [S9, S8, S7, S6, S5, S4, S3, S2, Fin.ext_iff])
      (by simp [S9, S8, S7, S6, S5, S4, S3, Fin.ext_iff])
      (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iBest (by decide)])
      (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iCA (by decide)])
      (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iRCur (by decide)])
      (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iJ (by decide)])
      (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iJRem (by decide)])
      (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iSRem (by decide)])
      (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iMCnt (by decide)])
      (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iAcc (by decide)])
      (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iAIn (by decide)])
      (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iAOut (by decide)])
      (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iCand (by decide)])
      (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iFlag (by decide)])
      (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iBlk (by decide)])
      (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iFOut (by decide)])
      (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iT1 (by decide)])
      (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iT2 (by decide)])
    let outVal := runTrialsN f₁ f₂ coinsA ℓ t nLo sCnt y r (nHi - nLo) 0 []
    have hout_eq : outVal = invertFn f₁ c f₂ coinsA k (ℓ, y, r) := by
      simp [outVal, invertFn, hℓ0, t, nLo, nHi, sCnt]
    have hout_len : outVal.length ≤ L := by
      have haux : ∀ rem d best, best.length ≤ ℓ →
          (runTrialsN f₁ f₂ coinsA ℓ t nLo sCnt y r rem d best).length ≤ ℓ := by
        intro rem
        induction rem with
        | zero => intro d best hb; exact hb
        | succ rem ih =>
            intro d best hb
            simp only [runTrialsN]
            exact ih (d + 1) _ (runTrialsJ_snd_length_le f₁ f₂ ℓ t (nLo + d) d
              (coinsA.eval (nLo + d)) sCnt y t 0 r best hb)
      exact le_trans (haux (nHi - nLo) 0 [] (by simp)) hℓL
    let S10 := Function.update
      (Function.update
        (Function.update (Function.update S9 iNRem []) iD (unary (0 + (nHi - nLo))))
        iN (unary (nLo + 0 + (nHi - nLo))))
      iBest (outVal.map some)
    -- b8: pCopy iBest iOut iT1
    have hb8 := pCopy_spec (f₁ := f₁) (T₁ := fun m => T₁P.eval m)
      (f₂ := f₂) (T₂ := fun m => T₂P.eval m) (src := iBest) (dst := iOut) (tmp := iT1)
      (by decide) (by decide) (by decide) S10
      (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iT1 (by decide)])
    have hS10Best : S10 iBest = outVal.map some := by simp [S10]
    have hS10Out : S10 iOut = [] := by
      simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Fin.ext_iff, hS0 iOut (by decide)]
    rw [hS10Best, hS10Out, List.append_nil, List.length_map] at hb8
    let S11 := Function.update S10 iOut (outVal.map some)
    have hbody := SExecLe.seq hb1 (SExecLe.seq hb2 (SExecLe.seq hb3 (SExecLe.seq hb4
      (SExecLe.seq hb5 (SExecLe.seq hb6 (SExecLe.seq hb7 hb8))))))
    have hS3Ell : S3 iEll = some true :: unary (ℓ - 1) := by
      have hS3 : S3 iEll = unary ℓ := by simp [S3, S2, S1, Fin.ext_iff]
      have hsub : ℓ = (ℓ - 1) + 1 := by omega
      rw [hS3]; conv_lhs => rw [hsub]
      rfl
    have hp4 : SExecLe f₁ (fun m => T₁P.eval m) f₂ (fun m => T₂P.eval m)
        (.branch iEll .nop (invBody c coinsA k) (invBody c coinsA k) (invBody c coinsA k)) S3 S11 _ :=
      SExecLe.branch_true hS3Ell hbody
    refine ⟨S11, (SExecLe.seq hp1 (SExecLe.seq hp2 (SExecLe.seq hp3 hp4))).mono ?_,
      by simp [S11, hout_eq]⟩
    -- Polynomial time bound comparison
    have hpe1 := poly_eval_mono (evalPolyBoundPoly (tPoly c) ((tPoly c).natDegree + 1)) hℓL
    have hpe2 := poly_eval_mono (evalPolyBoundPoly (blockCapPoly c) ((blockCapPoly c).natDegree + 1)) hℓL
    have hpe3 := poly_eval_mono (evalPolyBoundPoly (nMaxPoly c) ((nMaxPoly c).natDegree + 1)) hℓL
    have hpe4 := poly_eval_mono (evalPolyBoundPoly (sTrialsPoly c k) ((sTrialsPoly c k).natDegree + 1)) hℓL
    have hmul_rem :
        (nHi - nLo) * ((evalPolyBoundPoly coinsA (coinsA.natDegree + 1)).eval nB +
          11 * L + 11 * tB + 2 * cAB +
          tB * (9 * sB + sB * (invBuildBound L tB nB cAB
              (20 * L + 8 * O₁.eval L + T₁P.eval L + 15)
              (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3) +
            invEvalBound L tB
              (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3)
              (O₁.eval L) (T₁P.eval L)
              (O₂.eval (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3))
              (T₂P.eval (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3)) + 2) + 8) + 20) ≤
        nB * ((evalPolyBoundPoly coinsA (coinsA.natDegree + 1)).eval nB +
          11 * L + 11 * tB + 2 * cAB +
          tB * (9 * sB + sB * (invBuildBound L tB nB cAB
              (20 * L + 8 * O₁.eval L + T₁P.eval L + 15)
              (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3) +
            invEvalBound L tB
              (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3)
              (O₁.eval L) (T₁P.eval L)
              (O₂.eval (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3))
              (T₂P.eval (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3)) + 2) + 8) + 20) :=
      Nat.mul_le_mul_right _ (by omega)
    have hPolyEval :
        (invTimePoly c k coinsA T₁P O₁ T₂P O₂).eval L =
        40 * L +
          (evalPolyBoundPoly (tPoly c) ((tPoly c).natDegree + 1)).eval L +
          (evalPolyBoundPoly (blockCapPoly c) ((blockCapPoly c).natDegree + 1)).eval L +
          (evalPolyBoundPoly (nMaxPoly c) ((nMaxPoly c).natDegree + 1)).eval L +
          (evalPolyBoundPoly (sTrialsPoly c k) ((sTrialsPoly c k).natDegree + 1)).eval L +
          50 * nB +
          nB * ((evalPolyBoundPoly coinsA (coinsA.natDegree + 1)).eval nB +
            11 * L + 11 * tB + 2 * cAB +
            tB * (9 * sB + sB * (invBuildBound L tB nB cAB
                (20 * L + 8 * O₁.eval L + T₁P.eval L + 15)
                (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3) +
              invEvalBound L tB
                (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3)
                (O₁.eval L) (T₁P.eval L)
                (O₂.eval (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3))
                (T₂P.eval (3 * nB + cAB + tB * (2 * O₁.eval L + 2 * L + 2) + 3)) + 2) + 8) + 20) +
          100 := by
      simp only [invTimePoly, invTrialPoly, encBPoly, blkBPoly, invBuildBound, invEvalBound,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_X,
        Polynomial.eval_C, tB, nB, sB, cAB]
    rw [hPolyEval]
    dsimp only [cAB] at hmul_rem ⊢
    simp only [unary_length, List.length_map] at *
    omega

theorem invertFn_polyTime (f : List Bool → List Bool) (c : ℕ)
    (A : ℕ × List Bool × List Bool → List Bool) (coinsA : Polynomial ℕ) (k : ℕ)
    (hf : Nonempty (TM2ComputableInPolyTime id id f))
    (hA : Nonempty (TM2ComputableInPolyTime encTuple id A)) :
    Nonempty (TM2ComputableInPolyTime encTuple id (invertFn f c A coinsA k)) := by
  rcases hf with ⟨hM₁⟩
  rcases hA with ⟨hM₂⟩
  refine ⟨compileToPolyTime (by decide : 2 ≤ 28) encTuple id hM₁ hM₂ (invertProg c coinsA k)
    (invertFn f c A coinsA k)
    (invTimePoly c k coinsA hM₁.time (tmOutputPoly hM₁) hM₂.time (tmOutputPoly hM₂)) ?_⟩
  intro p
  obtain ⟨S', ⟨t, ht, htle⟩, hout⟩ :=
    invertProg_spec (f₁ := f) (T₁P := hM₁.time) (O₁ := tmOutputPoly hM₁)
      (f₂ := A) (T₂P := hM₂.time) (O₂ := tmOutputPoly hM₂)
      (tmOutput_length_le hM₁) (tmOutput_length_le hM₂) c k coinsA p
  have hmap : (encTuple p).map id = encTuple p := List.map_id _
  rw [hmap]
  exact ⟨S', t, ht, hout, htle⟩

end YaoInvPoly


/-! ## Top-Level Public API, Headline Theorem, and Concrete Witness -/

/-- Yao's direct-product amplified function `gFn f c`. -/
abbrev gFn (f : List Bool → List Bool) (c : ℕ) (x : List Bool) : List Bool :=
  YaoOWF.gFn f c x

/-- Unambiguous block recovery: any collision `gFn f c x' = gFn f c x` on inputs with positive
block size preserves input length and matches `f` on every block. -/
theorem gFn_eq_implies_blocks_eq (f : List Bool → List Bool) (c : ℕ)
    {x x' : List Bool} (hℓ : 0 < YaoOWF.ℓOf c x.length) (heq : gFn f c x' = gFn f c x) :
    x'.length = x.length ∧
      ∀ j < YaoOWF.tOf c (YaoOWF.ℓOf c x.length),
        f (YaoOWF.block (YaoOWF.ℓOf c x.length) j x') =
          f (YaoOWF.block (YaoOWF.ℓOf c x.length) j x) :=
  YaoOWF.gFn_eq_implies_blocks_eq f c hℓ heq

/-- If `f` is computable in deterministic polynomial time, then so is the amplified function
`gFn f c`. -/
theorem gFn_polyTime (f : List Bool → List Bool) (c : ℕ)
    (hf : Nonempty (Turing.TM2ComputableInPolyTime id id f)) :
    Nonempty (Turing.TM2ComputableInPolyTime id id (gFn f c)) :=
  YaoGPoly.gFn_polyTime f c hf

/-- Full Yao security reduction: if `f` is weakly one-way against `invertFn f c A coinsA k`,
then `gFn f c` is strongly one-way against `(A, coinsA)`. -/
theorem yao_security (f : List Bool → List Bool) (c : ℕ)
    (A : ℕ × List Bool × List Bool → List Bool) (coinsA : Polynomial ℕ) (k : ℕ)
    (hweak_inv :
      ∃ N : ℕ, ∀ ℓ ≥ N,
        1 / (ℓ : ℚ) ^ c ≤
          ((Finset.univ.filter fun z : (Fin ℓ → Bool) × (Fin ((YaoOWF.coinsFPoly c k coinsA).eval ℓ) → Bool) =>
            let y := f (List.ofFn z.1)
            f (YaoOWF.invertFn f c A coinsA k (ℓ, y, List.ofFn z.2)) ≠ y).card : ℚ) /
            (2 : ℚ) ^ (ℓ + (YaoOWF.coinsFPoly c k coinsA).eval ℓ)) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      ((Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coinsA.eval n) → Bool) =>
        let y := gFn f c (List.ofFn z.1)
        gFn f c (A (n, y, List.ofFn z.2)) = y).card : ℚ) / (2 : ℚ) ^ (n + coinsA.eval n) <
        1 / (n : ℚ) ^ k :=
  YaoOWF.yao_security f c A coinsA k hweak_inv

/-- **Yao's Weak-to-Strong One-Way Function Amplification Theorem (1982)**:
Every weak one-way function `f` with inverse-polynomial hardness exponent `c` amplifies to a
strong one-way function `g = gFn f c`. -/
theorem yao_weak_to_strong_owf : ∀ f c, IsWeakOWF f c → ∃ g, IsStrongOWF g := by
  rintro f c ⟨hf, hweak⟩
  refine ⟨gFn f c, gFn_polyTime f c hf, ?_⟩
  intro A coinsA hA k
  have hinv_poly : Nonempty (Turing.TM2ComputableInPolyTime enc id
      (YaoOWF.invertFn f c A coinsA k)) :=
    YaoInvPoly.invertFn_polyTime f c A coinsA k hf hA
  have hweak_inv := hweak (YaoOWF.invertFn f c A coinsA k) (YaoOWF.coinsFPoly c k coinsA) hinv_poly
  exact yao_security f c A coinsA k hweak_inv

/-- Concrete expressivity witness: on `c = 0` and input `[true, false]` (so `n = 2`, `ℓ = 1`,
`t = 2`), `gFn id 0` computes unary `1^2 0` followed by self-delimiting encodings of the two
1-bit blocks `[true]` and `[false]`. -/
theorem gFn_id_zero_witness :
    gFn id 0 [true, false] =
      [true, true, false, true, true, false, false, true, false, false, false] := by
  decide

end ComplexityTheory.YaoOWFAmplification
