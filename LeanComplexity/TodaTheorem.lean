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

public import LeanComplexity.ValiantVazirani
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Toda's Theorem (`PH ⊆ P^{#P[1]}`)

This module formalizes Seinosuke Toda's (1991) landmark theorem that the entire Polynomial
Hierarchy is contained in deterministic polynomial time with a single `#P` oracle query:
$$\mathsf{PH} \subseteq \mathsf{BP} \cdot \oplus\mathsf{P} \subseteq \mathsf{P}^{\#\mathsf{P}[1]}.$$

## Structure

1. **Toda's Polynomial & Modulus-Amplification Tower (Toda 1991, Lemma 2.2):**
   - `todaPoly (x : ℕ) := 3 * x ^ 4 + 4 * x ^ 3` (all nonnegative coefficients, enabling direct
     `#P` simulation without subtraction) and its `m`-fold iterate `todaIter m x`.
   - Exact divisibility lifting (`todaPoly_dvd_zero`, `todaPoly_succ_dvd`) and iterated congruence
     lifting (`todaIter_even`, `todaIter_odd`, `todaIter_modEq_zero`, `todaIter_modEq_sub_one`):
     `x % 2 = 0 → todaIter m x ≡ 0 [MOD 2^(2^m)]` and
     `x % 2 = 1 → todaIter m x ≡ 2^(2^m) - 1 [MOD 2^(2^m)]`.
   - Companion signed Toda polynomials over `ℤ` (`todaPolyInt x := 4 * x ^ 3 - 3 * x ^ 4` and
     `todaPolyDeg3 x := 3 * x ^ 2 - 2 * x ^ 3`) preserving `{0, 1}` modulo `2^(2*k)`.
2. **Concrete `TodaTree` Witness Representation & Finite `#P` Counting Algebra:**
   - Exact `4`-ary witness trees `TodaTree wLen d` of bit-length `todaTreeLen wLen d = 4^d * (wLen + 1) - 1`
     with an explicit bitstring bijection `todaTreeEquiv` and exact count `card_validTodaTree`
     equal to `todaIter d #{w | P w = true}`.
   - Exact finite witness-space closures for complement, sum, product, indexed OR-of-parities
     `1 + ∏ a, (1 + c a)`, and parity flattening (`⊕ · ⊕ = ⊕`).
3. **Valiant–Vazirani Parity Isolation, Exponential Amplification & Quantifier Switching:**
   - Uniform row-restriction projection `restrictHash` built on `LeanComplexity.ValiantVazirani`.
   - `valiant_vazirani_parity_amplified`: one-sided exponentially amplified (`≤ 2^(-q)`) parity
     isolation using `t = 6 * q` independent affine `𝔽₂` hashes.
   - Exact integer union bounds for switching `∃`/`BP`, `⊕`/`BP`, and `BP`/`BP`.
4. **Finite Single-Query `#P` Extraction Core:**
   - `toda_sum_dvd`, `toda_exact_recovery`, `toda_threshold_extraction`: given a `BP · ⊕P`
     predicate with error `≤ 1/4` over `r` random bits, `m = Nat.log 2 r + 1`, and
     `S = ∑ y, todaIter m (count y)`, the exact number of accepting random strings `k` is
     recovered via `k = (2^(2^m) - S % 2^(2^m)) % 2^(2^m)`, deciding the target bit cleanly.
5. **Complexity Classes (`TodaPolyClass`, `PH`, `SharpP`, `ParityP`, `BP`, `BPExp`, `PSharpP1`),
   Toda Part 1 (`ph_subset_bp_parityP`), Toda Part 2 (`bp_parityP_subset_pSharpP1`), and
   Headline Theorem (`toda_theorem`: `PH ⊆ P^{#P[1]}`).**

## References

- Seinosuke Toda, *PP is as hard as the polynomial-time hierarchy*, SIAM Journal on Computing,
  20(5):865–877, 1991 (FOCS 1989).
- Leslie G. Valiant and Vijay V. Vazirani, *NP is as easy as detecting unique solutions*,
  Theoretical Computer Science, 47(1):85–93, 1986.
- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009 (Chapter 17, Theorems 17.14 & 17.18).
-/

@[expose] public section

namespace ComplexityTheory.TodaTheorem

/-!
## Section 1: Toda's Polynomial & Modulus-Amplification Tower (Toda 1991, Lemma 2.2)
-/

/-- Toda's nonnegative modulus-amplifying polynomial `P(x) = 3 x⁴ + 4 x³`.
All coefficients are nonnegative so `#P` can evaluate `todaPoly (f x)` directly without
subtraction, mapping `0 (mod 2^k) ↦ 0 (mod 2^(2k))` and `-1 (mod 2^k) ↦ -1 (mod 2^(2k))`. -/
def todaPoly (x : ℕ) : ℕ :=
  3 * x ^ 4 + 4 * x ^ 3

/-- The `m`-fold iteration of Toda's polynomial: `todaIter 0 x = x`,
`todaIter (m + 1) x = todaPoly (todaIter m x)`. -/
def todaIter : ℕ → ℕ → ℕ
  | 0, x => x
  | m + 1, x => todaPoly (todaIter m x)

@[simp]
theorem todaIter_zero (x : ℕ) : todaIter 0 x = x := rfl

@[simp]
theorem todaIter_succ (m x : ℕ) : todaIter (m + 1) x = todaPoly (todaIter m x) := rfl

/-- Strong zero-lifting for `todaPoly`: if `2^k ∣ x`, then `2^(3*k) ∣ todaPoly x`. -/
theorem todaPoly_dvd_zero_cube {k x : ℕ} (h : 2 ^ k ∣ x) :
    2 ^ (3 * k) ∣ todaPoly x := by
  rcases h with ⟨q, rfl⟩
  refine ⟨3 * 2 ^ k * q ^ 4 + 4 * q ^ 3, ?_⟩
  unfold todaPoly
  have h4 : (2 ^ k * q) ^ 4 = 2 ^ (3 * k) * (2 ^ k * q ^ 4) := by
    rw [mul_pow, show (2 ^ k) ^ 4 = 2 ^ (3 * k) * 2 ^ k by
      rw [← pow_mul, ← pow_add]; congr 1; omega]
    ring
  have h3 : (2 ^ k * q) ^ 3 = 2 ^ (3 * k) * q ^ 3 := by
    rw [mul_pow, ← pow_mul, mul_comm k 3]
  rw [h4, h3]
  ring

/-- Zero-lifting for `todaPoly` (Toda 1991, Lemma 2.2, zero case):
if `2^k ∣ x`, then `2^(2*k) ∣ todaPoly x`. -/
theorem todaPoly_dvd_zero {k x : ℕ} (h : 2 ^ k ∣ x) :
    2 ^ (2 * k) ∣ todaPoly x := by
  exact dvd_trans (Nat.pow_dvd_pow 2 (by omega : 2 * k ≤ 3 * k)) (todaPoly_dvd_zero_cube h)

/-- Algebraic factorization over `ℤ` underlying the `-1` fixed-point lift of `todaPoly`. -/
theorem todaPoly_add_one_factor_int (x : ℤ) :
    3 * x ^ 4 + 4 * x ^ 3 + 1 = (x + 1) ^ 2 * (3 * x ^ 2 - 2 * x + 1) := by
  ring

/-- Minus-one lifting for `todaPoly` (Toda 1991, Lemma 2.2, odd/`-1` case):
if `2^k ∣ x + 1`, then `2^(2*k) ∣ todaPoly x + 1`. -/
theorem todaPoly_succ_dvd {k x : ℕ} (h : 2 ^ k ∣ x + 1) :
    2 ^ (2 * k) ∣ todaPoly x + 1 := by
  have hInt : ((2 ^ k : ℕ) : ℤ) ∣ ((x : ℤ) + 1) := by
    exact_mod_cast h
  rcases hInt with ⟨q, hq⟩
  have hSq : ((2 ^ (2 * k) : ℕ) : ℤ) ∣ ((todaPoly x + 1 : ℕ) : ℤ) := by
    refine ⟨q ^ 2 * (3 * (x : ℤ) ^ 2 - 2 * (x : ℤ) + 1), ?_⟩
    have hCast : ((todaPoly x + 1 : ℕ) : ℤ) = 3 * (x : ℤ) ^ 4 + 4 * (x : ℤ) ^ 3 + 1 := by
      unfold todaPoly
      push_cast
      ring
    have hPow : ((2 ^ (2 * k) : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) ^ 2 := by
      push_cast
      rw [← pow_mul, mul_comm 2 k]
    rw [hCast, todaPoly_add_one_factor_int, hq, hPow]
    ring
  exact Int.ofNat_dvd.mp hSq

/-- Iterated Toda modulus amplification (even case):
if `x % 2 = 0`, then `2^(2^m) ∣ todaIter m x`. -/
theorem todaIter_even (m : ℕ) {x : ℕ} (hx : x % 2 = 0) :
    2 ^ (2 ^ m) ∣ todaIter m x := by
  induction m with
  | zero =>
    simpa [todaIter] using Nat.dvd_of_mod_eq_zero hx
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by
      rw [pow_succ, mul_comm]
    rw [todaIter_succ, hpow]
    exact todaPoly_dvd_zero ih

/-- Iterated Toda modulus amplification (odd case):
if `x % 2 = 1`, then `2^(2^m) ∣ todaIter m x + 1`. -/
theorem todaIter_odd (m : ℕ) {x : ℕ} (hx : x % 2 = 1) :
    2 ^ (2 ^ m) ∣ todaIter m x + 1 := by
  induction m with
  | zero =>
    have hmod : (x + 1) % 2 = 0 := by omega
    simpa [todaIter] using Nat.dvd_of_mod_eq_zero hmod
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by
      rw [pow_succ, mul_comm]
    rw [todaIter_succ, hpow]
    exact todaPoly_succ_dvd ih

/-- Congruence form of `todaIter_even`: `x % 2 = 0 → todaIter m x ≡ 0 [MOD 2^(2^m)]`. -/
theorem todaIter_modEq_zero (m : ℕ) {x : ℕ} (hx : x % 2 = 0) :
    todaIter m x ≡ 0 [MOD 2 ^ (2 ^ m)] := by
  rw [Nat.modEq_zero_iff_dvd]
  exact todaIter_even m hx

/-- Congruence form of `todaIter_odd`: `x % 2 = 1 → todaIter m x ≡ 2^(2^m) - 1 [MOD 2^(2^m)]`. -/
theorem todaIter_modEq_sub_one (m : ℕ) {x : ℕ} (hx : x % 2 = 1) :
    todaIter m x ≡ 2 ^ (2 ^ m) - 1 [MOD 2 ^ (2 ^ m)] := by
  have hdvd := todaIter_odd m hx
  have hMpos : 1 ≤ 2 ^ (2 ^ m) := Nat.one_le_pow _ _ (by decide)
  rcases hdvd with ⟨q, hq⟩
  have hqpos : 1 ≤ q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hq
    omega
  have hEq : todaIter m x = 2 ^ (2 ^ m) * (q - 1) + (2 ^ (2 ^ m) - 1) := by
    have h1 : 2 ^ (2 ^ m) * q = 2 ^ (2 ^ m) * (q - 1) + 2 ^ (2 ^ m) := by
      rw [← mul_add_one]
      congr 1
      omega
    omega
  rw [Nat.ModEq, hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 ^ (2 ^ m) - 1 < 2 ^ (2 ^ m))]

/-- Companion signed Toda polynomial `4 x³ - 3 x⁴` over `ℤ`, lifting `{0, 1}` modulo `2^k`
to `{0, 1}` modulo `2^(2*k)`. -/
def todaPolyInt (x : ℤ) : ℤ :=
  4 * x ^ 3 - 3 * x ^ 4

/-- Degree-3 signed modulus-amplifying polynomial `3 x² - 2 x³` over `ℤ`, also doubling the
2-adic precision `k ↦ 2k` on `{0, 1}`. -/
def todaPolyDeg3 (x : ℤ) : ℤ :=
  3 * x ^ 2 - 2 * x ^ 3

theorem todaPolyInt_dvd_zero {k : ℕ} {x : ℤ} (h : (2 ^ k : ℤ) ∣ x) :
    (2 ^ (2 * k) : ℤ) ∣ todaPolyInt x := by
  rcases h with ⟨q, rfl⟩
  refine ⟨(2 ^ k : ℤ) * (4 * q ^ 3 - 3 * (2 ^ k : ℤ) * q ^ 4), ?_⟩
  unfold todaPolyInt
  have hpow : (2 ^ (2 * k) : ℤ) = (2 ^ k : ℤ) ^ 2 := by
    rw [← pow_mul, mul_comm 2 k]
  rw [hpow]
  ring

theorem todaPolyInt_dvd_one {k : ℕ} {x : ℤ} (h : (2 ^ k : ℤ) ∣ x - 1) :
    (2 ^ (2 * k) : ℤ) ∣ todaPolyInt x - 1 := by
  rcases h with ⟨q, hq⟩
  have hx : x = 1 + (2 ^ k : ℤ) * q := by linarith
  refine ⟨-q ^ 2 * (3 * x ^ 2 + 2 * x + 1), ?_⟩
  have hfac : todaPolyInt x - 1 = -(x - 1) ^ 2 * (3 * x ^ 2 + 2 * x + 1) := by
    unfold todaPolyInt; ring
  have hpow : (2 ^ (2 * k) : ℤ) = (2 ^ k : ℤ) ^ 2 := by
    rw [← pow_mul, mul_comm 2 k]
  rw [hfac, hq, hpow]
  ring

theorem todaPolyDeg3_dvd_zero {k : ℕ} {x : ℤ} (h : (2 ^ k : ℤ) ∣ x) :
    (2 ^ (2 * k) : ℤ) ∣ todaPolyDeg3 x := by
  rcases h with ⟨q, rfl⟩
  refine ⟨q ^ 2 * (3 - 2 * (2 ^ k : ℤ) * q), ?_⟩
  unfold todaPolyDeg3
  have hpow : (2 ^ (2 * k) : ℤ) = (2 ^ k : ℤ) ^ 2 := by
    rw [← pow_mul, mul_comm 2 k]
  rw [hpow]
  ring

theorem todaPolyDeg3_dvd_one {k : ℕ} {x : ℤ} (h : (2 ^ k : ℤ) ∣ x - 1) :
    (2 ^ (2 * k) : ℤ) ∣ todaPolyDeg3 x - 1 := by
  rcases h with ⟨q, hq⟩
  refine ⟨-q ^ 2 * (2 * x + 1), ?_⟩
  have hfac : todaPolyDeg3 x - 1 = -(x - 1) ^ 2 * (2 * x + 1) := by
    unfold todaPolyDeg3; ring
  have hpow : (2 ^ (2 * k) : ℤ) = (2 ^ k : ℤ) ^ 2 := by
    rw [← pow_mul, mul_comm 2 k]
  rw [hfac, hq, hpow]
  ring

/-!
## Section 2: Bitstring Combinators, `TodaTree` Witnesses & Finite `#P` Counting Algebra
-/

/-- Prefix-free double-bit encoding of a bitstring: each bit `b` becomes `[true, b]`. -/
def encodeChunk (l : List Bool) : List Bool :=
  l.flatMap fun b => [true, b]

/-- Concrete injective linear-length pairing of two bitstrings:
`pairBits x y = encodeChunk x ++ [false, false] ++ y`. -/
def pairBits (x y : List Bool) : List Bool :=
  encodeChunk x ++ [false, false] ++ y

/-- Total left inverse of `pairBits`. -/
def unpairBits : List Bool → List Bool × List Bool
  | true :: b :: rest =>
      let p := unpairBits rest
      (b :: p.1, p.2)
  | false :: false :: rest => ([], rest)
  | rest => ([], rest)

theorem encodeChunk_length (l : List Bool) : (encodeChunk l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    simp [encodeChunk] at ih ⊢
    omega

theorem pairBits_length (x y : List Bool) :
    (pairBits x y).length = 2 * x.length + 2 + y.length := by
  simp [pairBits, encodeChunk_length]
  omega

@[simp]
theorem unpairBits_pairBits (x y : List Bool) : unpairBits (pairBits x y) = (x, y) := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    change unpairBits (true :: b :: pairBits bs y) = (b :: bs, y)
    simp [unpairBits, ih]

theorem unpairBits_fst_length_le (z : List Bool) : (unpairBits z).1.length ≤ z.length := by
  match z with
  | [] => simp [unpairBits]
  | [b] => cases b <;> simp [unpairBits]
  | true :: b :: rest =>
      have ih := unpairBits_fst_length_le rest
      simp only [unpairBits, List.length_cons]
      omega
  | false :: false :: rest => simp [unpairBits]
  | false :: true :: rest => simp [unpairBits]

theorem unpairBits_snd_length_le (z : List Bool) : (unpairBits z).2.length ≤ z.length := by
  match z with
  | [] => simp [unpairBits]
  | [b] => cases b <;> simp [unpairBits]
  | true :: b :: rest =>
      have ih := unpairBits_snd_length_le rest
      simp only [unpairBits, List.length_cons]
      omega
  | false :: false :: rest =>
      simp only [unpairBits, List.length_cons]
      omega
  | false :: true :: rest => simp [unpairBits]

/-- Convert a list of booleans to a fixed-length vector, padding missing entries with `false`. -/
def listToVec (n : ℕ) (l : List Bool) : Fin n → Bool :=
  fun i => l.getD i.1 false

@[simp]
theorem listToVec_ofFn {n : ℕ} (v : Fin n → Bool) : listToVec n (List.ofFn v) = v := by
  funext i
  simp [listToVec, List.getD_eq_getElem?_getD]

theorem listToVec_ofFn_congr {a b : ℕ} (h : a = b) (v : Fin a → Bool) :
    listToVec b (List.ofFn v) = (Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)) v := by
  subst h
  simp

theorem listToVec_ofFn_congr_symm {a b : ℕ} (h : a = b) (v : Fin b → Bool) :
    listToVec b (List.ofFn ((Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)).symm v)) = v := by
  subst h
  simp

/-- Little-endian binary encoding of a natural number as a bitstring. -/
def natToBits : ℕ → List Bool
  | 0 => []
  | n + 1 => decide ((n + 1) % 2 = 1) :: natToBits ((n + 1) / 2)
termination_by n => n

/-- Little-endian binary decoding of a bitstring into a natural number. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: rest => (if b then 1 else 0) + 2 * bitsToNat rest

@[simp]
theorem bitsToNat_natToBits (n : ℕ) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [natToBits, bitsToNat]
    | m + 1 =>
      rw [natToBits, bitsToNat, ih ((m + 1) / 2) (by omega)]
      by_cases hodd : (m + 1) % 2 = 1
      · simp [hodd]; omega
      · simp [hodd]; omega

theorem natToBits_length_le {n k : ℕ} (h : n < 2 ^ k) : (natToBits n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    subst hn
    simp [natToBits]
  | succ k ih =>
    match n with
    | 0 => simp [natToBits]
    | m + 1 =>
      rw [natToBits, List.length_cons]
      have hdiv : (m + 1) / 2 < 2 ^ k := by
        rw [pow_succ] at h
        omega
      have := ih hdiv
      omega

/-- Monotonicity of polynomial evaluation over `ℕ`. -/
theorem poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- Complement of a Boolean-valued language. -/
def complLang (L : List Bool → Bool) : List Bool → Bool :=
  fun x => !(L x)

@[simp]
theorem complLang_apply (L : List Bool → Bool) (x : List Bool) :
    complLang L x = !(L x) := rfl

@[simp]
theorem complLang_complLang (L : List Bool → Bool) :
    complLang (complLang L) = L := by
  funext x
  simp [complLang]

/-! ### Exact Bijections on Fixed-Length Bit Vectors -/

/-- Equivalence between `Bool` and `ZMod 2`. -/
def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> decide
  right_inv z := by
    match z with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

/-- Coordinatewise equivalence `(Fin n → Bool) ≃ (Fin n → ZMod 2)`. -/
def vecBoolEquivZMod2 (n : ℕ) : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
  Equiv.piCongrRight fun _ => boolEquivZMod2

/-- Exact concatenation equivalence `(Fin a → Bool) × (Fin b → Bool) ≃ (Fin (a + b) → Bool)`. -/
def addBitsEquiv (a b : ℕ) : (Fin a → Bool) × (Fin b → Bool) ≃ (Fin (a + b) → Bool) where
  toFun p i :=
    if h : i.1 < a then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - a, by omega⟩
  invFun v :=
    (fun i => v ⟨i.1, by omega⟩, fun j => v ⟨a + j.1, by omega⟩)
  left_inv p := by
    ext i
    · simp
    · simp
  right_inv v := by
    funext i
    by_cases h : i.1 < a
    · simp [h]
    · simp only [dif_neg h]
      congr 1
      apply Fin.ext
      dsimp
      omega

/-- Exact block-flattening equivalence `(Fin a → Fin b → Bool) ≃ (Fin (a * b) → Bool)`. -/
def mulBitsEquiv (a b : ℕ) : (Fin a → Fin b → Bool) ≃ (Fin (a * b) → Bool) where
  toFun fs idx :=
    if hb : 0 < b then
      fs ⟨idx.1 / b, Nat.div_lt_of_lt_mul (calc idx.1 < a * b := idx.2
        _ = b * a := mul_comm a b)⟩
         ⟨idx.1 % b, Nat.mod_lt idx.1 hb⟩
    else
      False.elim (by
        have hb0 : b = 0 := Nat.eq_zero_of_not_pos hb
        have := idx.2
        simp [hb0] at this)
  invFun v i j := v ⟨i.1 * b + j.1, by
    calc i.1 * b + j.1 < i.1 * b + b := Nat.add_lt_add_left j.2 _
      _ = (i.1 + 1) * b := by ring
      _ ≤ a * b := Nat.mul_le_mul_right b i.2⟩
  left_inv fs := by
    funext i j
    have hb : 0 < b := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 j)
    simp only [dif_pos hb]
    have hDiv : (i.1 * b + j.1) / b = i.1 := by
      rw [mul_comm i.1 b, Nat.mul_add_div hb, Nat.div_eq_of_lt j.2, add_zero]
    have hMod : (i.1 * b + j.1) % b = j.1 := by
      rw [mul_comm i.1 b, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    congr 1 <;> apply Fin.ext <;> assumption
  right_inv v := by
    funext idx
    have hb : 0 < b := by
      by_contra h
      have hb0 : b = 0 := Nat.eq_zero_of_not_pos h
      have := idx.2
      simp [hb0] at this
    simp only [dif_pos hb]
    congr 1
    apply Fin.ext
    dsimp
    have hEq := Nat.div_add_mod idx.1 b
    linarith [mul_comm b (idx.1 / b)]

/-- Exact 3-bit equivalence `Fin 8 ≃ (Fin 3 → Bool)`. -/
def fin8EquivBits : Fin 8 ≃ (Fin 3 → Bool) where
  toFun c i :=
    match i.1 with
    | 0 => decide (c.1 % 2 = 1)
    | 1 => decide ((c.1 / 2) % 2 = 1)
    | _ => decide ((c.1 / 4) % 2 = 1)
  invFun v :=
    ⟨(if v 0 then 1 else 0) + 2 * (if v 1 then 1 else 0) + 4 * (if v 2 then 1 else 0), by
      cases v 0 <;> cases v 1 <;> cases v 2 <;> decide⟩
  left_inv c := by fin_cases c <;> decide
  right_inv v := by
    funext i
    fin_cases i <;> cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> simp [h0, h1, h2]

@[simp]
theorem fin8EquivBits_zero : fin8EquivBits 0 = fun _ => false := by
  funext i
  fin_cases i <;> decide

/-- Exact bitstring encoding of an affine `𝔽₂` hash function `AffineHash n K`. -/
def affineHashEquivRows (n K : ℕ) :
    AffineHash n K ≃ (Fin K → Fin (n + 1) → Bool) where
  toFun h i j :=
    if hj : j.1 < n then boolEquivZMod2.symm (h.1 i ⟨j.1, hj⟩)
    else boolEquivZMod2.symm (h.2 i)
  invFun f :=
    (fun i j => boolEquivZMod2 (f i ⟨j.1, Nat.lt_succ_of_lt j.2⟩),
     fun i => boolEquivZMod2 (f i ⟨n, Nat.lt_succ_self n⟩))
  left_inv h := by
    rcases h with ⟨A, b⟩
    refine Prod.ext ?_ ?_
    · ext i j
      simp [j.2]
    · ext i
      simp
  right_inv f := by
    funext i j
    by_cases hj : j.1 < n
    · simp [hj]
    · have hjEq : j = ⟨n, Nat.lt_succ_self n⟩ := by
        apply Fin.ext
        dsimp
        omega
      subst hjEq
      simp

/-- Exact bitstring equivalence `AffineHash n K ≃ (Fin (K * (n + 1)) → Bool)`. -/
def affineHashEquivBits (n K : ℕ) :
    AffineHash n K ≃ (Fin (K * (n + 1)) → Bool) :=
  (affineHashEquivRows n K).trans (mulBitsEquiv K (n + 1))

/-! ### Exact `TodaTree` Witness Representation for `todaIter d` -/

/-- Exact bit-length of a depth-`d` Toda witness tree whose leaves have `wLen` bits. -/
def todaTreeLen (wLen : ℕ) : ℕ → ℕ
  | 0 => wLen
  | d + 1 => 3 + 4 * todaTreeLen wLen d

/-- Closed-form bit-length formula: `todaTreeLen wLen d + 1 = 4^d * (wLen + 1)`. -/
theorem todaTreeLen_succ_eq (wLen d : ℕ) :
    todaTreeLen wLen d + 1 = 4 ^ d * (wLen + 1) := by
  induction d with
  | zero => simp [todaTreeLen]
  | succ d ih =>
    unfold todaTreeLen
    calc 3 + 4 * todaTreeLen wLen d + 1
        = 4 * (todaTreeLen wLen d + 1) := by ring
      _ = 4 * (4 ^ d * (wLen + 1)) := by rw [ih]
      _ = 4 ^ (d + 1) * (wLen + 1) := by rw [pow_succ]; ring

theorem todaTreeLen_le (wLen d : ℕ) :
    todaTreeLen wLen d ≤ 4 ^ d * (wLen + 1) := by
  have := todaTreeLen_succ_eq wLen d
  omega

/-- Concrete `4`-ary witness tree of depth `d` representing `todaIter d (count P)`. -/
inductive TodaTree (wLen : ℕ) : ℕ → Type
  | leaf (w : Fin wLen → Bool) : TodaTree wLen 0
  | node {d : ℕ} (tag : Fin 8) (ch : Fin 4 → TodaTree wLen d) : TodaTree wLen (d + 1)

/-- Explicit decidable equality on `TodaTree wLen d`. -/
instance instDecidableEqTodaTree (wLen : ℕ) : ∀ d : ℕ, DecidableEq (TodaTree wLen d)
  | 0, .leaf w₁, .leaf w₂ =>
      if h : w₁ = w₂ then isTrue (by rw [h])
      else isFalse (by intro heq; injection heq; contradiction)
  | d + 1, .node t₁ c₁, .node t₂ c₂ =>
      letI : DecidableEq (TodaTree wLen d) := instDecidableEqTodaTree wLen d
      if ht : t₁ = t₂ then
        if hc : c₁ = c₂ then isTrue (by rw [ht, hc])
        else isFalse (by intro heq; injection heq; contradiction)
      else isFalse (by intro heq; injection heq; contradiction)

/-- Canonical all-zero dummy Toda tree of depth `d`. -/
def zeroTodaTree (wLen : ℕ) : (d : ℕ) → TodaTree wLen d
  | 0 => .leaf (fun _ => false)
  | d + 1 => .node 0 (fun _ => zeroTodaTree wLen d)

/-- Recursive validity check on a `TodaTree wLen d` for leaf predicate `P`:
- Tags `0, 1, 2` (3 choices) require all 4 children to be valid (`3 * N^4`);
- Tags `3, 4, 5, 6` (4 choices) require children `0, 1, 2` valid and child `3 = zeroTodaTree` (`4 * N^3`);
- Tag `7` is invalid (`0`). -/
def validTodaTree {wLen : ℕ} (P : (Fin wLen → Bool) → Bool) : {d : ℕ} → TodaTree wLen d → Bool
  | 0, .leaf w => P w
  | d + 1, .node tag ch =>
      if tag.1 < 3 then
        validTodaTree P (ch 0) && validTodaTree P (ch 1) &&
          validTodaTree P (ch 2) && validTodaTree P (ch 3)
      else if tag.1 < 7 then
        validTodaTree P (ch 0) && validTodaTree P (ch 1) &&
          validTodaTree P (ch 2) && decide (ch 3 = zeroTodaTree wLen d)
      else
        false

/-- Exact bitstring equivalence `TodaTree wLen d ≃ (Fin (todaTreeLen wLen d) → Bool)`. -/
def todaTreeEquiv (wLen : ℕ) : (d : ℕ) → TodaTree wLen d ≃ (Fin (todaTreeLen wLen d) → Bool)
  | 0 =>
    { toFun := fun (.leaf w) => w
      invFun := fun w => .leaf w
      left_inv := fun (.leaf _) => rfl
      right_inv := fun _ => rfl }
  | d + 1 =>
    let stepEquiv : TodaTree wLen (d + 1) ≃ Fin 8 × (Fin 4 → TodaTree wLen d) :=
      { toFun := fun (.node tag ch) => (tag, ch)
        invFun := fun p => .node p.1 p.2
        left_inv := fun (.node _ _) => rfl
        right_inv := fun _ => rfl }
    let childEquiv : (Fin 4 → TodaTree wLen d) ≃ (Fin (4 * todaTreeLen wLen d) → Bool) :=
      (Equiv.piCongrRight fun _ => todaTreeEquiv wLen d).trans
        (mulBitsEquiv 4 (todaTreeLen wLen d))
    stepEquiv.trans ((Equiv.prodCongr fin8EquivBits childEquiv).trans
      (addBitsEquiv 3 (4 * todaTreeLen wLen d)))

/-- `Fintype` instance on `TodaTree wLen d` transported from `Fin (todaTreeLen wLen d) → Bool`. -/
instance instFintypeTodaTree (wLen d : ℕ) : Fintype (TodaTree wLen d) :=
  Fintype.ofEquiv (Fin (todaTreeLen wLen d) → Bool) (todaTreeEquiv wLen d).symm

/-- **Exact Counting Theorem for `TodaTree`:**
The number of valid depth-`d` Toda trees for `P` is *identically*
`todaIter d #{w : Fin wLen → Bool | P w = true}`. -/
theorem card_validTodaTree {wLen : ℕ} (P : (Fin wLen → Bool) → Bool) (d : ℕ) :
    (Finset.univ.filter fun T : TodaTree wLen d => validTodaTree P T = true).card =
      todaIter d (Finset.univ.filter fun w : Fin wLen → Bool => P w = true).card := by
  induction d with
  | zero =>
    rw [todaIter_zero]
    refine Finset.card_bij (fun T _ => todaTreeEquiv wLen 0 T) ?_ ?_ ?_
    · intro T hT
      cases T with
      | leaf w =>
        simpa [validTodaTree, todaTreeEquiv] using hT
    · intro T₁ _ T₂ _ hEq
      exact (todaTreeEquiv wLen 0).injective hEq
    · intro w hw
      refine ⟨.leaf w, ?_, rfl⟩
      simpa [validTodaTree] using hw
  | succ d ih =>
    rw [todaIter_succ, ← ih]
    let V : Finset (TodaTree wLen d) :=
      Finset.univ.filter fun T => validTodaTree P T = true
    let stepEquiv : TodaTree wLen (d + 1) ≃ Fin 8 × (Fin 4 → TodaTree wLen d) :=
      { toFun := fun (.node tag ch) => (tag, ch)
        invFun := fun p => .node p.1 p.2
        left_inv := fun (.node _ _) => rfl
        right_inv := fun _ => rfl }
    have hCardEquiv :
        (Finset.univ.filter fun T : TodaTree wLen (d + 1) => validTodaTree P T = true).card =
        (Finset.univ.filter fun p : Fin 8 × (Fin 4 → TodaTree wLen d) =>
          validTodaTree P (.node p.1 p.2) = true).card := by
      refine Finset.card_bij (fun T _ => stepEquiv T) ?_ ?_ ?_
      · intro T hT
        cases T with
        | node tag ch =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
          exact hT
      · intro T₁ _ T₂ _ hEq
        exact stepEquiv.injective hEq
      · intro p hp
        refine ⟨stepEquiv.symm p, ?_, stepEquiv.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
    rw [hCardEquiv]
    -- Sum over `tag : Fin 8`.
    have hFiber :
        (Finset.univ.filter fun p : Fin 8 × (Fin 4 → TodaTree wLen d) =>
          validTodaTree P (.node p.1 p.2) = true).card =
        ∑ tag : Fin 8,
          (Finset.univ.filter fun ch : Fin 4 → TodaTree wLen d =>
            validTodaTree P (.node tag ch) = true).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun tag _ => ?_
      rw [Finset.card_filter]
    rw [hFiber]
    -- Count valid 4-tuples of children (`V.card ^ 4`) and 3-tuples with fixed 4th (`V.card ^ 3`).
    have hFour :
        (Finset.univ.filter fun ch : Fin 4 → TodaTree wLen d =>
          (validTodaTree P (ch 0) && validTodaTree P (ch 1) &&
            validTodaTree P (ch 2) && validTodaTree P (ch 3)) = true).card = V.card ^ 4 := by
      have hSet :
          (Finset.univ.filter fun ch : Fin 4 → TodaTree wLen d =>
            (validTodaTree P (ch 0) && validTodaTree P (ch 1) &&
              validTodaTree P (ch 2) && validTodaTree P (ch 3)) = true) =
          Fintype.piFinset (fun _ : Fin 4 => V) := by
        ext ch
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, V,
          Bool.and_eq_true]
        constructor
        · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i
          fin_cases i
          · exact h0
          · exact h1
          · exact h2
          · exact h3
        · intro hall
          exact ⟨⟨⟨hall 0, hall 1⟩, hall 2⟩, hall 3⟩
      rw [hSet, Fintype.card_piFinset]
      simp [Finset.prod_const]
    have hThree :
        (Finset.univ.filter fun ch : Fin 4 → TodaTree wLen d =>
          (validTodaTree P (ch 0) && validTodaTree P (ch 1) &&
            validTodaTree P (ch 2) && decide (ch 3 = zeroTodaTree wLen d)) = true).card =
          V.card ^ 3 := by
      have hSet :
          (Finset.univ.filter fun ch : Fin 4 → TodaTree wLen d =>
            (validTodaTree P (ch 0) && validTodaTree P (ch 1) &&
              validTodaTree P (ch 2) && decide (ch 3 = zeroTodaTree wLen d)) = true) =
          Fintype.piFinset (fun i : Fin 4 =>
            if i.1 < 3 then V else {zeroTodaTree wLen d}) := by
        ext ch
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
          Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i
          fin_cases i <;> simp [V, h0, h1, h2, h3]
        · intro hall
          have h0 := hall 0
          have h1 := hall 1
          have h2 := hall 2
          have h3 := hall 3
          simp [V] at h0 h1 h2 h3
          exact ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
      rw [hSet, Fintype.card_piFinset, Fin.prod_univ_four]
      simp [pow_succ, mul_assoc]
    rw [Fin.sum_univ_eight]
    simp only [validTodaTree, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).1 = 3 from rfl, show (4 : Fin 8).1 = 4 from rfl,
      show (5 : Fin 8).1 = 5 from rfl, show (6 : Fin 8).1 = 6 from rfl,
      show (7 : Fin 8).1 = 7 from rfl,
      show (0 : ℕ) < 3 by decide, show (1 : ℕ) < 3 by decide, show (2 : ℕ) < 3 by decide,
      show ¬ ((3 : ℕ) < 3) by decide, show ¬ ((4 : ℕ) < 3) by decide,
      show ¬ ((5 : ℕ) < 3) by decide, show ¬ ((6 : ℕ) < 3) by decide,
      show ¬ ((7 : ℕ) < 3) by decide,
      show (3 : ℕ) < 7 by decide, show (4 : ℕ) < 7 by decide,
      show (5 : ℕ) < 7 by decide, show (6 : ℕ) < 7 by decide,
      show ¬ ((7 : ℕ) < 7) by decide,
      ↓reduceIte, Bool.false_eq_true, Finset.filter_false, Finset.card_empty,
      hFour, hThree, todaPoly]
    ring

/-- Transported bitstring version of `card_validTodaTree`. -/
theorem card_validTodaTree_bits {wLen : ℕ} (P : (Fin wLen → Bool) → Bool) (d : ℕ) :
    (Finset.univ.filter fun v : Fin (todaTreeLen wLen d) → Bool =>
      validTodaTree P ((todaTreeEquiv wLen d).symm v) = true).card =
      todaIter d (Finset.univ.filter fun w : Fin wLen → Bool => P w = true).card := by
  rw [← card_validTodaTree P d]
  refine Finset.card_bij (fun v _ => (todaTreeEquiv wLen d).symm v) ?_ ?_ ?_
  · intro v hv
    simpa using hv
  · intro v₁ _ v₂ _ hEq
    exact (todaTreeEquiv wLen d).symm.injective hEq
  · intro T hT
    refine ⟨todaTreeEquiv wLen d T, ?_, (todaTreeEquiv wLen d).symm_apply_apply T⟩
    simpa using hT

/-! ### Finite `#P` Algebraic Closure Lemmas -/

/-- Padding a finite predicate on `a` bits to `b` bits (`a ≤ b`) by requiring trailing bits to be
`false` preserves the exact witness count. -/
theorem card_padBits {a b : ℕ} (hab : a ≤ b) (P : (Fin a → Bool) → Bool) :
    (Finset.univ.filter fun v : Fin b → Bool =>
      P (fun i => v ⟨i.1, Nat.lt_of_lt_of_le i.2 hab⟩) = true ∧
      ∀ j : Fin b, a ≤ j.1 → v j = false).card =
      (Finset.univ.filter fun u : Fin a → Bool => P u = true).card := by
  refine Finset.card_bij (fun v _ i => v ⟨i.1, Nat.lt_of_lt_of_le i.2 hab⟩) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hv.1
  · intro v₁ hv₁ v₂ hv₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    funext j
    by_cases hj : j.1 < a
    · exact congrFun hEq ⟨j.1, hj⟩
    · have hge : a ≤ j.1 := Nat.le_of_not_lt hj
      rw [hv₁.2 j hge, hv₂.2 j hge]
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨fun j => if hj : j.1 < a then u ⟨j.1, hj⟩ else false, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, fun j hj => dif_neg (Nat.not_lt.mpr hj)⟩
      have hSub : (fun i : Fin a => if hi : i.1 < a then u ⟨i.1, hi⟩ else false) = u := by
        funext i; simp [i.2]
      simpa [hSub] using hu
    · funext i; simp [i.2]

/-- Exact witness count for `1 + #{u | P u = true}` via 1 sentinel bit. -/
theorem card_onePlus {a : ℕ} (P : (Fin a → Bool) → Bool) :
    (Finset.univ.filter fun v : Fin (1 + a) → Bool =>
      if v ⟨0, by omega⟩ = false then
        ∀ i : Fin a, v ⟨1 + i.1, by omega⟩ = false
      else
        P (fun i => v ⟨1 + i.1, by omega⟩) = true).card =
      1 + (Finset.univ.filter fun u : Fin a → Bool => P u = true).card := by
  let S := Finset.univ.filter fun v : Fin (1 + a) → Bool =>
    if v ⟨0, by omega⟩ = false then
      ∀ i : Fin a, v ⟨1 + i.1, by omega⟩ = false
    else
      P (fun i => v ⟨1 + i.1, by omega⟩) = true
  let S0 := S.filter fun v => v ⟨0, by omega⟩ = false
  let S1 := S.filter fun v => ¬ (v ⟨0, by omega⟩ = false)
  have hSplit : S.card = S0.card + S1.card :=
    (Finset.card_filter_add_card_filter_not (s := S) (p := fun v => v ⟨0, by omega⟩ = false)).symm
  have hS0 : S0.card = 1 := by
    have hEq : S0 = {fun _ => false} := by
      ext v
      simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hv0⟩
        simp only [hv0, ↓reduceIte] at hv
        funext j
        by_cases hj : j.1 = 0
        · have : j = ⟨0, by omega⟩ := Fin.ext hj
          rw [this, hv0]
        · have := hv ⟨j.1 - 1, by omega⟩
          have hjEq : (⟨1 + (j.1 - 1), by omega⟩ : Fin (1 + a)) = j := Fin.ext (by dsimp; omega)
          rwa [hjEq] at this
      · rintro rfl
        simp
    rw [hEq, Finset.card_singleton]
  have hS1 : S1.card = (Finset.univ.filter fun u : Fin a → Bool => P u = true).card := by
    refine Finset.card_bij (fun v _ i => v ⟨1 + i.1, by omega⟩) ?_ ?_ ?_
    · intro v hv
      simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have h0 : v ⟨0, by omega⟩ ≠ false := hv.2
      rw [if_neg h0] at hv
      exact hv.1
    · intro v₁ hv₁ v₂ hv₂ hEq
      simp only [S1, Finset.mem_filter] at hv₁ hv₂
      funext j
      by_cases hj : j.1 = 0
      · have h1 : v₁ ⟨0, by omega⟩ = true := by cases h : v₁ ⟨0, by omega⟩ <;> simp_all
        have h2 : v₂ ⟨0, by omega⟩ = true := by cases h : v₂ ⟨0, by omega⟩ <;> simp_all
        have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [hj0, h1, h2]
      · have := congrFun hEq ⟨j.1 - 1, by omega⟩
        have hjEq : (⟨1 + (j.1 - 1), by omega⟩ : Fin (1 + a)) = j := Fin.ext (by dsimp; omega)
        simpa [hjEq] using this
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨fun j => if hj : j.1 = 0 then true else u ⟨j.1 - 1, by omega⟩, ?_, ?_⟩
      · simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte,
          Bool.true_eq_false, ↓reduceIte, not_false_eq_true, and_true]
        have hSub : (fun i : Fin a =>
            if h : 1 + i.1 = 0 then true else u ⟨1 + i.1 - 1, by omega⟩) = u := by
          funext i; simp
        simpa [hSub] using hu
      · funext i; simp
  rw [hSplit, hS0, hS1]

/-- Exact witness count for `#{u | P₁ u} + #{v | P₂ v}` via 1 selector bit and padding. -/
theorem card_addWitness {a b : ℕ} (P₁ : (Fin a → Bool) → Bool) (P₂ : (Fin b → Bool) → Bool) :
    (Finset.univ.filter fun w : Fin (1 + (a + b)) → Bool =>
      if w ⟨0, by omega⟩ = false then
        P₁ (fun i => w ⟨1 + i.1, by omega⟩) = true ∧
          ∀ j : Fin b, w ⟨1 + a + j.1, by omega⟩ = false
      else
        P₂ (fun j => w ⟨1 + a + j.1, by omega⟩) = true ∧
          ∀ i : Fin a, w ⟨1 + i.1, by omega⟩ = false).card =
      (Finset.univ.filter fun u : Fin a → Bool => P₁ u = true).card +
      (Finset.univ.filter fun v : Fin b → Bool => P₂ v = true).card := by
  let S := Finset.univ.filter fun w : Fin (1 + (a + b)) → Bool =>
    if w ⟨0, by omega⟩ = false then
      P₁ (fun i => w ⟨1 + i.1, by omega⟩) = true ∧
        ∀ j : Fin b, w ⟨1 + a + j.1, by omega⟩ = false
    else
      P₂ (fun j => w ⟨1 + a + j.1, by omega⟩) = true ∧
        ∀ i : Fin a, w ⟨1 + i.1, by omega⟩ = false
  let S0 := S.filter fun w => w ⟨0, by omega⟩ = false
  let S1 := S.filter fun w => ¬ (w ⟨0, by omega⟩ = false)
  have hSplit : S.card = S0.card + S1.card :=
    (Finset.card_filter_add_card_filter_not (s := S) (p := fun w => w ⟨0, by omega⟩ = false)).symm
  have hS0 : S0.card = (Finset.univ.filter fun u : Fin a → Bool => P₁ u = true).card := by
    refine Finset.card_bij (fun w _ i => w ⟨1 + i.1, by omega⟩) ?_ ?_ ?_
    · intro w hw
      simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have h0 : w ⟨0, by omega⟩ = false := hw.2
      rw [if_pos h0] at hw
      exact hw.1.1
    · intro w₁ hw₁ w₂ hw₂ hEq
      simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      have h0₁ : w₁ ⟨0, by omega⟩ = false := hw₁.2
      have h0₂ : w₂ ⟨0, by omega⟩ = false := hw₂.2
      rw [if_pos h0₁] at hw₁
      rw [if_pos h0₂] at hw₂
      funext k
      by_cases hk0 : k.1 = 0
      · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hk, h0₁, h0₂]
      · by_cases hka : k.1 < 1 + a
        · have := congrFun hEq ⟨k.1 - 1, by omega⟩
          have hk : (⟨1 + (k.1 - 1), by omega⟩ : Fin (1 + (a + b))) = k := Fin.ext (by dsimp; omega)
          simpa [hk] using this
        · have h1 := hw₁.1.2 ⟨k.1 - (1 + a), by omega⟩
          have h2 := hw₂.1.2 ⟨k.1 - (1 + a), by omega⟩
          have hk : (⟨1 + a + (k.1 - (1 + a)), by omega⟩ : Fin (1 + (a + b))) = k :=
            Fin.ext (by dsimp; omega)
          rw [← hk, h1, h2]
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨fun k => if hk0 : k.1 = 0 then false
        else if hka : k.1 < 1 + a then u ⟨k.1 - 1, by omega⟩ else false, ?_, ?_⟩
      · simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte, ↓reduceIte,
          and_true]
        refine ⟨?_, fun j => ?_⟩
        · have hSub : (fun i : Fin a =>
              if h0 : 1 + i.1 = 0 then false
              else if h1 : 1 + i.1 < 1 + a then u ⟨1 + i.1 - 1, by omega⟩ else false) = u := by
            funext i
            have h1 : 1 + i.1 < 1 + a := by omega
            simp [h1]
          simpa [hSub] using hu
        · have h1 : ¬ (1 + a + j.1 < 1 + a) := by omega
          simp [h1]
      · funext i
        have h1 : 1 + i.1 < 1 + a := by omega
        simp [h1]
  have hS1 : S1.card = (Finset.univ.filter fun v : Fin b → Bool => P₂ v = true).card := by
    refine Finset.card_bij (fun w _ j => w ⟨1 + a + j.1, by omega⟩) ?_ ?_ ?_
    · intro w hw
      simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have h0 : w ⟨0, by omega⟩ ≠ false := hw.2
      rw [if_neg h0] at hw
      exact hw.1.1
    · intro w₁ hw₁ w₂ hw₂ hEq
      simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      have h0₁ : w₁ ⟨0, by omega⟩ ≠ false := hw₁.2
      have h0₂ : w₂ ⟨0, by omega⟩ ≠ false := hw₂.2
      rw [if_neg h0₁] at hw₁
      rw [if_neg h0₂] at hw₂
      funext k
      by_cases hk0 : k.1 = 0
      · have h1 : w₁ ⟨0, by omega⟩ = true := by cases h : w₁ ⟨0, by omega⟩ <;> simp_all
        have h2 : w₂ ⟨0, by omega⟩ = true := by cases h : w₂ ⟨0, by omega⟩ <;> simp_all
        have hk : k = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hk, h1, h2]
      · by_cases hka : k.1 < 1 + a
        · have h1 := hw₁.1.2 ⟨k.1 - 1, by omega⟩
          have h2 := hw₂.1.2 ⟨k.1 - 1, by omega⟩
          have hk : (⟨1 + (k.1 - 1), by omega⟩ : Fin (1 + (a + b))) = k := Fin.ext (by dsimp; omega)
          rw [← hk, h1, h2]
        · have := congrFun hEq ⟨k.1 - (1 + a), by omega⟩
          have hk : (⟨1 + a + (k.1 - (1 + a)), by omega⟩ : Fin (1 + (a + b))) = k :=
            Fin.ext (by dsimp; omega)
          simpa [hk] using this
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨fun k => if hk0 : k.1 = 0 then true
        else if hka : k.1 < 1 + a then false else v ⟨k.1 - (1 + a), by omega⟩, ?_, ?_⟩
      · simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte,
          Bool.true_eq_false, ↓reduceIte, not_false_eq_true, and_true]
        refine ⟨?_, fun i => ?_⟩
        · have hSub : (fun j : Fin b =>
              if h0 : 1 + a + j.1 = 0 then true
              else if h1 : 1 + a + j.1 < 1 + a then false
              else v ⟨1 + a + j.1 - (1 + a), by omega⟩) = v := by
            funext j
            have h1 : ¬ (1 + a + j.1 < 1 + a) := by omega
            simp [h1]
          simpa [hSub] using hv
        · have h1 : 1 + i.1 < 1 + a := by omega
          simp [h1]
      · funext j
        have h1 : ¬ (1 + a + j.1 < 1 + a) := by omega
        simp [h1]
  rw [hSplit, hS0, hS1]

/-- Exact witness count for `#{u | P₁ u} * #{v | P₂ v}` via bit concatenation. -/
theorem card_mulWitness {a b : ℕ} (P₁ : (Fin a → Bool) → Bool) (P₂ : (Fin b → Bool) → Bool) :
    (Finset.univ.filter fun w : Fin (a + b) → Bool =>
      P₁ ((addBitsEquiv a b).symm w).1 = true ∧ P₂ ((addBitsEquiv a b).symm w).2 = true).card =
      (Finset.univ.filter fun u : Fin a → Bool => P₁ u = true).card *
      (Finset.univ.filter fun v : Fin b → Bool => P₂ v = true).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun w _ => (addBitsEquiv a b).symm w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2⟩⟩
  · intro w₁ _ w₂ _ hEq
    exact (addBitsEquiv a b).symm.injective hEq
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    refine ⟨addBitsEquiv a b p, ?_, (addBitsEquiv a b).symm_apply_apply p⟩
    simp [h1, h2]

/-- Parity of `1 + ∏ i, (1 + c i)`: odd if and only if some `c i` is odd (De Morgan over `𝔽₂`). -/
theorem one_add_prod_one_add_mod_two {ι : Type*} [Fintype ι] (c : ι → ℕ) :
    (1 + ∏ i : ι, (1 + c i)) % 2 = 1 ↔ ∃ i : ι, c i % 2 = 1 := by
  have hProdEven : (∏ i : ι, (1 + c i)) % 2 = 0 ↔ ∃ i : ι, c i % 2 = 1 := by
    have hAux : ∀ s : Finset ι, (∏ i ∈ s, (1 + c i)) % 2 = 0 ↔ ∃ i ∈ s, c i % 2 = 1 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Nat.mul_mod]
        constructor
        · intro h
          by_cases ha1 : c a % 2 = 1
          · exact ⟨a, Finset.mem_cons_self a s, ha1⟩
          · have ha0 : (1 + c a) % 2 = 1 := by omega
            rw [ha0, one_mul, Nat.mod_mod] at h
            obtain ⟨i, hi, hci⟩ := ih.mp h
            exact ⟨i, Finset.mem_cons_of_mem hi, hci⟩
        · rintro ⟨i, hi, hci⟩
          rcases Finset.mem_cons.mp hi with rfl | his
          · have ha0 : (1 + c i) % 2 = 0 := by omega
            simp [ha0]
          · have hs0 : (∏ j ∈ s, (1 + c j)) % 2 = 0 := ih.mpr ⟨i, his, hci⟩
            simp [hs0]
    simpa using hAux Finset.univ
  rw [← hProdEven]
  omega

/-- Exact witness count for an indexed product `∏ a : Fin k, (1 + #{u | P a u})`. -/
theorem card_prodOnePlus {k m : ℕ} (P : Fin k → (Fin m → Bool) → Bool) :
    (Finset.univ.filter fun v : Fin (k * (1 + m)) → Bool =>
      ∀ a : Fin k,
        let blk := (mulBitsEquiv k (1 + m)).symm v a
        if blk ⟨0, by omega⟩ = false then
          ∀ i : Fin m, blk ⟨1 + i.1, by omega⟩ = false
        else
          P a (fun i => blk ⟨1 + i.1, by omega⟩) = true).card =
      ∏ a : Fin k, (1 + (Finset.univ.filter fun u : Fin m → Bool => P a u = true).card) := by
  let F : Fin k → Finset (Fin (1 + m) → Bool) := fun a =>
    Finset.univ.filter fun blk : Fin (1 + m) → Bool =>
      if blk ⟨0, by omega⟩ = false then
        ∀ i : Fin m, blk ⟨1 + i.1, by omega⟩ = false
      else
        P a (fun i => blk ⟨1 + i.1, by omega⟩) = true
  have hCardEq :
      (Finset.univ.filter fun v : Fin (k * (1 + m)) → Bool =>
        ∀ a : Fin k,
          let blk := (mulBitsEquiv k (1 + m)).symm v a
          if blk ⟨0, by omega⟩ = false then
            ∀ i : Fin m, blk ⟨1 + i.1, by omega⟩ = false
          else
            P a (fun i => blk ⟨1 + i.1, by omega⟩) = true).card =
      (Fintype.piFinset F).card := by
    refine Finset.card_bij (fun v _ => (mulBitsEquiv k (1 + m)).symm v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Fintype.mem_piFinset.mpr fun a => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv a⟩
    · intro v₁ _ v₂ _ hEq
      exact (mulBitsEquiv k (1 + m)).symm.injective hEq
    · intro fs hfs
      refine ⟨mulBitsEquiv k (1 + m) fs, ?_, (mulBitsEquiv k (1 + m)).symm_apply_apply fs⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      intro a
      exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hfs a)).2
  rw [hCardEq, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun a _ => ?_
  exact card_onePlus (P a)

/-- Exact parity flattening (`⊕ · ⊕ = ⊕`):
the number of pairs `(w, u)` satisfying `Q w u` has the same parity as the number of `w`
whose witness count `#{u | Q w u}` is odd. -/
theorem parity_flatten {α β : Type*} [Fintype α] [Fintype β]
    (Q : α → β → Bool) :
    (Finset.univ.filter fun p : α × β => Q p.1 p.2 = true).card % 2 =
      (Finset.univ.filter fun w : α =>
        (Finset.univ.filter fun u : β => Q w u = true).card % 2 = 1).card % 2 := by
  have hSum :
      (Finset.univ.filter fun p : α × β => Q p.1 p.2 = true).card =
      ∑ w : α, (Finset.univ.filter fun u : β => Q w u = true).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.card_filter]
  have hRHS :
      (Finset.univ.filter fun w : α =>
        (Finset.univ.filter fun u : β => Q w u = true).card % 2 = 1).card =
      ∑ w : α, (Finset.univ.filter fun u : β => Q w u = true).card % 2 := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hodd : (Finset.univ.filter fun u : β => Q w u = true).card % 2 = 1
    · simp [hodd]
    · have h0 : (Finset.univ.filter fun u : β => Q w u = true).card % 2 = 0 := by omega
      simp [h0]
  rw [hSum, hRHS]
  have hModSum : ∀ (s : Finset α) (f : α → ℕ), (∑ w ∈ s, f w) % 2 = (∑ w ∈ s, f w % 2) % 2 := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, Nat.add_mod, ih, ← Nat.add_mod]
      simp [Nat.add_mod]
  exact hModSum Finset.univ _

/-!
## Section 3: Valiant–Vazirani Parity Isolation, Exponential Amplification & Quantifier Switching
-/

/-- Restrict an affine `𝔽₂` hash `h : AffineHash n K` to its first `k` rows (`k ≤ K`). -/
def restrictHash {n K : ℕ} (k : ℕ) (hk : k ≤ K) (h : AffineHash n K) : AffineHash n k :=
  (fun i j => h.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ j,
   fun i => h.2 ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)

/-- Splitting `AffineHash n K` into its first `k` rows and remaining `K - k` rows. -/
def affineHashSplitEquiv {n K : ℕ} (k : ℕ) (hk : k ≤ K) :
    AffineHash n K ≃ AffineHash n k × AffineHash n (K - k) where
  toFun h :=
    (restrictHash k hk h,
     (fun i j => h.1 ⟨k + i.1, by omega⟩ j,
      fun i => h.2 ⟨k + i.1, by omega⟩))
  invFun p :=
    (fun i j => if hi : i.1 < k then p.1.1 ⟨i.1, hi⟩ j else p.2.1 ⟨i.1 - k, by omega⟩ j,
     fun i => if hi : i.1 < k then p.1.2 ⟨i.1, hi⟩ else p.2.2 ⟨i.1 - k, by omega⟩)
  left_inv h := by
    rcases h with ⟨A, b⟩
    refine Prod.ext ?_ ?_
    · ext i j
      by_cases hi : i.1 < k
      · simp [restrictHash, hi]
      · simp only [dif_neg hi]
        congr 1
        apply Fin.ext
        dsimp
        omega
    · ext i
      by_cases hi : i.1 < k
      · simp [restrictHash, hi]
      · simp only [dif_neg hi]
        congr 1
        apply Fin.ext
        dsimp
        omega
  right_inv p := by
    rcases p with ⟨⟨A₁, b₁⟩, ⟨A₂, b₂⟩⟩
    refine Prod.ext ?_ ?_
    · refine Prod.ext ?_ ?_
      · ext i j; simp [restrictHash]
      · ext i; simp [restrictHash]
    · refine Prod.ext ?_ ?_
      · ext i j
        have hge : ¬ (k + i.1 < k) := by omega
        simp [hge]
      · ext i
        have hge : ¬ (k + i.1 < k) := by omega
        simp [hge]

/-- `restrictHash` is a uniform projection: the number of `h : AffineHash n K` satisfying
`P (restrictHash k hk h)` equals `#{h₁ | P h₁} * |AffineHash n (K - k)|`. -/
theorem card_filter_restrictHash {n K : ℕ} (k : ℕ) (hk : k ≤ K)
    (P : AffineHash n k → Prop) [DecidablePred P] :
    (Finset.univ.filter fun h : AffineHash n K => P (restrictHash k hk h)).card =
      (Finset.univ.filter fun h₁ : AffineHash n k => P h₁).card *
        Fintype.card (AffineHash n (K - k)) := by
  rw [← Finset.card_univ (α := AffineHash n (K - k)), ← Finset.card_product]
  refine Finset.card_bij (fun h _ => affineHashSplitEquiv k hk h) ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩, Finset.mem_univ _⟩
  · intro h₁ _ h₂ _ hEq
    exact (affineHashSplitEquiv k hk).injective hEq
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
    refine ⟨(affineHashSplitEquiv k hk).symm p, ?_, (affineHashSplitEquiv k hk).apply_symm_apply p⟩
    have hFirst : restrictHash k hk ((affineHashSplitEquiv k hk).symm p) = p.1 := by
      have := congrArg Prod.fst ((affineHashSplitEquiv k hk).apply_symm_apply p)
      exact this
    simp [hFirst, h1]

/-- **Valiant–Vazirani Isolation via Row-Restricted Full Affine Hashes:**
For any nonempty `S ⊆ 𝔽₂ⁿ`, taking `j₀ = Nat.log 2 |S| ≤ n`, at least `1/8` of all full hashes
`h : AffineHash n (n + 2)` isolate a unique element of `S` when restricted to their first `j₀ + 2`
rows. -/
theorem valiant_vazirani_restrict_fixed_k (n : ℕ) (S : Finset (Fin n → ZMod 2)) (hS : S.Nonempty) :
    let j₀ := Nat.log 2 S.card
    ∃ hj₀ : j₀ + 2 ≤ n + 2,
      Fintype.card (AffineHash n (n + 2)) ≤
        8 * (Finset.univ.filter fun h : AffineHash n (n + 2) =>
          (S.filter fun x => (restrictHash (j₀ + 2) hj₀ h).eval x = 0).card = 1).card := by
  intro j₀
  have hS_le : S.card ≤ 2 ^ n := by
    calc S.card ≤ Fintype.card (Fin n → ZMod 2) := Finset.card_le_univ S
      _ = 2 ^ n := by simp [ZMod.card]
  have hj₀_le : j₀ ≤ n := by
    calc Nat.log 2 S.card ≤ Nat.log 2 (2 ^ n) := Nat.log_mono_right hS_le
      _ = n := Nat.log_pow (by decide) n
  have hj₀ : j₀ + 2 ≤ n + 2 := by omega
  refine ⟨hj₀, ?_⟩
  have hBase := ComplexityTheory.valiant_vazirani_fixed_k n S hS
  have hCardTot :
      Fintype.card (AffineHash n (n + 2)) =
      Fintype.card (AffineHash n (j₀ + 2)) * Fintype.card (AffineHash n (n + 2 - (j₀ + 2))) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr (affineHashSplitEquiv (j₀ + 2) hj₀)
  rw [hCardTot,
    card_filter_restrictHash (j₀ + 2) hj₀ (fun h₁ => (S.filter fun x => h₁.eval x = 0).card = 1)]
  calc Fintype.card (AffineHash n (j₀ + 2)) * Fintype.card (AffineHash n (n + 2 - (j₀ + 2)))
      ≤ (8 * (Finset.univ.filter fun h₁ : AffineHash n (j₀ + 2) =>
          (S.filter fun x => h₁.eval x = 0).card = 1).card) *
          Fintype.card (AffineHash n (n + 2 - (j₀ + 2))) :=
        Nat.mul_le_mul_right _ hBase
    _ = 8 * ((Finset.univ.filter fun h₁ : AffineHash n (j₀ + 2) =>
          (S.filter fun x => h₁.eval x = 0).card = 1).card *
          Fintype.card (AffineHash n (n + 2 - (j₀ + 2)))) := by ring

/-- Exact integer amplification inequality `(7/8)^6 ≤ 1/2`, i.e., `2^q * 7^(6*q) ≤ 8^(6*q)`. -/
theorem pow_two_mul_seven_le_eight (q : ℕ) :
    2 ^ q * 7 ^ (6 * q) ≤ 8 ^ (6 * q) := by
  have hBase : 2 * 7 ^ 6 ≤ 8 ^ 6 := by decide
  calc 2 ^ q * 7 ^ (6 * q)
      = 2 ^ q * (7 ^ 6) ^ q := by rw [pow_mul]
    _ = (2 * 7 ^ 6) ^ q := by rw [mul_pow]
    _ ≤ (8 ^ 6) ^ q := Nat.pow_le_pow_left hBase q
    _ = 8 ^ (6 * q) := by rw [← pow_mul]

/-- Check whether `w : Fin n → Bool` lies in the kernel of the first `j + 2` rows of
`h : AffineHash n (n + 2)`. -/
def hashHit {n : ℕ} (j : Fin (n + 1)) (h : AffineHash n (n + 2)) (w : Fin n → Bool) : Bool :=
  decide ((restrictHash (j.1 + 2) (by omega) h).eval (vecBoolEquivZMod2 n w) = 0)

/-- **One-Sided Exponentially Amplified Valiant–Vazirani Parity Isolation:**
For any predicate `S : (Fin n → Bool) → Bool` and any `q : ℕ`, sample `t = 6 * q` independent
hashes `hs : Fin (6 * q) → AffineHash n (n + 2)`.
- If `∀ w, S w = false`: for *every* `hs` and every `(j, i)`, the kernel intersection has size `0` (even).
- If `∃ w, S w = true`: at most a `2^(-q)` fraction of `hs` fail to produce an odd kernel
  intersection for some `(j, i)`! -/
theorem valiant_vazirani_parity_amplified {n : ℕ} (S : (Fin n → Bool) → Bool) (q : ℕ) :
    ((∀ w, S w = false) →
      ∀ (hs : Fin (6 * q) → AffineHash n (n + 2)) (j : Fin (n + 1)) (i : Fin (6 * q)),
        (Finset.univ.filter fun w : Fin n → Bool =>
          S w = true ∧ hashHit j (hs i) w = true).card % 2 = 0) ∧
    ((∃ w, S w = true) →
      2 ^ q * (Finset.univ.filter fun hs : Fin (6 * q) → AffineHash n (n + 2) =>
        ¬ ∃ (j : Fin (n + 1)) (i : Fin (6 * q)),
          (Finset.univ.filter fun w : Fin n → Bool =>
            S w = true ∧ hashHit j (hs i) w = true).card % 2 = 1).card ≤
        Fintype.card (Fin (6 * q) → AffineHash n (n + 2))) := by
  refine ⟨?_, ?_⟩
  · intro hNone hs j i
    have hEmpty :
        (Finset.univ.filter fun w : Fin n → Bool =>
          S w = true ∧ hashHit j (hs i) w = true) = ∅ := by
      ext w
      simp [hNone w]
    simp [hEmpty]
  · rintro ⟨w₀, hw₀⟩
    -- Image of `S` in `𝔽₂ⁿ`.
    let Svec : Finset (Fin n → ZMod 2) :=
      Finset.univ.filter fun z => S ((vecBoolEquivZMod2 n).symm z) = true
    have hSvec_ne : Svec.Nonempty :=
      ⟨vecBoolEquivZMod2 n w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hw₀⟩⟩
    obtain ⟨hj₀, hVV⟩ := valiant_vazirani_restrict_fixed_k n Svec hSvec_ne
    let j₀ : Fin (n + 1) := ⟨Nat.log 2 Svec.card, by omega⟩
    let GoodH : Finset (AffineHash n (n + 2)) :=
      Finset.univ.filter fun h =>
        (Svec.filter fun z => (restrictHash (j₀.1 + 2) hj₀ h).eval z = 0).card = 1
    let BadH : Finset (AffineHash n (n + 2)) :=
      Finset.univ.filter fun h =>
        ¬ ((Svec.filter fun z => (restrictHash (j₀.1 + 2) hj₀ h).eval z = 0).card = 1)
    have hGoodBad : GoodH.card + BadH.card = Fintype.card (AffineHash n (n + 2)) := by
      simpa [GoodH, BadH] using
        Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (AffineHash n (n + 2))))
          (p := fun h => (Svec.filter fun z => (restrictHash (j₀.1 + 2) hj₀ h).eval z = 0).card = 1)
    have hBadBound : 8 * BadH.card ≤ 7 * Fintype.card (AffineHash n (n + 2)) := by
      have hVV' : Fintype.card (AffineHash n (n + 2)) ≤ 8 * GoodH.card := hVV
      omega
    -- Every failing tuple `hs` must have `hs i ∈ BadH` for all `i : Fin (6 * q)`.
    have hSub :
        (Finset.univ.filter fun hs : Fin (6 * q) → AffineHash n (n + 2) =>
          ¬ ∃ (j : Fin (n + 1)) (i : Fin (6 * q)),
            (Finset.univ.filter fun w : Fin n → Bool =>
              S w = true ∧ hashHit j (hs i) w = true).card % 2 = 1) ⊆
        Fintype.piFinset (fun _ : Fin (6 * q) => BadH) := by
      intro hs hhs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hhs
      refine Fintype.mem_piFinset.mpr fun i => ?_
      simp only [BadH, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hIso
      apply hhs
      refine ⟨j₀, i, ?_⟩
      -- Show the Bool filter and the ZMod 2 filter have equal cardinality.
      have hCardEq :
          (Finset.univ.filter fun w : Fin n → Bool =>
            S w = true ∧ hashHit j₀ (hs i) w = true).card =
          (Svec.filter fun z => (restrictHash (j₀.1 + 2) hj₀ (hs i)).eval z = 0).card := by
        refine Finset.card_bij (fun w _ => vecBoolEquivZMod2 n w) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hashHit, decide_eq_true_eq,
            Svec] at hw ⊢
          exact ⟨by simpa using hw.1, hw.2⟩
        · intro w₁ _ w₂ _ hEq
          exact (vecBoolEquivZMod2 n).injective hEq
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Svec] at hz
          refine ⟨(vecBoolEquivZMod2 n).symm z, ?_, (vecBoolEquivZMod2 n).apply_symm_apply z⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hashHit, decide_eq_true_eq]
          exact ⟨hz.1, by simpa using hz.2⟩
      rw [hCardEq, hIso]
    have hCardLe :
        (Finset.univ.filter fun hs : Fin (6 * q) → AffineHash n (n + 2) =>
          ¬ ∃ (j : Fin (n + 1)) (i : Fin (6 * q)),
            (Finset.univ.filter fun w : Fin n → Bool =>
              S w = true ∧ hashHit j (hs i) w = true).card % 2 = 1).card ≤
          BadH.card ^ (6 * q) := by
      calc _ ≤ (Fintype.piFinset (fun _ : Fin (6 * q) => BadH)).card := Finset.card_le_card hSub
        _ = BadH.card ^ (6 * q) := by simp [Fintype.card_piFinset, Finset.prod_const]
    have hTot :
        Fintype.card (Fin (6 * q) → AffineHash n (n + 2)) =
          (Fintype.card (AffineHash n (n + 2))) ^ (6 * q) := by
      simp
    rw [hTot]
    have h8pos : 0 < 8 ^ (6 * q) := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ h8pos
    calc 2 ^ q * (Finset.univ.filter fun hs : Fin (6 * q) → AffineHash n (n + 2) =>
            ¬ ∃ (j : Fin (n + 1)) (i : Fin (6 * q)),
              (Finset.univ.filter fun w : Fin n → Bool =>
                S w = true ∧ hashHit j (hs i) w = true).card % 2 = 1).card * 8 ^ (6 * q)
        ≤ 2 ^ q * BadH.card ^ (6 * q) * 8 ^ (6 * q) := by
          gcongr
      _ = 2 ^ q * (8 * BadH.card) ^ (6 * q) := by
          rw [mul_assoc, ← mul_pow, mul_comm (BadH.card) 8]
      _ ≤ 2 ^ q * (7 * Fintype.card (AffineHash n (n + 2))) ^ (6 * q) := by
          gcongr
      _ = (2 ^ q * 7 ^ (6 * q)) * (Fintype.card (AffineHash n (n + 2))) ^ (6 * q) := by
          rw [mul_pow, mul_assoc]
      _ ≤ 8 ^ (6 * q) * (Fintype.card (AffineHash n (n + 2))) ^ (6 * q) := by
          exact Nat.mul_le_mul_right _ (pow_two_mul_seven_le_eight q)
      _ = (Fintype.card (AffineHash n (n + 2))) ^ (6 * q) * 8 ^ (6 * q) := by ring

/-! ### Exact Integer Union-Bound Lemmas for Switching Quantifiers and `BP` -/

/-- Union bound over all `w : α`: if for every `w`, `|α| * K * #{y | A w y ≠ M w} ≤ |β|`,
then `K * #{y | ∃ w, A w y ≠ M w} ≤ |β|`. -/
theorem union_bound_all_agree {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : α → β → Bool) (M : α → Bool) (K : ℕ)
    (h : ∀ w : α, Fintype.card α * K *
      (Finset.univ.filter fun y : β => A w y ≠ M w).card ≤ Fintype.card β) :
    K * (Finset.univ.filter fun y : β => ∃ w : α, A w y ≠ M w).card ≤ Fintype.card β := by
  by_cases hEmpty : Fintype.card α = 0
  · have hIso : IsEmpty α := Fintype.card_eq_zero_iff.mp hEmpty
    have hFilt : (Finset.univ.filter fun y : β => ∃ w : α, A w y ≠ M w) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_exists]
      intro w
      exact hIso.elim w
    rw [hFilt]
    simp
  · have hPos : 0 < Fintype.card α := Nat.pos_of_ne_zero hEmpty
    have hSub :
        (Finset.univ.filter fun y : β => ∃ w : α, A w y ≠ M w) ⊆
        Finset.univ.biUnion (fun w : α => Finset.univ.filter fun y : β => A w y ≠ M w) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hy ⊢
      obtain ⟨w, hw⟩ := hy
      exact ⟨w, hw⟩
    have hCardLe :
        (Finset.univ.filter fun y : β => ∃ w : α, A w y ≠ M w).card ≤
        ∑ w : α, (Finset.univ.filter fun y : β => A w y ≠ M w).card := by
      exact (Finset.card_le_card hSub).trans Finset.card_biUnion_le
    refine Nat.le_of_mul_le_mul_left ?_ hPos
    calc Fintype.card α * (K * (Finset.univ.filter fun y : β => ∃ w : α, A w y ≠ M w).card)
        = (Fintype.card α * K) *
            (Finset.univ.filter fun y : β => ∃ w : α, A w y ≠ M w).card := by ring
      _ ≤ (Fintype.card α * K) *
            ∑ w : α, (Finset.univ.filter fun y : β => A w y ≠ M w).card :=
          Nat.mul_le_mul_left _ hCardLe
      _ = ∑ w : α, Fintype.card α * K *
            (Finset.univ.filter fun y : β => A w y ≠ M w).card := by
          rw [Finset.mul_sum]
      _ ≤ ∑ _w : α, Fintype.card β := Finset.sum_le_sum fun w _ => h w
      _ = Fintype.card α * Fintype.card β := by simp

/-- Switching `⊕` and `BP` by union bound: if `|α| * K * #{bad y for w} ≤ |β|` for all `w`,
then `K * #{y | Odd #{w | A w y} ≠ Odd #{w | M w}} ≤ |β|`. -/
theorem union_bound_parity_bp {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : α → β → Bool) (M : α → Bool) (K : ℕ)
    (h : ∀ w : α, Fintype.card α * K *
      (Finset.univ.filter fun y : β => A w y ≠ M w).card ≤ Fintype.card β) :
    K * (Finset.univ.filter fun y : β =>
      decide ((Finset.univ.filter fun w : α => A w y = true).card % 2 = 1) ≠
      decide ((Finset.univ.filter fun w : α => M w = true).card % 2 = 1)).card ≤
      Fintype.card β := by
  have hSub :
      (Finset.univ.filter fun y : β =>
        decide ((Finset.univ.filter fun w : α => A w y = true).card % 2 = 1) ≠
        decide ((Finset.univ.filter fun w : α => M w = true).card % 2 = 1)) ⊆
      (Finset.univ.filter fun y : β => ∃ w : α, A w y ≠ M w) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    by_contra hAll
    push Not at hAll
    apply hy
    have hEq : (Finset.univ.filter fun w : α => A w y = true) =
        (Finset.univ.filter fun w : α => M w = true) := by
      ext w; simp [hAll w]
    rw [hEq]
  exact (Nat.mul_le_mul_left K (Finset.card_le_card hSub)).trans
    (union_bound_all_agree A M K h)

/-- Combining outer `BP` and inner `BP` by union bound:
if outer error `≤ 1 / (2 * K)` and inner error `≤ 1 / (2 * K)` for every `y₁`,
then the joint error on `(y₁, y₂)` is `≤ 1 / K`. -/
theorem union_bound_bp_bp {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    (target : Bool) (A : β₁ → Bool) (B : β₁ → β₂ → Bool) (K : ℕ)
    (hOuter : 2 * K * (Finset.univ.filter fun y₁ : β₁ => A y₁ ≠ target).card ≤ Fintype.card β₁)
    (hInner : ∀ y₁ : β₁,
      2 * K * (Finset.univ.filter fun y₂ : β₂ => B y₁ y₂ ≠ A y₁).card ≤ Fintype.card β₂) :
    K * (Finset.univ.filter fun p : β₁ × β₂ => B p.1 p.2 ≠ target).card ≤
      Fintype.card β₁ * Fintype.card β₂ := by
  have hBadLe :
      (Finset.univ.filter fun p : β₁ × β₂ => B p.1 p.2 ≠ target).card ≤
        (Finset.univ.filter fun y₁ : β₁ => A y₁ ≠ target).card * Fintype.card β₂ +
        ∑ y₁ : β₁, (Finset.univ.filter fun y₂ : β₂ => B y₁ y₂ ≠ A y₁).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hPoint : ∀ y₁ : β₁,
        (∑ y₂ : β₂, if B y₁ y₂ ≠ target then 1 else 0) ≤
          (if A y₁ ≠ target then Fintype.card β₂ else 0) +
          (Finset.univ.filter fun y₂ : β₂ => B y₁ y₂ ≠ A y₁).card := by
      intro y₁
      by_cases hA : A y₁ = target
      · simp only [hA, ne_eq, not_true_eq_false, ↓reduceIte, zero_add, Finset.card_filter]
        exact le_rfl
      · simp only [ne_eq, hA, not_false_eq_true, ↓reduceIte]
        have hLe : (∑ y₂ : β₂, if ¬ B y₁ y₂ = target then 1 else 0) ≤ ∑ _y₂ : β₂, 1 :=
          Finset.sum_le_sum fun y₂ _ => by split_ifs <;> omega
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hLe
        omega
    calc ∑ y₁ : β₁, ∑ y₂ : β₂, (if B y₁ y₂ ≠ target then 1 else 0)
        ≤ ∑ y₁ : β₁, ((if A y₁ ≠ target then Fintype.card β₂ else 0) +
            (Finset.univ.filter fun y₂ : β₂ => B y₁ y₂ ≠ A y₁).card) :=
          Finset.sum_le_sum fun y₁ _ => hPoint y₁
      _ = (∑ y₁ : β₁, if A y₁ ≠ target then Fintype.card β₂ else 0) +
            ∑ y₁ : β₁, (Finset.univ.filter fun y₂ : β₂ => B y₁ y₂ ≠ A y₁).card :=
          Finset.sum_add_distrib
      _ = (Finset.univ.filter fun y₁ : β₁ => A y₁ ≠ target).card * Fintype.card β₂ +
            ∑ y₁ : β₁, (Finset.univ.filter fun y₂ : β₂ => B y₁ y₂ ≠ A y₁).card := by
          congr 1
          rw [Finset.card_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y₁ _ => by split_ifs <;> simp
  have h2 : 2 * (K * (Finset.univ.filter fun p : β₁ × β₂ => B p.1 p.2 ≠ target).card) ≤
      2 * (Fintype.card β₁ * Fintype.card β₂) := by
    calc 2 * (K * (Finset.univ.filter fun p : β₁ × β₂ => B p.1 p.2 ≠ target).card)
        = (2 * K) * (Finset.univ.filter fun p : β₁ × β₂ => B p.1 p.2 ≠ target).card := by ring
      _ ≤ (2 * K) * ((Finset.univ.filter fun y₁ : β₁ => A y₁ ≠ target).card * Fintype.card β₂ +
            ∑ y₁ : β₁, (Finset.univ.filter fun y₂ : β₂ => B y₁ y₂ ≠ A y₁).card) :=
          Nat.mul_le_mul_left _ hBadLe
      _ = (2 * K * (Finset.univ.filter fun y₁ : β₁ => A y₁ ≠ target).card) * Fintype.card β₂ +
            ∑ y₁ : β₁, (2 * K * (Finset.univ.filter fun y₂ : β₂ => B y₁ y₂ ≠ A y₁).card) := by
          rw [mul_add, Finset.mul_sum]; ring
      _ ≤ Fintype.card β₁ * Fintype.card β₂ + ∑ _y₁ : β₁, Fintype.card β₂ :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hOuter) (Finset.sum_le_sum fun y₁ _ => hInner y₁)
      _ = 2 * (Fintype.card β₁ * Fintype.card β₂) := by simp; ring
  omega

/-!
## Section 4: Finite Core of Toda Part 2 (Single-Query Exact Threshold Extraction)
-/

/-- Optimal Toda iteration depth `m = ⌊log₂ r⌋ + 1` for `r` random bits, ensuring
`r < 2^m` (zero wraparound modulo `2^(2^m)`) while `4^m ≤ 4 * (r + 1)^2` stays polynomial. -/
def todaM (r : ℕ) : ℕ :=
  Nat.log 2 r + 1

theorem todaM_gt (r : ℕ) : r < 2 ^ todaM r :=
  Nat.lt_pow_succ_log_self (by decide) r

theorem two_pow_lt_todaMod (r : ℕ) : 2 ^ r < 2 ^ (2 ^ todaM r) :=
  Nat.pow_lt_pow_right (by decide) (todaM_gt r)

theorem todaM_pow2_le (r : ℕ) : 2 ^ todaM r ≤ 2 * (r + 1) := by
  unfold todaM
  rw [pow_succ, mul_comm]
  by_cases hr : r = 0
  · subst hr; decide
  · have hlog : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 hr
    omega

theorem todaM_pow4_le (r : ℕ) : 4 ^ todaM r ≤ 4 * (r + 1) ^ 2 := by
  have h2 := todaM_pow2_le r
  have h4 : 4 ^ todaM r = (2 ^ todaM r) ^ 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, mul_comm]
  rw [h4]
  calc (2 ^ todaM r) ^ 2 ≤ (2 * (r + 1)) ^ 2 := Nat.pow_le_pow_left h2 2
    _ = 4 * (r + 1) ^ 2 := by ring

/-- Exact modular divisibility of the Toda sum:
`2^(2^m) ∣ (∑ y, todaIter m (c y)) + #{y | c y % 2 = 1}`. -/
theorem toda_sum_dvd {ι : Type*} [Fintype ι] (c : ι → ℕ) (m : ℕ) :
    2 ^ (2 ^ m) ∣
      (∑ y : ι, todaIter m (c y)) +
        (Finset.univ.filter fun y : ι => c y % 2 = 1).card := by
  have hEq :
      (∑ y : ι, todaIter m (c y)) +
        (Finset.univ.filter fun y : ι => c y % 2 = 1).card =
      ∑ y : ι, (todaIter m (c y) + if c y % 2 = 1 then 1 else 0) := by
    rw [Finset.sum_add_distrib, Finset.card_filter]
  rw [hEq]
  refine Finset.dvd_sum fun y _ => ?_
  by_cases hodd : c y % 2 = 1
  · simp only [hodd, ↓reduceIte]
    exact todaIter_odd m hodd
  · have heven : c y % 2 = 0 := by omega
    simp only [hodd, ↓reduceIte, add_zero]
    exact todaIter_even m heven

/-- Exact integer recovery from modular negation:
if `M ∣ S + k` and `k < M`, then `k = (M - S % M) % M`. -/
theorem exact_recovery_of_dvd_add {M S k : ℕ} (hdvd : M ∣ S + k) (hk : k < M) :
    k = (M - S % M) % M := by
  have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
  have hRemDvd : M ∣ S % M + k := by
    have hDiv : S = M * (S / M) + S % M := (Nat.div_add_mod S M).symm
    have hSum : S + k = M * (S / M) + (S % M + k) := by omega
    rw [hSum] at hdvd
    exact (Nat.dvd_add_right ⟨S / M, rfl⟩).mp hdvd
  rcases hRemDvd with ⟨q, hq⟩
  have hSmod : S % M < M := Nat.mod_lt S hMpos
  by_cases h0 : S % M = 0
  · rw [h0, zero_add] at hq
    have hq0 : q = 0 := by
      by_contra hne
      have h1 : 1 ≤ q := Nat.pos_of_ne_zero hne
      have hge : M ≤ M * q := Nat.le_mul_of_pos_right M h1
      omega
    rw [h0, Nat.sub_zero, Nat.mod_self, hq, hq0, mul_zero]
  · have hq1 : q = 1 := by
      have hqpos : 1 ≤ q := by
        by_contra hle
        have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hq
        omega
      have hqlt : q < 2 := by
        by_contra hge
        have h2 : 2 ≤ q := by omega
        have : M * 2 ≤ M * q := Nat.mul_le_mul_left M h2
        omega
      omega
    rw [hq1, mul_one] at hq
    have hkEq : k = M - S % M := by omega
    rw [← hkEq, Nat.mod_eq_of_lt hk]

/-- **Exact Single-Query `#P` Recovery (Finite Core of Toda Part 2):**
Given any count function `c : (Fin r → Bool) → ℕ`, let `m = todaM r` and `M = 2^(2^m)`.
The exact number `k` of random strings `y` with odd `c y` is recovered from the single
sum `S = ∑ y, todaIter m (c y)` via `k = (M - S % M) % M`. -/
theorem toda_exact_recovery (r : ℕ) (c : (Fin r → Bool) → ℕ) :
    let m := todaM r
    let M := 2 ^ (2 ^ m)
    let S := ∑ y : Fin r → Bool, todaIter m (c y)
    (Finset.univ.filter fun y : Fin r → Bool => c y % 2 = 1).card = (M - S % M) % M := by
  intro m M S
  have hdvd := toda_sum_dvd c m
  have hkLe : (Finset.univ.filter fun y : Fin r → Bool => c y % 2 = 1).card ≤ 2 ^ r := by
    calc _ ≤ Fintype.card (Fin r → Bool) := Finset.card_le_univ _
      _ = 2 ^ r := by simp
  have hkLt : (Finset.univ.filter fun y : Fin r → Bool => c y % 2 = 1).card < M :=
    Nat.lt_of_le_of_lt hkLe (two_pow_lt_todaMod r)
  exact exact_recovery_of_dvd_add hdvd hkLt

/-- **Single-Query Threshold Extraction (Toda Part 2, Finite Form):**
If `c : (Fin r → Bool) → ℕ` computes `target : Bool` via its parity with error `≤ 1/4`,
then `target` is determined *exactly* from `S = ∑ y, todaIter (todaM r) (c y)` by testing
`2^r ≤ 2 * ((2^(2^(todaM r)) - S % 2^(2^(todaM r))) % 2^(2^(todaM r)))`. -/
theorem toda_threshold_extraction (r : ℕ) (c : (Fin r → Bool) → ℕ) (target : Bool)
    (herr : 4 * (Finset.univ.filter fun y : Fin r → Bool =>
      decide (c y % 2 = 1) ≠ target).card ≤ 2 ^ r) :
    let m := todaM r
    let M := 2 ^ (2 ^ m)
    let S := ∑ y : Fin r → Bool, todaIter m (c y)
    target = decide (2 ^ r ≤ 2 * ((M - S % M) % M)) := by
  intro m M S
  rw [← toda_exact_recovery r c]
  let k := (Finset.univ.filter fun y : Fin r → Bool => c y % 2 = 1).card
  have h2rPos : 0 < 2 ^ r := by positivity
  cases target with
  | true =>
    have hBadEq :
        (Finset.univ.filter fun y : Fin r → Bool => decide (c y % 2 = 1) ≠ true).card + k = 2 ^ r := by
      have hPart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin r → Bool)))
        (p := fun y => c y % 2 = 1)
      have hUniv : (Finset.univ : Finset (Fin r → Bool)).card = 2 ^ r := by simp
      have hNot :
          (Finset.univ.filter fun y : Fin r → Bool => ¬ (c y % 2 = 1)) =
          (Finset.univ.filter fun y : Fin r → Bool => decide (c y % 2 = 1) ≠ true) := by
        ext y; simp
      rw [hUniv, hNot] at hPart
      dsimp only [k]
      omega
    have hGe : 2 ^ r ≤ 2 * k := by omega
    simp [k, hGe]
  | false =>
    have hBadEq :
        (Finset.univ.filter fun y : Fin r → Bool => decide (c y % 2 = 1) ≠ false).card = k := by
      dsimp only [k]
      congr 1
      ext y
      simp
    rw [hBadEq] at herr
    have hLt : 2 * k < 2 ^ r := by omega
    simp [k, Nat.not_le.mpr hLt]

/-!
## Section 5: Complexity Classes (`TodaPolyClass`, `PH`, `SharpP`, `ParityP`, `BP`, `PSharpP1`)
and Exact `#P` / `⊕P` Closure Properties
-/

/-- Length-transformation polynomial for `pairBits x (List.ofFn w)` when `w : Fin (p.eval |x|) → Bool`:
`(pairBits x (List.ofFn w)).length = 2 * |x| + 2 + p(|x|)`. -/
noncomputable def pairLenPoly (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + p

@[simp]
theorem pairLenPoly_eval (p : Polynomial ℕ) (n : ℕ) :
    (pairLenPoly p).eval n = 2 * n + 2 + p.eval n := by
  simp [pairLenPoly]

theorem le_pairLenPoly_eval (p : Polynomial ℕ) (n : ℕ) :
    n ≤ (pairLenPoly p).eval n := by
  simp only [pairLenPoly_eval]
  omega

@[simp]
theorem pairBits_ofFn_length (x : List Bool) (p : Polynomial ℕ)
    (w : Fin (p.eval x.length) → Bool) :
    (pairBits x (List.ofFn w)).length = (pairLenPoly p).eval x.length := by
  rw [pairBits_length, List.length_ofFn, pairLenPoly_eval]

/-- Exact number of accepting fixed-length witnesses `w : Fin (p.eval |x|) → Bool` for predicate `R`
on input `x`. -/
def witnessCount (R : List Bool → Bool) (p : Polynomial ℕ) (x : List Bool) : ℕ :=
  (Finset.univ.filter fun w : Fin (p.eval x.length) → Bool =>
    R (pairBits x (List.ofFn w)) = true).card

/-! ### Concrete Polynomial-Time Witness-Verifier Combinators -/

/-- Witness predicate viewing a base language `L` as a `#P` / `⊕P` predicate with `0` witness bits
(count is `1` if `L x = true` and `0` if `L x = false`). -/
def ofLangWitnessPred (L : List Bool → Bool) (u : List Bool) : Bool :=
  L (unpairBits u).1

/-- Witness predicate ignoring the second component `y` of a paired input `pairBits x y`,
padded from `p(|x|)` to `p(|pairBits x y|)` bits. -/
def ignoreSecondWitnessPred (R : List Bool → Bool) (p : Polynomial ℕ) (z : List Bool) : Bool :=
  let (xy, w) := unpairBits z
  let x := (unpairBits xy).1
  let a := p.eval x.length
  let b := p.eval xy.length
  if hab : a ≤ b then
    let v := listToVec b w
    R (pairBits x (List.ofFn fun i : Fin a => v ⟨i.1, Nat.lt_of_lt_of_le i.2 hab⟩)) &&
      decide (∀ j : Fin b, a ≤ j.1 → v j = false)
  else
    false

theorem ignoreSecondWitnessPred_pairBits (R : List Bool → Bool) (p : Polynomial ℕ)
    (xy w : List Bool) :
    ignoreSecondWitnessPred R p (pairBits xy w) =
      let x := (unpairBits xy).1
      let a := p.eval x.length
      let b := p.eval xy.length
      if hab : a ≤ b then
        let v := listToVec b w
        R (pairBits x (List.ofFn fun i : Fin a => v ⟨i.1, Nat.lt_of_lt_of_le i.2 hab⟩)) &&
          decide (∀ j : Fin b, a ≤ j.1 → v j = false)
      else
        false := by
  unfold ignoreSecondWitnessPred
  rw [unpairBits_pairBits]

/-- Witness predicate for `1 + witnessCount R p x` using `1 + p(|x|)` witness bits. -/
def onePlusWitnessPred (R : List Bool → Bool) (p : Polynomial ℕ) (u : List Bool) : Bool :=
  let (x, w) := unpairBits u
  let a := p.eval x.length
  let v := listToVec (1 + a) w
  if v ⟨0, by omega⟩ = false then
    decide (∀ i : Fin a, v ⟨1 + i.1, by omega⟩ = false)
  else
    R (pairBits x (List.ofFn fun i : Fin a => v ⟨1 + i.1, by omega⟩))

/-- Witness predicate for `witnessCount R₁ p₁ x + witnessCount R₂ p₂ x` using
`1 + (p₁(|x|) + p₂(|x|))` witness bits. -/
def addWitnessPred (R₁ R₂ : List Bool → Bool) (p₁ p₂ : Polynomial ℕ) (u : List Bool) : Bool :=
  let (x, w) := unpairBits u
  let a := p₁.eval x.length
  let b := p₂.eval x.length
  let v := listToVec (1 + (a + b)) w
  if v ⟨0, by omega⟩ = false then
    R₁ (pairBits x (List.ofFn fun i : Fin a => v ⟨1 + i.1, by omega⟩)) &&
      decide (∀ j : Fin b, v ⟨1 + a + j.1, by omega⟩ = false)
  else
    R₂ (pairBits x (List.ofFn fun j : Fin b => v ⟨1 + a + j.1, by omega⟩)) &&
      decide (∀ i : Fin a, v ⟨1 + i.1, by omega⟩ = false)

theorem addWitnessPred_pairBits (R₁ R₂ : List Bool → Bool) (p₁ p₂ : Polynomial ℕ)
    (x w : List Bool) :
    addWitnessPred R₁ R₂ p₁ p₂ (pairBits x w) =
      let a := p₁.eval x.length
      let b := p₂.eval x.length
      let v := listToVec (1 + (a + b)) w
      if v ⟨0, by omega⟩ = false then
        R₁ (pairBits x (List.ofFn fun i : Fin a => v ⟨1 + i.1, by omega⟩)) &&
          decide (∀ j : Fin b, v ⟨1 + a + j.1, by omega⟩ = false)
      else
        R₂ (pairBits x (List.ofFn fun j : Fin b => v ⟨1 + a + j.1, by omega⟩)) &&
          decide (∀ i : Fin a, v ⟨1 + i.1, by omega⟩ = false) := by
  unfold addWitnessPred
  rw [unpairBits_pairBits]

/-- Witness predicate for `witnessCount R₁ p₁ x * witnessCount R₂ p₂ x` using
`p₁(|x|) + p₂(|x|)` witness bits. -/
def mulWitnessPred (R₁ R₂ : List Bool → Bool) (p₁ p₂ : Polynomial ℕ) (u : List Bool) : Bool :=
  let (x, w) := unpairBits u
  let a := p₁.eval x.length
  let b := p₂.eval x.length
  let p := (addBitsEquiv a b).symm (listToVec (a + b) w)
  R₁ (pairBits x (List.ofFn p.1)) && R₂ (pairBits x (List.ofFn p.2))

theorem mulWitnessPred_pairBits (R₁ R₂ : List Bool → Bool) (p₁ p₂ : Polynomial ℕ)
    (x w : List Bool) :
    mulWitnessPred R₁ R₂ p₁ p₂ (pairBits x w) =
      let a := p₁.eval x.length
      let b := p₂.eval x.length
      let p := (addBitsEquiv a b).symm (listToVec (a + b) w)
      R₁ (pairBits x (List.ofFn p.1)) && R₂ (pairBits x (List.ofFn p.2)) := by
  unfold mulWitnessPred
  rw [unpairBits_pairBits]

/-- Witness predicate for `todaPoly (witnessCount R p x)` using `3 + 4 * p(|x|)` witness bits
(a depth-1 `TodaTree`). -/
def todaPolyWitnessPred (R : List Bool → Bool) (p : Polynomial ℕ) (u : List Bool) : Bool :=
  let (x, w) := unpairBits u
  let a := p.eval x.length
  let v := listToVec (todaTreeLen a 1) w
  validTodaTree (fun y => R (pairBits x (List.ofFn y))) ((todaTreeEquiv a 1).symm v)

theorem todaPolyWitnessPred_pairBits (R : List Bool → Bool) (p : Polynomial ℕ)
    (x w : List Bool) :
    todaPolyWitnessPred R p (pairBits x w) =
      let a := p.eval x.length
      let v := listToVec (todaTreeLen a 1) w
      validTodaTree (fun y => R (pairBits x (List.ofFn y))) ((todaTreeEquiv a 1).symm v) := by
  unfold todaPolyWitnessPred
  rw [unpairBits_pairBits]

/-- Witness length polynomial for flattening `⊕ · ⊕P`: `p + s ∘ pairLenPoly p`. -/
noncomputable def flattenLenPoly (p s : Polynomial ℕ) : Polynomial ℕ :=
  p + s.comp (pairLenPoly p)

/-- Witness predicate for flattening `⊕ · ⊕P`: splits `v` into `(w, u)` of lengths
`p(|x|)` and `s(|pairBits x w|)` and evaluates `Q (pairBits (pairBits x w) u)`. -/
noncomputable def flattenWitnessPred (Q : List Bool → Bool) (p s : Polynomial ℕ) (z : List Bool) : Bool :=
  let (x, w) := unpairBits z
  let a := p.eval x.length
  let b := (s.comp (pairLenPoly p)).eval x.length
  let pair := (addBitsEquiv a b).symm (listToVec (a + b) w)
  Q (pairBits (pairBits x (List.ofFn pair.1)) (List.ofFn pair.2))

theorem flattenWitnessPred_pairBits (Q : List Bool → Bool) (p s : Polynomial ℕ)
    (x w : List Bool) :
    flattenWitnessPred Q p s (pairBits x w) =
      let a := p.eval x.length
      let b := (s.comp (pairLenPoly p)).eval x.length
      let pair := (addBitsEquiv a b).symm (listToVec (a + b) w)
      Q (pairBits (pairBits x (List.ofFn pair.1)) (List.ofFn pair.2)) := by
  unfold flattenWitnessPred
  rw [unpairBits_pairBits]

/-- Witness length polynomial for repacking nested `BP · BP · ⊕P` inputs. -/
noncomputable def bpPairLenPoly (r₁ r₂ s : Polynomial ℕ) : Polynomial ℕ :=
  s.comp ((pairLenPoly r₂).comp (pairLenPoly r₁))

/-- Witness predicate for repacking `BP · BP · ⊕P` random coins `(y₁, y₂)` into a single random
bitstring `y` of length `r₁(|x|) + r₂(|pairBits x y₁|)` with trailing witness padding. -/
noncomputable def bpPairWitnessPred (Q : List Bool → Bool) (r₁ r₂ s : Polynomial ℕ) (z : List Bool) : Bool :=
  let (xy, w) := unpairBits z
  let (x, y) := unpairBits xy
  let a := r₁.eval x.length
  let b := (r₂.comp (pairLenPoly r₁)).eval x.length
  let yPair := (addBitsEquiv a b).symm (listToVec (a + b) y)
  let sLen := (bpPairLenPoly r₁ r₂ s).eval x.length
  let totLen := (bpPairLenPoly r₁ r₂ s).eval xy.length
  if hle : sLen ≤ totLen then
    let v := listToVec totLen w
    Q (pairBits (pairBits (pairBits x (List.ofFn yPair.1)) (List.ofFn yPair.2))
      (List.ofFn fun i : Fin sLen => v ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩)) &&
      decide (∀ j : Fin totLen, sLen ≤ j.1 → v j = false)
  else
    false

theorem bpPairWitnessPred_pairBits (Q : List Bool → Bool) (r₁ r₂ s : Polynomial ℕ)
    (x y w : List Bool) :
    bpPairWitnessPred Q r₁ r₂ s (pairBits (pairBits x y) w) =
      let a := r₁.eval x.length
      let b := (r₂.comp (pairLenPoly r₁)).eval x.length
      let yPair := (addBitsEquiv a b).symm (listToVec (a + b) y)
      let sLen := (bpPairLenPoly r₁ r₂ s).eval x.length
      let totLen := (bpPairLenPoly r₁ r₂ s).eval (pairBits x y).length
      if hle : sLen ≤ totLen then
        let v := listToVec totLen w
        Q (pairBits (pairBits (pairBits x (List.ofFn yPair.1)) (List.ofFn yPair.2))
          (List.ofFn fun i : Fin sLen => v ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩)) &&
          decide (∀ j : Fin totLen, sLen ≤ j.1 → v j = false)
      else
        false := by
  unfold bpPairWitnessPred
  rw [unpairBits_pairBits]
  dsimp only
  rw [unpairBits_pairBits]

/-- Witness length polynomial for `⊕ · BPExp · ⊕P`: `p + s ∘ pairLenPoly r ∘ pairLenPoly p`. -/
noncomputable def parityBpLenPoly (p r s : Polynomial ℕ) : Polynomial ℕ :=
  p + s.comp ((pairLenPoly r).comp (pairLenPoly p))

/-- Witness predicate for `⊕ · BPExp · ⊕P`: unpacks `(x, y)` and `(w, u)` (with trailing padding)
and evaluates `Q (pairBits (pairBits (pairBits x w) y) u)`. -/
noncomputable def parityBpWitnessPred (Q : List Bool → Bool) (p r s : Polynomial ℕ) (z : List Bool) : Bool :=
  let (xy, w) := unpairBits z
  let (x, y) := unpairBits xy
  let pLen := p.eval x.length
  let rLen := (r.comp (pairLenPoly p)).eval x.length
  let sLen := (s.comp ((pairLenPoly r).comp (pairLenPoly p))).eval x.length
  let exactLen := pLen + sLen
  let totLen := (parityBpLenPoly p r s).eval xy.length
  if hle : exactLen ≤ totLen then
    let v := listToVec totLen w
    let vCore : Fin exactLen → Bool := fun i => v ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩
    let wu := (addBitsEquiv pLen sLen).symm vCore
    let yVec := listToVec rLen y
    Q (pairBits (pairBits (pairBits x (List.ofFn wu.1)) (List.ofFn yVec)) (List.ofFn wu.2)) &&
      decide (∀ j : Fin totLen, exactLen ≤ j.1 → v j = false)
  else
    false

theorem parityBpWitnessPred_pairBits (Q : List Bool → Bool) (p r s : Polynomial ℕ)
    (x y w : List Bool) :
    parityBpWitnessPred Q p r s (pairBits (pairBits x y) w) =
      let pLen := p.eval x.length
      let rLen := (r.comp (pairLenPoly p)).eval x.length
      let sLen := (s.comp ((pairLenPoly r).comp (pairLenPoly p))).eval x.length
      let exactLen := pLen + sLen
      let totLen := (parityBpLenPoly p r s).eval (pairBits x y).length
      if hle : exactLen ≤ totLen then
        let v := listToVec totLen w
        let vCore : Fin exactLen → Bool := fun i => v ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩
        let wu := (addBitsEquiv pLen sLen).symm vCore
        let yVec := listToVec rLen y
        Q (pairBits (pairBits (pairBits x (List.ofFn wu.1)) (List.ofFn yVec)) (List.ofFn wu.2)) &&
          decide (∀ j : Fin totLen, exactLen ≤ j.1 → v j = false)
      else
        false := by
  unfold parityBpWitnessPred
  rw [unpairBits_pairBits]
  dsimp only
  rw [unpairBits_pairBits]

/-- Random-bit length polynomial for the Valiant–Vazirani + OR step in `∃ · BPExp · ⊕P`:
`r(pairLenPoly p n) + 6 * (q n + 1) * ((p n + 2) * (p n + 1))`. -/
noncomputable def vvRandLenPoly (p r q : Polynomial ℕ) : Polynomial ℕ :=
  r.comp (pairLenPoly p) +
    (Polynomial.C 6 * (q + Polynomial.C 1)) * ((p + Polynomial.C 2) * (p + Polynomial.C 1))

/-- Witness length polynomial for the Valiant–Vazirani OR-of-parities count
`1 + ∏_{(j, i)} (1 + c(j, i))`. -/
noncomputable def vvWitnessLenPoly (p r s q : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 1 +
    ((p + Polynomial.C 1) * (Polynomial.C 6 * (q + Polynomial.C 1))) *
      (Polynomial.C 1 + (p + s.comp ((pairLenPoly r).comp (pairLenPoly p))))

/-- Concrete polynomial-time witness predicate realizing the exact `#P` count
`1 + ∏_{(j, i) ∈ Fin (pLen + 1) × Fin (6 * (q + 1))} (1 + c(j, i))` for the Valiant–Vazirani
existential collapse step `∃ · BPExp · ⊕P ⊆ BPExp · ⊕P`. -/
noncomputable def vvOrWitnessPred (Q : List Bool → Bool) (p r s q : Polynomial ℕ) (z : List Bool) : Bool :=
  let (xy, W) := unpairBits z
  let (x, yz) := unpairBits xy
  let n := x.length
  let pLen := p.eval n
  let rLen := (r.comp (pairLenPoly p)).eval n
  let t := 6 * (q.eval n + 1)
  let hBits := (pLen + 2) * (pLen + 1)
  let zLen := t * hBits
  let sLen := (s.comp ((pairLenPoly r).comp (pairLenPoly p))).eval n
  let numBlocks := (pLen + 1) * t
  let bodyLen := pLen + sLen
  let exactLen := 1 + numBlocks * (1 + bodyLen)
  let totLen := (vvWitnessLenPoly p r s q).eval xy.length
  if hle : exactLen ≤ totLen then
    let v := listToVec totLen W
    let vCore : Fin exactLen → Bool := fun i => v ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩
    let yzPair := (addBitsEquiv rLen zLen).symm (listToVec (rLen + zLen) yz)
    let yVec := yzPair.1
    let hs : Fin t → AffineHash pLen (pLen + 2) := fun i =>
      (affineHashEquivBits pLen (pLen + 2)).symm ((mulBitsEquiv t hBits).symm yzPair.2 i)
    let coreOk : Bool :=
      if vCore ⟨0, by omega⟩ = false then
        decide (∀ k : Fin (numBlocks * (1 + bodyLen)), vCore ⟨1 + k.1, by omega⟩ = false)
      else
        decide (∀ a : Fin numBlocks,
          let blk := (mulBitsEquiv numBlocks (1 + bodyLen)).symm
            (fun k => vCore ⟨1 + k.1, by omega⟩) a
          if blk ⟨0, by omega⟩ = false then
            ∀ k : Fin bodyLen, blk ⟨1 + k.1, by omega⟩ = false
          else
            let ji := finProdFinEquiv.symm a
            let wu := (addBitsEquiv pLen sLen).symm (fun k => blk ⟨1 + k.1, by omega⟩)
            hashHit ji.1 (hs ji.2) wu.1 = true ∧
              Q (pairBits (pairBits (pairBits x (List.ofFn wu.1)) (List.ofFn yVec))
                (List.ofFn wu.2)) = true)
    coreOk && decide (∀ j : Fin totLen, exactLen ≤ j.1 → v j = false)
  else
    false

theorem vvOrWitnessPred_pairBits (Q : List Bool → Bool) (p r s q : Polynomial ℕ)
    (x yz W : List Bool) :
    vvOrWitnessPred Q p r s q (pairBits (pairBits x yz) W) =
      let n := x.length
      let pLen := p.eval n
      let rLen := (r.comp (pairLenPoly p)).eval n
      let t := 6 * (q.eval n + 1)
      let hBits := (pLen + 2) * (pLen + 1)
      let zLen := t * hBits
      let sLen := (s.comp ((pairLenPoly r).comp (pairLenPoly p))).eval n
      let numBlocks := (pLen + 1) * t
      let bodyLen := pLen + sLen
      let exactLen := 1 + numBlocks * (1 + bodyLen)
      let totLen := (vvWitnessLenPoly p r s q).eval (pairBits x yz).length
      if hle : exactLen ≤ totLen then
        let v := listToVec totLen W
        let vCore : Fin exactLen → Bool := fun i => v ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩
        let yzPair := (addBitsEquiv rLen zLen).symm (listToVec (rLen + zLen) yz)
        let yVec := yzPair.1
        let hs : Fin t → AffineHash pLen (pLen + 2) := fun i =>
          (affineHashEquivBits pLen (pLen + 2)).symm ((mulBitsEquiv t hBits).symm yzPair.2 i)
        let coreOk : Bool :=
          if vCore ⟨0, by omega⟩ = false then
            decide (∀ k : Fin (numBlocks * (1 + bodyLen)), vCore ⟨1 + k.1, by omega⟩ = false)
          else
            decide (∀ a : Fin numBlocks,
              let blk := (mulBitsEquiv numBlocks (1 + bodyLen)).symm
                (fun k => vCore ⟨1 + k.1, by omega⟩) a
              if blk ⟨0, by omega⟩ = false then
                ∀ k : Fin bodyLen, blk ⟨1 + k.1, by omega⟩ = false
              else
                let ji := finProdFinEquiv.symm a
                let wu := (addBitsEquiv pLen sLen).symm (fun k => blk ⟨1 + k.1, by omega⟩)
                hashHit ji.1 (hs ji.2) wu.1 = true ∧
                  Q (pairBits (pairBits (pairBits x (List.ofFn wu.1)) (List.ofFn yVec))
                    (List.ofFn wu.2)) = true)
        coreOk && decide (∀ j : Fin totLen, exactLen ≤ j.1 → v j = false)
      else
        false := by
  unfold vvOrWitnessPred
  rw [unpairBits_pairBits]
  dsimp only
  rw [unpairBits_pairBits]

/-- Witness length polynomial for Toda Part 2's single `#P` sum
`S(x) = ∑_{y : Fin (r n) → Bool} todaIter (todaM (r n)) (count(x, y))`. -/
noncomputable def todaSumLenPoly (r w : Polynomial ℕ) : Polynomial ℕ :=
  r + Polynomial.C 4 * (r + Polynomial.C 1) ^ 2 * (w.comp (pairLenPoly r) + Polynomial.C 1)

theorem todaSumLen_le (r w : Polynomial ℕ) (n : ℕ) :
    r.eval n + todaTreeLen ((w.comp (pairLenPoly r)).eval n) (todaM (r.eval n)) ≤
      (todaSumLenPoly r w).eval n := by
  have hTree := todaTreeLen_le ((w.comp (pairLenPoly r)).eval n) (todaM (r.eval n))
  have hPow4 := todaM_pow4_le (r.eval n)
  have hMul :
      4 ^ todaM (r.eval n) * ((w.comp (pairLenPoly r)).eval n + 1) ≤
      4 * (r.eval n + 1) ^ 2 * ((w.comp (pairLenPoly r)).eval n + 1) :=
    Nat.mul_le_mul_right _ hPow4
  have hEval :
      (todaSumLenPoly r w).eval n =
      r.eval n + 4 * (r.eval n + 1) ^ 2 * ((w.comp (pairLenPoly r)).eval n + 1) := by
    simp [todaSumLenPoly]
  omega

/-- Concrete polynomial-time witness predicate for Toda Part 2's single `#P` function
`S(x) = ∑ y, todaIter (todaM (r(|x|))) (witnessCount R w (pairBits x y))`. -/
noncomputable def todaSumWitnessPred (R : List Bool → Bool) (r w : Polynomial ℕ) (z : List Bool) : Bool :=
  let (x, W) := unpairBits z
  let n := x.length
  let rLen := r.eval n
  let wLen := (w.comp (pairLenPoly r)).eval n
  let m := todaM rLen
  let treeLen := todaTreeLen wLen m
  let exactLen := rLen + treeLen
  let totLen := (todaSumLenPoly r w).eval n
  let hle : exactLen ≤ totLen := todaSumLen_le r w n
  let v := listToVec totLen W
  let vCore : Fin exactLen → Bool := fun i => v ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩
  let yT := (addBitsEquiv rLen treeLen).symm vCore
  validTodaTree (fun u => R (pairBits (pairBits x (List.ofFn yT.1)) (List.ofFn u)))
      ((todaTreeEquiv wLen m).symm yT.2) &&
    decide (∀ j : Fin totLen, exactLen ≤ j.1 → v j = false)

theorem todaSumWitnessPred_pairBits (R : List Bool → Bool) (r w : Polynomial ℕ)
    (x W : List Bool) :
    todaSumWitnessPred R r w (pairBits x W) =
      let n := x.length
      let rLen := r.eval n
      let wLen := (w.comp (pairLenPoly r)).eval n
      let m := todaM rLen
      let treeLen := todaTreeLen wLen m
      let exactLen := rLen + treeLen
      let totLen := (todaSumLenPoly r w).eval n
      let hle : exactLen ≤ totLen := todaSumLen_le r w n
      let v := listToVec totLen W
      let vCore : Fin exactLen → Bool := fun i => v ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩
      let yT := (addBitsEquiv rLen treeLen).symm vCore
      validTodaTree (fun u => R (pairBits (pairBits x (List.ofFn yT.1)) (List.ofFn u)))
          ((todaTreeEquiv wLen m).symm yT.2) &&
        decide (∀ j : Fin totLen, exactLen ≤ j.1 → v j = false) := by
  unfold todaSumWitnessPred
  rw [unpairBits_pairBits]

/-- Concrete polynomial-time post-processing predicate for `P^{#P[1]}`:
given `pairBits x (natToBits S)`, checks `2^(r(|x|)) ≤ 2 * ((M - S % M) % M)` where
`M = 2^(2^(todaM (r(|x|))))`. Notice `S % M` depends only on the bottom `2^(todaM (r(|x|))) ≤ 2*(r(|x|)+1)`
bits of `S`, so this runs in `O(r(|x|))` time. -/
def todaExtractPred (r : Polynomial ℕ) (u : List Bool) : Bool :=
  let (x, bits) := unpairBits u
  let rLen := r.eval x.length
  let M := 2 ^ (2 ^ todaM rLen)
  let S := bitsToNat bits
  decide (2 ^ rLen ≤ 2 * ((M - S % M) % M))

/-! ### Minimal Genuine Abstraction of `P` (`TodaPolyClass`) & Consistency Witness -/

/-- A minimal, genuine abstraction of the class `P` of polynomial-time decidable languages,
closed under Boolean operations and the explicit polynomial-time witness-verifier and extraction
combinators required by Toda's theorem. Every field is manifestly polynomial-time computable, and
`TodaPolyClass.allPreds` witnesses consistency. -/
structure TodaPolyClass where
  langs : Set (List Bool → Bool)
  const_mem : ∀ b : Bool, (fun _ => b) ∈ langs
  not_mem : ∀ {L}, L ∈ langs → complLang L ∈ langs
  and_mem : ∀ {L₁ L₂}, L₁ ∈ langs → L₂ ∈ langs → (fun x => L₁ x && L₂ x) ∈ langs
  ofLangWitness_mem : ∀ {L}, L ∈ langs → ofLangWitnessPred L ∈ langs
  ignoreSecondWitness_mem : ∀ {R} (p : Polynomial ℕ),
    R ∈ langs → ignoreSecondWitnessPred R p ∈ langs
  onePlusWitness_mem : ∀ {R} (p : Polynomial ℕ),
    R ∈ langs → onePlusWitnessPred R p ∈ langs
  addWitness_mem : ∀ {R₁ R₂} (p₁ p₂ : Polynomial ℕ),
    R₁ ∈ langs → R₂ ∈ langs → addWitnessPred R₁ R₂ p₁ p₂ ∈ langs
  mulWitness_mem : ∀ {R₁ R₂} (p₁ p₂ : Polynomial ℕ),
    R₁ ∈ langs → R₂ ∈ langs → mulWitnessPred R₁ R₂ p₁ p₂ ∈ langs
  todaPolyWitness_mem : ∀ {R} (p : Polynomial ℕ),
    R ∈ langs → todaPolyWitnessPred R p ∈ langs
  flattenWitness_mem : ∀ {Q} (p s : Polynomial ℕ),
    Q ∈ langs → flattenWitnessPred Q p s ∈ langs
  bpPairWitness_mem : ∀ {Q} (r₁ r₂ s : Polynomial ℕ),
    Q ∈ langs → bpPairWitnessPred Q r₁ r₂ s ∈ langs
  parityBpWitness_mem : ∀ {Q} (p r s : Polynomial ℕ),
    Q ∈ langs → parityBpWitnessPred Q p r s ∈ langs
  vvOrWitness_mem : ∀ {Q} (p r s q : Polynomial ℕ),
    Q ∈ langs → vvOrWitnessPred Q p r s q ∈ langs
  todaSumWitness_mem : ∀ {R} (r w : Polynomial ℕ),
    R ∈ langs → todaSumWitnessPred R r w ∈ langs
  todaExtract_mem : ∀ (r : Polynomial ℕ), todaExtractPred r ∈ langs

/-- Consistency witness: `Set.univ` satisfies every closure axiom of `TodaPolyClass`. -/
def TodaPolyClass.allPreds : TodaPolyClass where
  langs := Set.univ
  const_mem _ := trivial
  not_mem _ := trivial
  and_mem _ _ := trivial
  ofLangWitness_mem _ := trivial
  ignoreSecondWitness_mem _ _ := trivial
  onePlusWitness_mem _ _ := trivial
  addWitness_mem _ _ _ _ := trivial
  mulWitness_mem _ _ _ _ := trivial
  todaPolyWitness_mem _ _ := trivial
  flattenWitness_mem _ _ _ := trivial
  bpPairWitness_mem _ _ _ _ := trivial
  parityBpWitness_mem _ _ _ _ := trivial
  vvOrWitness_mem _ _ _ _ _ := trivial
  todaSumWitness_mem _ _ _ := trivial
  todaExtract_mem _ := trivial

/-! ### Complexity Classes: `PH`, `#P`, `⊕P`, `BP`, `BPExp`, and `P^{#P[1]}` -/

/-- Levels of the Polynomial Hierarchy over `C`:
`PHLevel C true k` is `Σ_k^p` and `PHLevel C false k` is `Π_k^p`, with fixed-length
polynomially bounded witness vectors `w : Fin (p.eval |x|) → Bool`. -/
def PHLevel (C : TodaPolyClass) : Bool → ℕ → Set (List Bool → Bool)
  | _, 0 => C.langs
  | true, k + 1 =>
      { L | ∃ (p : Polynomial ℕ), ∃ R ∈ PHLevel C false k,
          ∀ x : List Bool, L x = true ↔
            ∃ w : Fin (p.eval x.length) → Bool, R (pairBits x (List.ofFn w)) = true }
  | false, k + 1 =>
      { L | ∃ (p : Polynomial ℕ), ∃ R ∈ PHLevel C true k,
          ∀ x : List Bool, L x = true ↔
            ∀ w : Fin (p.eval x.length) → Bool, R (pairBits x (List.ofFn w)) = true }

/-- The `k`-th existential level `Σ_k^p` of the Polynomial Hierarchy. -/
abbrev SigmaP (C : TodaPolyClass) (k : ℕ) : Set (List Bool → Bool) := PHLevel C true k

/-- The `k`-th universal level `Π_k^p` of the Polynomial Hierarchy. -/
abbrev PiP (C : TodaPolyClass) (k : ℕ) : Set (List Bool → Bool) := PHLevel C false k

/-- The Polynomial Hierarchy `PH = ⋃ k, Σ_k^p`. -/
def PH (C : TodaPolyClass) : Set (List Bool → Bool) := ⋃ k : ℕ, SigmaP C k

/-- Complement duality across all levels of `PH`. -/
theorem complLang_mem_phLevel_iff (C : TodaPolyClass) (k : ℕ) :
    ∀ (b : Bool) (L : List Bool → Bool),
      complLang L ∈ PHLevel C b k ↔ L ∈ PHLevel C (!b) k := by
  induction k with
  | zero =>
    intro b L
    constructor
    · intro h
      have h' := C.not_mem h
      simpa [PHLevel] using h'
    · intro h
      exact C.not_mem h
  | succ k ih =>
    intro b L
    cases b with
    | true =>
      constructor
      · rintro ⟨p, R, hR, hSpec⟩
        refine ⟨p, complLang R, (ih true R).mpr hR, fun x => ?_⟩
        have hx := hSpec x
        simp only [complLang_apply, Bool.not_eq_true', Bool.eq_false_iff] at hx ⊢
        constructor
        · intro hLx w hRw
          exact (hx.mpr ⟨w, hRw⟩) hLx
        · intro hall
          by_contra hLx
          obtain ⟨w, hw⟩ := hx.mp hLx
          exact hall w hw
      · rintro ⟨p, R, hR, hSpec⟩
        refine ⟨p, complLang R, (ih false R).mpr hR, fun x => ?_⟩
        have hx := hSpec x
        simp only [complLang_apply, Bool.not_eq_true', Bool.eq_false_iff]
        constructor
        · intro hLx
          by_contra hNo
          push Not at hNo
          exact hLx (hx.mpr hNo)
        · rintro ⟨w, hw⟩ hLx
          exact hw ((hx.mp hLx) w)
    | false =>
      constructor
      · rintro ⟨p, R, hR, hSpec⟩
        refine ⟨p, complLang R, (ih false R).mpr hR, fun x => ?_⟩
        have hx := hSpec x
        simp only [complLang_apply, Bool.not_eq_true', Bool.eq_false_iff] at hx ⊢
        constructor
        · intro hLx
          by_contra hNo
          push Not at hNo
          exact (hx.mpr hNo) hLx
        · rintro ⟨w, hw⟩
          by_contra hLx
          exact hw ((hx.mp hLx) w)
      · rintro ⟨p, R, hR, hSpec⟩
        refine ⟨p, complLang R, (ih true R).mpr hR, fun x => ?_⟩
        have hx := hSpec x
        simp only [complLang_apply, Bool.not_eq_true', Bool.eq_false_iff]
        constructor
        · intro hLx w hRw
          exact hLx (hx.mpr ⟨w, hRw⟩)
        · intro hall hLx
          obtain ⟨w, hw⟩ := hx.mp hLx
          exact hall w hw

/-- The counting class `#P`: exact witness-counting functions `f(x) = #{w ∈ {0,1}^{p(|x|)} | R(x, w)}`. -/
def SharpP (C : TodaPolyClass) : Set (List Bool → ℕ) :=
  { f | ∃ (p : Polynomial ℕ), ∃ R ∈ C.langs, ∀ x : List Bool, f x = witnessCount R p x }

/-- The parity class `⊕P`: languages decided by the parity of a `#P` function. -/
def ParityP (C : TodaPolyClass) : Set (List Bool → Bool) :=
  { L | ∃ (p : Polynomial ℕ), ∃ R ∈ C.langs,
      ∀ x : List Bool, L x = decide (witnessCount R p x % 2 = 1) }

theorem parityP_iff_sharpP (C : TodaPolyClass) (L : List Bool → Bool) :
    L ∈ ParityP C ↔ ∃ f ∈ SharpP C, ∀ x : List Bool, L x = decide (f x % 2 = 1) := by
  constructor
  · rintro ⟨p, R, hR, hSpec⟩
    exact ⟨witnessCount R p, ⟨p, R, hR, fun _ => rfl⟩, hSpec⟩
  · rintro ⟨f, ⟨p, R, hR, hf⟩, hSpec⟩
    exact ⟨p, R, hR, fun x => by rw [hSpec x, hf x]⟩

/-- Bounded-error probabilistic operator `BPAt K q` with error at most `2^(-q(|x|))`. -/
def BPAt (K : Set (List Bool → Bool)) (q : Polynomial ℕ) : Set (List Bool → Bool) :=
  { L | ∃ (r : Polynomial ℕ), ∃ A ∈ K,
      ∀ x : List Bool,
        2 ^ (q.eval x.length) *
          (Finset.univ.filter fun y : Fin (r.eval x.length) → Bool =>
            A (pairBits x (List.ofFn y)) ≠ L x).card ≤ 2 ^ (r.eval x.length) }

/-- Standard Schöning bounded-error probabilistic operator `BP · K` (error `≤ 1/4`). -/
def BP (K : Set (List Bool → Bool)) : Set (List Bool → Bool) :=
  BPAt K (Polynomial.C 2)

/-- Exponentially small error probabilistic operator `BPExp · K` (error `≤ 2^(-q(|x|))`
for *every* polynomial `q`). -/
def BPExp (K : Set (List Bool → Bool)) : Set (List Bool → Bool) :=
  { L | ∀ q : Polynomial ℕ, L ∈ BPAt K q }

theorem bpExp_subset_bp {K : Set (List Bool → Bool)} : BPExp K ⊆ BP K :=
  fun _ hL => hL (Polynomial.C 2)

/-- Deterministic polynomial time with a **single `#P` oracle query** (`P^{#P[1]}`):
`L` is decided by querying a single `#P` function `f` on `x`, encoding `f x` in binary
(`natToBits (f x)` of polynomial length), and applying a polynomial-time decision predicate `D`. -/
def PSharpP1 (C : TodaPolyClass) : Set (List Bool → Bool) :=
  { L | ∃ f ∈ SharpP C, ∃ D ∈ C.langs,
      ∀ x : List Bool, L x = D (pairBits x (natToBits (f x))) }

/-! ### Exact `#P` Closure Properties -/

/-- Constant `1` is in `#P`. -/
theorem sharpP_const_one (C : TodaPolyClass) : (fun _ : List Bool => 1) ∈ SharpP C := by
  refine ⟨0, fun _ => true, C.const_mem true, fun x => ?_⟩
  simp [witnessCount]

/-- `#P` is closed under addition `f + g`. -/
theorem sharpP_add (C : TodaPolyClass) {f g : List Bool → ℕ}
    (hf : f ∈ SharpP C) (hg : g ∈ SharpP C) :
    (fun x => f x + g x) ∈ SharpP C := by
  rcases hf with ⟨p₁, R₁, hR₁, hf⟩
  rcases hg with ⟨p₂, R₂, hR₂, hg⟩
  refine ⟨Polynomial.C 1 + (p₁ + p₂), addWitnessPred R₁ R₂ p₁ p₂,
    C.addWitness_mem p₁ p₂ hR₁ hR₂, fun x => ?_⟩
  dsimp only
  rw [hf x, hg x]
  unfold witnessCount
  have hLen : (Polynomial.C 1 + (p₁ + p₂)).eval x.length =
      1 + (p₁.eval x.length + p₂.eval x.length) := by simp
  have hEq :
      (Finset.univ.filter fun w : Fin ((Polynomial.C 1 + (p₁ + p₂)).eval x.length) → Bool =>
        addWitnessPred R₁ R₂ p₁ p₂ (pairBits x (List.ofFn w)) = true).card =
      (Finset.univ.filter fun w : Fin (1 + (p₁.eval x.length + p₂.eval x.length)) → Bool =>
        if w ⟨0, by omega⟩ = false then
          R₁ (pairBits x (List.ofFn fun i : Fin (p₁.eval x.length) => w ⟨1 + i.1, by omega⟩)) = true ∧
            ∀ j : Fin (p₂.eval x.length), w ⟨1 + p₁.eval x.length + j.1, by omega⟩ = false
        else
          R₂ (pairBits x (List.ofFn fun j : Fin (p₂.eval x.length) =>
              w ⟨1 + p₁.eval x.length + j.1, by omega⟩)) = true ∧
            ∀ i : Fin (p₁.eval x.length), w ⟨1 + i.1, by omega⟩ = false).card := by
    let e : (Fin ((Polynomial.C 1 + (p₁ + p₂)).eval x.length) → Bool) ≃
        (Fin (1 + (p₁.eval x.length + p₂.eval x.length)) → Bool) :=
      Equiv.arrowCongr (finCongr hLen) (Equiv.refl Bool)
    refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, addWitnessPred_pairBits] at hw ⊢
      have hVec : listToVec (1 + (p₁.eval x.length + p₂.eval x.length)) (List.ofFn w) = e w :=
        listToVec_ofFn_congr hLen w
      rw [hVec] at hw
      split_ifs at hw ⊢ <;> simpa [Bool.and_eq_true] using hw
    · intro w₁ _ w₂ _ h
      exact e.injective h
    · intro v hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, addWitnessPred_pairBits] at hv ⊢
      have hVec : listToVec (1 + (p₁.eval x.length + p₂.eval x.length)) (List.ofFn (e.symm v)) = v :=
        listToVec_ofFn_congr_symm hLen v
      rw [hVec]
      split_ifs at hv ⊢ <;> simpa [Bool.and_eq_true] using hv
  rw [hEq]
  exact (card_addWitness
    (fun u : Fin (p₁.eval x.length) → Bool => R₁ (pairBits x (List.ofFn u)))
    (fun v : Fin (p₂.eval x.length) → Bool => R₂ (pairBits x (List.ofFn v)))).symm

/-- `#P` is closed under multiplication `f * g`. -/
theorem sharpP_mul (C : TodaPolyClass) {f g : List Bool → ℕ}
    (hf : f ∈ SharpP C) (hg : g ∈ SharpP C) :
    (fun x => f x * g x) ∈ SharpP C := by
  rcases hf with ⟨p₁, R₁, hR₁, hf⟩
  rcases hg with ⟨p₂, R₂, hR₂, hg⟩
  refine ⟨p₁ + p₂, mulWitnessPred R₁ R₂ p₁ p₂,
    C.mulWitness_mem p₁ p₂ hR₁ hR₂, fun x => ?_⟩
  dsimp only
  rw [hf x, hg x]
  unfold witnessCount
  have hLen : (p₁ + p₂).eval x.length = p₁.eval x.length + p₂.eval x.length := by simp
  let e : (Fin ((p₁ + p₂).eval x.length) → Bool) ≃
      (Fin (p₁.eval x.length + p₂.eval x.length) → Bool) :=
    Equiv.arrowCongr (finCongr hLen) (Equiv.refl Bool)
  have hEq :
      (Finset.univ.filter fun w : Fin ((p₁ + p₂).eval x.length) → Bool =>
        mulWitnessPred R₁ R₂ p₁ p₂ (pairBits x (List.ofFn w)) = true).card =
      (Finset.univ.filter fun w : Fin (p₁.eval x.length + p₂.eval x.length) → Bool =>
        R₁ (pairBits x (List.ofFn ((addBitsEquiv (p₁.eval x.length) (p₂.eval x.length)).symm w).1)) = true ∧
        R₂ (pairBits x (List.ofFn ((addBitsEquiv (p₁.eval x.length) (p₂.eval x.length)).symm w).2)) = true).card := by
    refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mulWitnessPred_pairBits,
        Bool.and_eq_true] at hw ⊢
      have hVec : listToVec (p₁.eval x.length + p₂.eval x.length) (List.ofFn w) = e w :=
        listToVec_ofFn_congr hLen w
      rwa [hVec] at hw
    · intro w₁ _ w₂ _ h; exact e.injective h
    · intro v hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mulWitnessPred_pairBits,
        Bool.and_eq_true] at hv ⊢
      have hVec : listToVec (p₁.eval x.length + p₂.eval x.length) (List.ofFn (e.symm v)) = v :=
        listToVec_ofFn_congr_symm hLen v
      rwa [hVec]
  rw [hEq]
  exact (card_mulWitness
    (fun u : Fin (p₁.eval x.length) → Bool => R₁ (pairBits x (List.ofFn u)))
    (fun v : Fin (p₂.eval x.length) → Bool => R₂ (pairBits x (List.ofFn v)))).symm

/-- `#P` is closed under Toda's polynomial `todaPoly (f x) = 3 * (f x)^4 + 4 * (f x)^3`. -/
theorem sharpP_todaPoly (C : TodaPolyClass) {f : List Bool → ℕ} (hf : f ∈ SharpP C) :
    (fun x => todaPoly (f x)) ∈ SharpP C := by
  rcases hf with ⟨p, R, hR, hf⟩
  refine ⟨Polynomial.C 3 + Polynomial.C 4 * p, todaPolyWitnessPred R p,
    C.todaPolyWitness_mem p hR, fun x => ?_⟩
  dsimp only
  rw [hf x]
  unfold witnessCount
  have hLen : (Polynomial.C 3 + Polynomial.C 4 * p).eval x.length =
      todaTreeLen (p.eval x.length) 1 := by
    simp [todaTreeLen]
  let e : (Fin ((Polynomial.C 3 + Polynomial.C 4 * p).eval x.length) → Bool) ≃
      (Fin (todaTreeLen (p.eval x.length) 1) → Bool) :=
    Equiv.arrowCongr (finCongr hLen) (Equiv.refl Bool)
  have hEq :
      (Finset.univ.filter fun w : Fin ((Polynomial.C 3 + Polynomial.C 4 * p).eval x.length) → Bool =>
        todaPolyWitnessPred R p (pairBits x (List.ofFn w)) = true).card =
      (Finset.univ.filter fun v : Fin (todaTreeLen (p.eval x.length) 1) → Bool =>
        validTodaTree (fun y => R (pairBits x (List.ofFn y)))
          ((todaTreeEquiv (p.eval x.length) 1).symm v) = true).card := by
    refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, todaPolyWitnessPred_pairBits] at hw ⊢
      have hVec : listToVec (todaTreeLen (p.eval x.length) 1) (List.ofFn w) = e w :=
        listToVec_ofFn_congr hLen w
      rwa [hVec] at hw
    · intro w₁ _ w₂ _ h; exact e.injective h
    · intro v hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, todaPolyWitnessPred_pairBits] at hv ⊢
      have hVec : listToVec (todaTreeLen (p.eval x.length) 1) (List.ofFn (e.symm v)) = v :=
        listToVec_ofFn_congr_symm hLen v
      rwa [hVec]
  rw [hEq, card_validTodaTree_bits]
  rfl

/-- `#P` closure under Toda's summed modulus-amplification tower:
`x ↦ ∑_{y : Fin (r |x|) → Bool} todaIter (todaM (r |x|)) (witnessCount R w (pairBits x (List.ofFn y)))`
lies in `#P`! -/
theorem sharpP_todaIter_sum (C : TodaPolyClass) (R : List Bool → Bool) (hR : R ∈ C.langs)
    (r w : Polynomial ℕ) :
    (fun x : List Bool =>
      ∑ y : Fin (r.eval x.length) → Bool,
        todaIter (todaM (r.eval x.length)) (witnessCount R w (pairBits x (List.ofFn y)))) ∈
      SharpP C := by
  refine ⟨todaSumLenPoly r w, todaSumWitnessPred R r w, C.todaSumWitness_mem r w hR, fun x => ?_⟩
  dsimp only
  unfold witnessCount
  let rLen := r.eval x.length
  let wLen := (w.comp (pairLenPoly r)).eval x.length
  let m := todaM rLen
  let treeLen := todaTreeLen wLen m
  let exactLen := rLen + treeLen
  let totLen := (todaSumLenPoly r w).eval x.length
  have hle : exactLen ≤ totLen := todaSumLen_le r w x.length
  -- Strip trailing padding via `card_padBits`.
  have hPad :
      (Finset.univ.filter fun v : Fin totLen → Bool =>
        todaSumWitnessPred R r w (pairBits x (List.ofFn v)) = true).card =
      (Finset.univ.filter fun vCore : Fin exactLen → Bool =>
        let yT := (addBitsEquiv rLen treeLen).symm vCore
        validTodaTree (fun u => R (pairBits (pairBits x (List.ofFn yT.1)) (List.ofFn u)))
          ((todaTreeEquiv wLen m).symm yT.2) = true).card := by
    have hSimp :
        (Finset.univ.filter fun v : Fin totLen → Bool =>
          todaSumWitnessPred R r w (pairBits x (List.ofFn v)) = true) =
        (Finset.univ.filter fun v : Fin totLen → Bool =>
          (let vCore : Fin exactLen → Bool := fun i => v ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩
           let yT := (addBitsEquiv rLen treeLen).symm vCore
           validTodaTree (fun u => R (pairBits (pairBits x (List.ofFn yT.1)) (List.ofFn u)))
             ((todaTreeEquiv wLen m).symm yT.2)) = true ∧
          ∀ j : Fin totLen, exactLen ≤ j.1 → v j = false) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, todaSumWitnessPred_pairBits,
        listToVec_ofFn, Bool.and_eq_true, decide_eq_true_eq]
      rfl
    rw [hSimp]
    exact card_padBits hle (fun vCore =>
      let yT := (addBitsEquiv rLen treeLen).symm vCore
      validTodaTree (fun u => R (pairBits (pairBits x (List.ofFn yT.1)) (List.ofFn u)))
        ((todaTreeEquiv wLen m).symm yT.2))
  rw [hPad]
  -- Split `Fin (rLen + treeLen) → Bool` into `(y, T)` and sum over `y`.
  have hSplit :
      (Finset.univ.filter fun vCore : Fin exactLen → Bool =>
        let yT := (addBitsEquiv rLen treeLen).symm vCore
        validTodaTree (fun u => R (pairBits (pairBits x (List.ofFn yT.1)) (List.ofFn u)))
          ((todaTreeEquiv wLen m).symm yT.2) = true).card =
      (Finset.univ.filter fun p : (Fin rLen → Bool) × (Fin treeLen → Bool) =>
        validTodaTree (fun u => R (pairBits (pairBits x (List.ofFn p.1)) (List.ofFn u)))
          ((todaTreeEquiv wLen m).symm p.2) = true).card := by
    refine Finset.card_bij (fun vCore _ => (addBitsEquiv rLen treeLen).symm vCore) ?_ ?_ ?_
    · intro v hv; simpa using hv
    · intro v₁ _ v₂ _ h; exact (addBitsEquiv rLen treeLen).symm.injective h
    · intro p hp
      refine ⟨addBitsEquiv rLen treeLen p, ?_, (addBitsEquiv rLen treeLen).symm_apply_apply p⟩
      simpa using hp
  rw [hSplit, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.card_filter]
  dsimp only
  rw [card_validTodaTree_bits]
  -- Match leaf witness length `wLen = w.eval (pairBits x (List.ofFn y)).length`.
  have hwLen : wLen = w.eval (pairBits x (List.ofFn y)).length := by
    simp [wLen, Polynomial.eval_comp]
  congr 1
  let e : (Fin wLen → Bool) ≃ (Fin (w.eval (pairBits x (List.ofFn y)).length) → Bool) :=
    Equiv.arrowCongr (finCongr hwLen) (Equiv.refl Bool)
  refine (Finset.card_bij (fun u _ => e u) ?_ ?_ ?_).symm
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    have hOfFn : List.ofFn (e u) = List.ofFn u := by
      apply List.ext_getElem
      · simp [hwLen]
      · intro i h1 h2
        simp [e]
    rwa [hOfFn]
  · intro u₁ _ u₂ _ h; exact e.injective h
  · intro u hu
    refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    have hOfFn : List.ofFn (e.symm u) = List.ofFn u := by
      apply List.ext_getElem
      · simp [hwLen]
      · intro i h1 h2
        simp [e]
    rwa [hOfFn]

/-! ### Exact `⊕P` Closure Properties -/

/-- `P ⊆ ⊕P`. -/
theorem p_subset_parityP (C : TodaPolyClass) : C.langs ⊆ ParityP C := by
  intro L hL
  refine ⟨0, ofLangWitnessPred L, C.ofLangWitness_mem hL, fun x => ?_⟩
  cases hLx : L x <;> simp [witnessCount, ofLangWitnessPred, hLx]

/-- `⊕P` is closed under complement (`1 + #w`). -/
theorem parityP_compl (C : TodaPolyClass) {L : List Bool → Bool} (hL : L ∈ ParityP C) :
    complLang L ∈ ParityP C := by
  rw [parityP_iff_sharpP] at hL ⊢
  rcases hL with ⟨f, hf, hSpec⟩
  refine ⟨fun x => 1 + f x, sharpP_add C (sharpP_const_one C) hf, fun x => ?_⟩
  simp only [complLang_apply, hSpec x]
  by_cases hodd : f x % 2 = 1
  · have h0 : (1 + f x) % 2 = 0 := by omega
    simp [hodd, h0]
  · have h1 : (1 + f x) % 2 = 1 := by omega
    simp [hodd, h1]

/-- `⊕P` is closed under intersection (`#w₁ * #w₂`). -/
theorem parityP_and (C : TodaPolyClass) {L₁ L₂ : List Bool → Bool}
    (h₁ : L₁ ∈ ParityP C) (h₂ : L₂ ∈ ParityP C) :
    (fun x => L₁ x && L₂ x) ∈ ParityP C := by
  rw [parityP_iff_sharpP] at h₁ h₂ ⊢
  rcases h₁ with ⟨f₁, hf₁, hS₁⟩
  rcases h₂ with ⟨f₂, hf₂, hS₂⟩
  refine ⟨fun x => f₁ x * f₂ x, sharpP_mul C hf₁ hf₂, fun x => ?_⟩
  dsimp only
  rw [hS₁ x, hS₂ x]
  by_cases h1 : f₁ x % 2 = 1 <;> by_cases h2 : f₂ x % 2 = 1
  · have hm : (f₁ x * f₂ x) % 2 = 1 := by rw [Nat.mul_mod, h1, h2]
    simp [h1, h2, hm]
  · have h20 : f₂ x % 2 = 0 := by omega
    have hm : (f₁ x * f₂ x) % 2 = 0 := by rw [Nat.mul_mod, h1, h20]
    simp [h1, h2, hm]
  · have h10 : f₁ x % 2 = 0 := by omega
    have hm : (f₁ x * f₂ x) % 2 = 0 := by rw [Nat.mul_mod, h10, h2]
    simp [h1, h2, hm]
  · have h10 : f₁ x % 2 = 0 := by omega
    have hm : (f₁ x * f₂ x) % 2 = 0 := by rw [Nat.mul_mod, h10]; simp
    simp [h1, h2, hm]

/-- `⊕P` is closed under union (De Morgan via complement and intersection). -/
theorem parityP_or (C : TodaPolyClass) {L₁ L₂ : List Bool → Bool}
    (h₁ : L₁ ∈ ParityP C) (h₂ : L₂ ∈ ParityP C) :
    (fun x => L₁ x || L₂ x) ∈ ParityP C := by
  have hEq : (fun x => L₁ x || L₂ x) =
      complLang (fun x => complLang L₁ x && complLang L₂ x) := by
    funext x
    simp only [complLang_apply]
    cases L₁ x <;> cases L₂ x <;> rfl
  rw [hEq]
  exact parityP_compl C (parityP_and C (parityP_compl C h₁) (parityP_compl C h₂))

/-- Ignoring a dummy second component preserves `ParityP C` (used to embed `⊕P ⊆ BPExp · ⊕P`). -/
theorem parityP_ignoreSecond (C : TodaPolyClass) {L : List Bool → Bool} (hL : L ∈ ParityP C) :
    (fun xy => L (unpairBits xy).1) ∈ ParityP C := by
  rcases hL with ⟨p, R, hR, hSpec⟩
  refine ⟨p, ignoreSecondWitnessPred R p, C.ignoreSecondWitness_mem p hR, fun xy => ?_⟩
  dsimp only
  rw [hSpec (unpairBits xy).1]
  congr 1
  unfold witnessCount
  have hle : p.eval (unpairBits xy).1.length ≤ p.eval xy.length :=
    poly_eval_mono p (unpairBits_fst_length_le xy)
  have hSimp :
      (Finset.univ.filter fun w : Fin (p.eval xy.length) → Bool =>
        ignoreSecondWitnessPred R p (pairBits xy (List.ofFn w)) = true) =
      (Finset.univ.filter fun w : Fin (p.eval xy.length) → Bool =>
        R (pairBits (unpairBits xy).1 (List.ofFn fun i : Fin (p.eval (unpairBits xy).1.length) =>
            w ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩)) = true ∧
        ∀ j : Fin (p.eval xy.length), p.eval (unpairBits xy).1.length ≤ j.1 → w j = false) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ignoreSecondWitnessPred_pairBits,
      dif_pos hle, listToVec_ofFn, Bool.and_eq_true, decide_eq_true_eq]
  rw [hSimp, card_padBits hle (fun u => R (pairBits (unpairBits xy).1 (List.ofFn u)))]

/-- Exact closure `⊕ · ⊕P ⊆ ⊕P` (Papadimitriou–Zachos 1983). -/
theorem parity_of_parityP (C : TodaPolyClass) {L A : List Bool → Bool} (p : Polynomial ℕ)
    (hA : A ∈ ParityP C)
    (hSpec : ∀ x : List Bool, L x = decide
      ((Finset.univ.filter fun w : Fin (p.eval x.length) → Bool =>
        A (pairBits x (List.ofFn w)) = true).card % 2 = 1)) :
    L ∈ ParityP C := by
  rcases hA with ⟨s, Q, hQ, hAQ⟩
  refine ⟨flattenLenPoly p s, flattenWitnessPred Q p s, C.flattenWitness_mem p s hQ, fun x => ?_⟩
  rw [hSpec x]
  congr 1
  unfold witnessCount
  let a := p.eval x.length
  let b := (s.comp (pairLenPoly p)).eval x.length
  have hLen : (flattenLenPoly p s).eval x.length = a + b := by simp [flattenLenPoly, a, b]
  let e : (Fin ((flattenLenPoly p s).eval x.length) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) :=
    (Equiv.arrowCongr (finCongr hLen) (Equiv.refl Bool)).trans (addBitsEquiv a b).symm
  have hCard :
      (Finset.univ.filter fun v : Fin ((flattenLenPoly p s).eval x.length) → Bool =>
        flattenWitnessPred Q p s (pairBits x (List.ofFn v)) = true).card =
      (Finset.univ.filter fun wu : (Fin a → Bool) × (Fin b → Bool) =>
        Q (pairBits (pairBits x (List.ofFn wu.1)) (List.ofFn wu.2)) = true).card := by
    refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [flattenWitnessPred_pairBits] at hv
      dsimp only at hv
      have hVec : listToVec (a + b) (List.ofFn v) =
          (Equiv.arrowCongr (finCongr hLen) (Equiv.refl Bool)) v :=
        listToVec_ofFn_congr hLen v
      change Q (pairBits (pairBits x (List.ofFn ((addBitsEquiv a b).symm
          (listToVec (a + b) (List.ofFn v))).1))
        (List.ofFn ((addBitsEquiv a b).symm (listToVec (a + b) (List.ofFn v))).2)) = true at hv
      rw [hVec] at hv
      exact hv
    · intro v₁ _ v₂ _ h; exact e.injective h
    · intro wu hwu
      refine ⟨e.symm wu, ?_, e.apply_symm_apply wu⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwu ⊢
      rw [flattenWitnessPred_pairBits]
      dsimp only
      have hVec : listToVec (a + b) (List.ofFn (e.symm wu)) = addBitsEquiv a b wu := by
        simpa [e] using listToVec_ofFn_congr_symm hLen (addBitsEquiv a b wu)
      change Q (pairBits (pairBits x (List.ofFn ((addBitsEquiv a b).symm
          (listToVec (a + b) (List.ofFn (e.symm wu)))).1))
        (List.ofFn ((addBitsEquiv a b).symm (listToVec (a + b) (List.ofFn (e.symm wu)))).2)) = true
      rw [hVec, (addBitsEquiv a b).symm_apply_apply wu]
      exact hwu
  rw [hCard, parity_flatten (fun w u => Q (pairBits (pairBits x (List.ofFn w)) (List.ofFn u)))]
  congr 1
  congr 1
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hAQ, decide_eq_true_eq]
  -- Match `b = s.eval (pairBits x (List.ofFn w)).length`.
  have hbEq : b = s.eval (pairBits x (List.ofFn w)).length := by
    simp [b, Polynomial.eval_comp]
  let eu : (Fin b → Bool) ≃ (Fin (s.eval (pairBits x (List.ofFn w)).length) → Bool) :=
    Equiv.arrowCongr (finCongr hbEq) (Equiv.refl Bool)
  have hInnerCard :
      (Finset.univ.filter fun u : Fin b → Bool =>
        Q (pairBits (pairBits x (List.ofFn w)) (List.ofFn u)) = true).card =
      witnessCount Q s (pairBits x (List.ofFn w)) := by
    unfold witnessCount
    refine Finset.card_bij (fun u _ => eu u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hOf : List.ofFn (eu u) = List.ofFn u := by
        apply List.ext_getElem
        · simp [hbEq]
        · intro i h1 h2; simp [eu]
      rwa [hOf]
    · intro u₁ _ u₂ _ h; exact eu.injective h
    · intro u hu
      refine ⟨eu.symm u, ?_, eu.apply_symm_apply u⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hOf : List.ofFn (eu.symm u) = List.ofFn u := by
        apply List.ext_getElem
        · simp [hbEq]
        · intro i h1 h2; simp [eu]
      rwa [hOf]
  rw [hInnerCard]

/-!
## Section 6: Toda's Theorem Part 1 (`PH ⊆ BP · ⊕P`)
-/

/-- `⊕P ⊆ BPExp · ⊕P` (zero random bits, zero error). -/
theorem parityP_subset_bpExp_parityP (C : TodaPolyClass) :
    ParityP C ⊆ BPExp (ParityP C) := by
  intro L hL q
  refine ⟨0, fun xy => L (unpairBits xy).1, parityP_ignoreSecond C hL, fun x => ?_⟩
  simp

/-- `P ⊆ BPExp · ⊕P`. -/
theorem p_subset_bpExp_parityP (C : TodaPolyClass) :
    C.langs ⊆ BPExp (ParityP C) :=
  (p_subset_parityP C).trans (parityP_subset_bpExp_parityP C)

/-- `BPExp · ⊕P` is closed under complement (with zero error increase). -/
theorem bpExp_parityP_compl (C : TodaPolyClass) {L : List Bool → Bool}
    (hL : L ∈ BPExp (ParityP C)) : complLang L ∈ BPExp (ParityP C) := by
  intro q
  rcases hL q with ⟨r, A, hA, hErr⟩
  refine ⟨r, complLang A, parityP_compl C hA, fun x => ?_⟩
  have hEq :
      (Finset.univ.filter fun y : Fin (r.eval x.length) → Bool =>
        complLang A (pairBits x (List.ofFn y)) ≠ complLang L x) =
      (Finset.univ.filter fun y : Fin (r.eval x.length) → Bool =>
        A (pairBits x (List.ofFn y)) ≠ L x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, complLang_apply, ne_eq, Bool.not_inj_iff]
  rw [hEq]
  exact hErr x

/-- **Collapse `BPExp · BPExp · ⊕P ⊆ BPExp · ⊕P`:**
combining outer error `2^{-(q+1)}` and inner error `2^{-(q+1)}` yields joint error `≤ 2^{-q}`
with a single `⊕P` predicate. -/
theorem bpExp_bpExp_parityP_subset (C : TodaPolyClass) :
    BPExp (BPExp (ParityP C)) ⊆ BPExp (ParityP C) := by
  intro L hL q
  rcases hL (q + Polynomial.C 1) with ⟨r₁, A, hA, hOuter⟩
  rcases hA (q + Polynomial.C 1) with ⟨r₂, B, ⟨s, Q, hQ, hBQ⟩, hInner⟩
  let rTot := r₁ + r₂.comp (pairLenPoly r₁)
  let B' : List Bool → Bool := fun xy =>
    decide (witnessCount (bpPairWitnessPred Q r₁ r₂ s) (bpPairLenPoly r₁ r₂ s) xy % 2 = 1)
  have hB'Mem : B' ∈ ParityP C :=
    ⟨bpPairLenPoly r₁ r₂ s, bpPairWitnessPred Q r₁ r₂ s,
      C.bpPairWitness_mem r₁ r₂ s hQ, fun _ => rfl⟩
  refine ⟨rTot, B', hB'Mem, fun x => ?_⟩
  let a := r₁.eval x.length
  let b := (r₂.comp (pairLenPoly r₁)).eval x.length
  have hrTot : rTot.eval x.length = a + b := by simp [rTot, a, b]
  let e : (Fin (rTot.eval x.length) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) :=
    (Equiv.arrowCongr (finCongr hrTot) (Equiv.refl Bool)).trans (addBitsEquiv a b).symm
  -- Helper: evaluate `B` on `(x, y₁, y₂)` using `List.ofFn y₂` directly.
  let Bxy : (Fin a → Bool) → (Fin b → Bool) → Bool := fun y₁ y₂ =>
    B (pairBits (pairBits x (List.ofFn y₁)) (List.ofFn y₂))
  have hB'Eval : ∀ y : Fin (rTot.eval x.length) → Bool,
      B' (pairBits x (List.ofFn y)) = Bxy (e y).1 (e y).2 := by
    intro y
    let xy := pairBits x (List.ofFn y)
    let y₁ := (e y).1
    let y₂ := (e y).2
    change decide (witnessCount (bpPairWitnessPred Q r₁ r₂ s) (bpPairLenPoly r₁ r₂ s) xy % 2 = 1) =
      B (pairBits (pairBits x (List.ofFn y₁)) (List.ofFn y₂))
    rw [hBQ]
    congr 1
    unfold witnessCount
    let sLen := (bpPairLenPoly r₁ r₂ s).eval x.length
    let totLen := (bpPairLenPoly r₁ r₂ s).eval xy.length
    have hxyLen : x.length ≤ xy.length := by
      simp only [xy, pairBits_length]
      omega
    have hle : sLen ≤ totLen := poly_eval_mono (bpPairLenPoly r₁ r₂ s) hxyLen
    have hVecY : (addBitsEquiv a b).symm (listToVec (a + b) (List.ofFn y)) = (y₁, y₂) := by
      rw [listToVec_ofFn_congr hrTot y]
      rfl
    have hSimp :
        (Finset.univ.filter fun w : Fin totLen → Bool =>
          bpPairWitnessPred Q r₁ r₂ s (pairBits xy (List.ofFn w)) = true) =
        (Finset.univ.filter fun w : Fin totLen → Bool =>
          Q (pairBits (pairBits (pairBits x (List.ofFn y₁)) (List.ofFn y₂))
            (List.ofFn fun i : Fin sLen => w ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩)) = true ∧
          ∀ j : Fin totLen, sLen ≤ j.1 → w j = false) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, xy]
      rw [bpPairWitnessPred_pairBits]
      dsimp only
      rw [dif_pos hle, hVecY, listToVec_ofFn, Bool.and_eq_true, decide_eq_true_eq]
    rw [hSimp, card_padBits hle (fun u =>
      Q (pairBits (pairBits (pairBits x (List.ofFn y₁)) (List.ofFn y₂)) (List.ofFn u)))]
    have hLenB : b = r₂.eval (pairBits x (List.ofFn y₁)).length := by
      simp [b, Polynomial.eval_comp]
    have hsEq : sLen = s.eval (pairBits (pairBits x (List.ofFn y₁)) (List.ofFn y₂)).length := by
      simp only [sLen, bpPairLenPoly, Polynomial.eval_comp, pairLenPoly_eval, pairBits_length,
        List.length_ofFn, b, a]
    let eu : (Fin sLen → Bool) ≃
        (Fin (s.eval (pairBits (pairBits x (List.ofFn y₁)) (List.ofFn y₂)).length) → Bool) :=
      Equiv.arrowCongr (finCongr hsEq) (Equiv.refl Bool)
    congr 1
    congr 1
    refine Finset.card_bij (fun u _ => eu u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hOf : List.ofFn (eu u) = List.ofFn u := by
        apply List.ext_getElem
        · simp [hsEq]
        · intro i h1 h2; simp [eu]
      rwa [hOf]
    · intro u₁ _ u₂ _ h; exact eu.injective h
    · intro u hu
      refine ⟨eu.symm u, ?_, eu.apply_symm_apply u⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hOf : List.ofFn (eu.symm u) = List.ofFn u := by
        apply List.ext_getElem
        · simp [hsEq]
        · intro i h1 h2; simp [eu]
      rwa [hOf]
  -- Now apply `union_bound_bp_bp`.
  have hCardTransport :
      (Finset.univ.filter fun y : Fin (rTot.eval x.length) → Bool =>
        B' (pairBits x (List.ofFn y)) ≠ L x).card =
      (Finset.univ.filter fun p : (Fin a → Bool) × (Fin b → Bool) =>
        Bxy p.1 p.2 ≠ L x).card := by
    refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rwa [← hB'Eval y]
    · intro y₁ _ y₂ _ h; exact e.injective h
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [hB'Eval (e.symm p), e.apply_symm_apply p]
      exact hp
  rw [hCardTransport]
  have hOuter' :
      2 * 2 ^ (q.eval x.length) *
        (Finset.univ.filter fun y₁ : Fin a → Bool =>
          A (pairBits x (List.ofFn y₁)) ≠ L x).card ≤
        Fintype.card (Fin a → Bool) := by
    have h0 := hOuter x
    simp only [Polynomial.eval_add, Polynomial.eval_C, pow_add, pow_one, mul_comm _ 2] at h0
    simpa [a] using h0
  have hInner' : ∀ y₁ : Fin a → Bool,
      2 * 2 ^ (q.eval x.length) *
        (Finset.univ.filter fun y₂ : Fin b → Bool =>
          Bxy y₁ y₂ ≠ A (pairBits x (List.ofFn y₁))).card ≤
        Fintype.card (Fin b → Bool) := by
    intro y₁
    have hbLen : b = r₂.eval (pairBits x (List.ofFn y₁)).length := by
      simp [b, Polynomial.eval_comp]
    let e₂ : (Fin b → Bool) ≃ (Fin (r₂.eval (pairBits x (List.ofFn y₁)).length) → Bool) :=
      Equiv.arrowCongr (finCongr hbLen) (Equiv.refl Bool)
    have hCard2 :
        (Finset.univ.filter fun y₂ : Fin b → Bool =>
          Bxy y₁ y₂ ≠ A (pairBits x (List.ofFn y₁))).card =
        (Finset.univ.filter fun y₂ : Fin (r₂.eval (pairBits x (List.ofFn y₁)).length) → Bool =>
          B (pairBits (pairBits x (List.ofFn y₁)) (List.ofFn y₂)) ≠
            A (pairBits x (List.ofFn y₁))).card := by
      refine Finset.card_bij (fun y₂ _ => e₂ y₂) ?_ ?_ ?_
      · intro y₂ hy₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bxy] at hy₂ ⊢
        have hOf : List.ofFn (e₂ y₂) = List.ofFn y₂ := by
          apply List.ext_getElem
          · simp [hbLen]
          · intro i h1 h2; simp [e₂]
        rwa [hOf]
      · intro u₁ _ u₂ _ h; exact e₂.injective h
      · intro y₂ hy₂
        refine ⟨e₂.symm y₂, ?_, e₂.apply_symm_apply y₂⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bxy] at hy₂ ⊢
        have hOf : List.ofFn (e₂.symm y₂) = List.ofFn y₂ := by
          apply List.ext_getElem
          · simp [hbLen]
          · intro i h1 h2; simp [e₂]
        rwa [hOf]
    rw [hCard2]
    have h0 := hInner (pairBits x (List.ofFn y₁))
    have hMono : q.eval x.length + 1 ≤ (q + Polynomial.C 1).eval (pairBits x (List.ofFn y₁)).length := by
      have hle : x.length ≤ (pairBits x (List.ofFn y₁)).length := by
        simp only [pairBits_length]; omega
      have := poly_eval_mono (q + Polynomial.C 1) hle
      simpa using this
    have hPowLe : 2 * 2 ^ (q.eval x.length) ≤
        2 ^ ((q + Polynomial.C 1).eval (pairBits x (List.ofFn y₁)).length) := by
      rw [show 2 * 2 ^ (q.eval x.length) = 2 ^ (q.eval x.length + 1) by rw [pow_succ]; ring]
      exact Nat.pow_le_pow_right (by decide) hMono
    calc 2 * 2 ^ (q.eval x.length) *
            (Finset.univ.filter fun y₂ : Fin (r₂.eval (pairBits x (List.ofFn y₁)).length) → Bool =>
              B (pairBits (pairBits x (List.ofFn y₁)) (List.ofFn y₂)) ≠
                A (pairBits x (List.ofFn y₁))).card
        ≤ 2 ^ ((q + Polynomial.C 1).eval (pairBits x (List.ofFn y₁)).length) *
            (Finset.univ.filter fun y₂ : Fin (r₂.eval (pairBits x (List.ofFn y₁)).length) → Bool =>
              B (pairBits (pairBits x (List.ofFn y₁)) (List.ofFn y₂)) ≠
                A (pairBits x (List.ofFn y₁))).card :=
          Nat.mul_le_mul_right _ hPowLe
      _ ≤ 2 ^ (r₂.eval (pairBits x (List.ofFn y₁)).length) := h0
      _ = Fintype.card (Fin b → Bool) := by simp [hbLen]
  have hUB := union_bound_bp_bp (L x)
    (fun y₁ : Fin a → Bool => A (pairBits x (List.ofFn y₁)))
    Bxy (2 ^ (q.eval x.length)) hOuter' hInner'
  have hPowTot : Fintype.card (Fin a → Bool) * Fintype.card (Fin b → Bool) =
      2 ^ (rTot.eval x.length) := by
    simp [hrTot, pow_add]
  rwa [hPowTot] at hUB

/-- **Collapse `⊕ · BPExp · ⊕P ⊆ BPExp · ⊕P`:**
amplifying the inner `BPExp` error below `2^{-(p(|x|) + q(|x|))}` lets a union bound over all
`2^{p(|x|)}` outer parity witnesses switch `⊕` and `BP`, after which `⊕ · ⊕P = ⊕P` collapses
the two parities into one! -/
theorem parity_bpExp_parityP_subset (C : TodaPolyClass) {L M : List Bool → Bool} (p : Polynomial ℕ)
    (hM : M ∈ BPExp (ParityP C))
    (hSpec : ∀ x : List Bool, L x = decide
      ((Finset.univ.filter fun w : Fin (p.eval x.length) → Bool =>
        M (pairBits x (List.ofFn w)) = true).card % 2 = 1)) :
    L ∈ BPExp (ParityP C) := by
  intro q
  rcases hM (p + q) with ⟨r, A, ⟨s, Q, hQ, hAQ⟩, hErr⟩
  let r' := r.comp (pairLenPoly p)
  let B : List Bool → Bool := fun xy =>
    decide (witnessCount (parityBpWitnessPred Q p r s) (parityBpLenPoly p r s) xy % 2 = 1)
  have hBMem : B ∈ ParityP C :=
    ⟨parityBpLenPoly p r s, parityBpWitnessPred Q p r s,
      C.parityBpWitness_mem p r s hQ, fun _ => rfl⟩
  refine ⟨r', B, hBMem, fun x => ?_⟩
  let pLen := p.eval x.length
  let rLen := r'.eval x.length
  let sLen := (s.comp ((pairLenPoly r).comp (pairLenPoly p))).eval x.length
  let Axy : (Fin pLen → Bool) → (Fin rLen → Bool) → Bool := fun w y =>
    A (pairBits (pairBits x (List.ofFn w)) (List.ofFn y))
  -- For every `y : Fin rLen → Bool`, `B (pairBits x y)` computes `Odd #{w | Axy w y}`.
  have hBEval : ∀ y : Fin rLen → Bool,
      B (pairBits x (List.ofFn y)) =
        decide ((Finset.univ.filter fun w : Fin pLen → Bool =>
          Axy w y = true).card % 2 = 1) := by
    intro y
    let xy := pairBits x (List.ofFn y)
    let exactLen := pLen + sLen
    let totLen := (parityBpLenPoly p r s).eval xy.length
    have hxyLen : x.length ≤ xy.length := by simp only [xy, pairBits_length]; omega
    have hle : exactLen ≤ totLen := by
      have hEval : exactLen = (parityBpLenPoly p r s).eval x.length := by
        simp [exactLen, parityBpLenPoly, pLen, sLen]
      rw [hEval]
      exact poly_eval_mono (parityBpLenPoly p r s) hxyLen
    change decide (witnessCount (parityBpWitnessPred Q p r s) (parityBpLenPoly p r s) xy % 2 = 1) = _
    congr 1
    unfold witnessCount
    let corePred : (Fin exactLen → Bool) → Bool := fun vCore =>
      let wu := (addBitsEquiv pLen sLen).symm vCore
      Q (pairBits (pairBits (pairBits x (List.ofFn wu.1)) (List.ofFn y)) (List.ofFn wu.2))
    have hSimp :
        (Finset.univ.filter fun v : Fin totLen → Bool =>
          parityBpWitnessPred Q p r s (pairBits xy (List.ofFn v)) = true) =
        (Finset.univ.filter fun v : Fin totLen → Bool =>
          corePred (fun i => v ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩) = true ∧
          ∀ j : Fin totLen, exactLen ≤ j.1 → v j = false) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, xy]
      rw [parityBpWitnessPred_pairBits]
      dsimp only
      rw [dif_pos hle, listToVec_ofFn, listToVec_ofFn, Bool.and_eq_true, decide_eq_true_eq]
    rw [hSimp, card_padBits hle corePred]
    have hPairCard :
        (Finset.univ.filter fun vCore : Fin exactLen → Bool => corePred vCore = true).card =
        (Finset.univ.filter fun wu : (Fin pLen → Bool) × (Fin sLen → Bool) =>
          Q (pairBits (pairBits (pairBits x (List.ofFn wu.1)) (List.ofFn y)) (List.ofFn wu.2)) = true).card := by
      refine Finset.card_bij (fun vCore _ => (addBitsEquiv pLen sLen).symm vCore) ?_ ?_ ?_
      · intro v hv; simpa [corePred] using hv
      · intro v₁ _ v₂ _ h; exact (addBitsEquiv pLen sLen).symm.injective h
      · intro wu hwu
        refine ⟨addBitsEquiv pLen sLen wu, ?_, (addBitsEquiv pLen sLen).symm_apply_apply wu⟩
        simpa [corePred] using hwu
    rw [hPairCard, parity_flatten (fun w u =>
      Q (pairBits (pairBits (pairBits x (List.ofFn w)) (List.ofFn y)) (List.ofFn u)))]
    congr 1
    congr 1
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Axy, hAQ, decide_eq_true_eq]
    have hsEq : sLen = s.eval (pairBits (pairBits x (List.ofFn w)) (List.ofFn y)).length := by
      simp only [sLen, Polynomial.eval_comp, pairLenPoly_eval, pairBits_length, List.length_ofFn,
        rLen, r', pLen]
    let eu : (Fin sLen → Bool) ≃
        (Fin (s.eval (pairBits (pairBits x (List.ofFn w)) (List.ofFn y)).length) → Bool) :=
      Equiv.arrowCongr (finCongr hsEq) (Equiv.refl Bool)
    have hInnerCard :
        (Finset.univ.filter fun u : Fin sLen → Bool =>
          Q (pairBits (pairBits (pairBits x (List.ofFn w)) (List.ofFn y)) (List.ofFn u)) = true).card =
        witnessCount Q s (pairBits (pairBits x (List.ofFn w)) (List.ofFn y)) := by
      unfold witnessCount
      refine Finset.card_bij (fun u _ => eu u) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        have hOf : List.ofFn (eu u) = List.ofFn u := by
          apply List.ext_getElem
          · simp [hsEq]
          · intro i h1 h2; simp [eu]
        rwa [hOf]
      · intro u₁ _ u₂ _ h; exact eu.injective h
      · intro u hu
        refine ⟨eu.symm u, ?_, eu.apply_symm_apply u⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        have hOf : List.ofFn (eu.symm u) = List.ofFn u := by
          apply List.ext_getElem
          · simp [hsEq]
          · intro i h1 h2; simp [eu]
        rwa [hOf]
    rw [hInnerCard]
  -- Apply `union_bound_parity_bp`.
  have hFilterEq :
      (Finset.univ.filter fun y : Fin rLen → Bool =>
        B (pairBits x (List.ofFn y)) ≠ L x) =
      (Finset.univ.filter fun y : Fin rLen → Bool =>
        decide ((Finset.univ.filter fun w : Fin pLen → Bool =>
          Axy w y = true).card % 2 = 1) ≠
        decide ((Finset.univ.filter fun w : Fin pLen → Bool =>
          M (pairBits x (List.ofFn w)) = true).card % 2 = 1)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hBEval y, hSpec x]
    rfl
  rw [show (Finset.univ.filter fun y : Fin (r'.eval x.length) → Bool =>
        B (pairBits x (List.ofFn y)) ≠ L x) =
      (Finset.univ.filter fun y : Fin rLen → Bool =>
        B (pairBits x (List.ofFn y)) ≠ L x) from rfl, hFilterEq]
  have hBound : ∀ w : Fin pLen → Bool,
      Fintype.card (Fin pLen → Bool) * 2 ^ (q.eval x.length) *
        (Finset.univ.filter fun y : Fin rLen → Bool =>
          Axy w y ≠ M (pairBits x (List.ofFn w))).card ≤
        Fintype.card (Fin rLen → Bool) := by
    intro w
    have hrEq : rLen = r.eval (pairBits x (List.ofFn w)).length := by
      simp [rLen, r', Polynomial.eval_comp]
    let ey : (Fin rLen → Bool) ≃ (Fin (r.eval (pairBits x (List.ofFn w)).length) → Bool) :=
      Equiv.arrowCongr (finCongr hrEq) (Equiv.refl Bool)
    have hCardY :
        (Finset.univ.filter fun y : Fin rLen → Bool =>
          Axy w y ≠ M (pairBits x (List.ofFn w))).card =
        (Finset.univ.filter fun y : Fin (r.eval (pairBits x (List.ofFn w)).length) → Bool =>
          A (pairBits (pairBits x (List.ofFn w)) (List.ofFn y)) ≠
            M (pairBits x (List.ofFn w))).card := by
      refine Finset.card_bij (fun y _ => ey y) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Axy] at hy ⊢
        have hOf : List.ofFn (ey y) = List.ofFn y := by
          apply List.ext_getElem
          · simp [hrEq]
          · intro i h1 h2; simp [ey]
        rwa [hOf]
      · intro y₁ _ y₂ _ h; exact ey.injective h
      · intro y hy
        refine ⟨ey.symm y, ?_, ey.apply_symm_apply y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Axy] at hy ⊢
        have hOf : List.ofFn (ey.symm y) = List.ofFn y := by
          apply List.ext_getElem
          · simp [hrEq]
          · intro i h1 h2; simp [ey]
        rwa [hOf]
    rw [hCardY]
    have h0 := hErr (pairBits x (List.ofFn w))
    have hMono : p.eval x.length + q.eval x.length ≤
        (p + q).eval (pairBits x (List.ofFn w)).length := by
      have hle : x.length ≤ (pairBits x (List.ofFn w)).length := by
        simp only [pairBits_length]; omega
      have := poly_eval_mono (p + q) hle
      simpa using this
    have hPowLe : Fintype.card (Fin pLen → Bool) * 2 ^ (q.eval x.length) ≤
        2 ^ ((p + q).eval (pairBits x (List.ofFn w)).length) := by
      have h1 : Fintype.card (Fin pLen → Bool) * 2 ^ (q.eval x.length) =
          2 ^ (p.eval x.length + q.eval x.length) := by
        simp [pLen, pow_add]
      rw [h1]
      exact Nat.pow_le_pow_right (by decide) hMono
    calc Fintype.card (Fin pLen → Bool) * 2 ^ (q.eval x.length) *
            (Finset.univ.filter fun y : Fin (r.eval (pairBits x (List.ofFn w)).length) → Bool =>
              A (pairBits (pairBits x (List.ofFn w)) (List.ofFn y)) ≠
                M (pairBits x (List.ofFn w))).card
        ≤ 2 ^ ((p + q).eval (pairBits x (List.ofFn w)).length) *
            (Finset.univ.filter fun y : Fin (r.eval (pairBits x (List.ofFn w)).length) → Bool =>
              A (pairBits (pairBits x (List.ofFn w)) (List.ofFn y)) ≠
                M (pairBits x (List.ofFn w))).card :=
          Nat.mul_le_mul_right _ hPowLe
      _ ≤ 2 ^ (r.eval (pairBits x (List.ofFn w)).length) := h0
      _ = Fintype.card (Fin rLen → Bool) := by simp [hrEq]
  have hUB := union_bound_parity_bp Axy
    (fun w : Fin pLen → Bool => M (pairBits x (List.ofFn w)))
    (2 ^ (q.eval x.length)) hBound
  simpa [rLen] using hUB

/-- **Inductive Existential Collapse Step (`∃ · BPExp · ⊕P ⊆ BPExp · ⊕P`):**
Given `L(x) ↔ ∃ w ∈ {0,1}^{p(|x|)}, M(x, w)` with `M ∈ BPExp · ⊕P`:
1. Amplify `M`'s error to `2^{-(p(|x|) + q(|x|) + 1)}` so a union bound over all `2^{p(|x|)}`
   witnesses `w` yields a shared random string `y` correct on *every* `w` simultaneously with
   failure probability `≤ 2^{-(q(|x|) + 1)}`.
2. Apply exponentially amplified Valiant–Vazirani parity isolation (`t = 6 * (q(|x|) + 1)`
   independent affine `𝔽₂` hashes) and express the OR over all `(j, i)` as the single `⊕P`
   count `1 + ∏_{(j, i)} (1 + c(j, i))`, adding at most `2^{-(q(|x|) + 1)}` one-sided error.
Total error is at most `2^{-q(|x|)}`! -/
theorem exists_bpExp_parityP_subset (C : TodaPolyClass) {L M : List Bool → Bool} (p : Polynomial ℕ)
    (hM : M ∈ BPExp (ParityP C))
    (hSpec : ∀ x : List Bool, L x = true ↔
      ∃ w : Fin (p.eval x.length) → Bool, M (pairBits x (List.ofFn w)) = true) :
    L ∈ BPExp (ParityP C) := by
  intro q
  rcases hM (p + q + Polynomial.C 1) with ⟨r, A, ⟨s, Q, hQ, hAQ⟩, hErr⟩
  let rTot := vvRandLenPoly p r q
  let B : List Bool → Bool := fun xy =>
    decide (witnessCount (vvOrWitnessPred Q p r s q) (vvWitnessLenPoly p r s q) xy % 2 = 1)
  have hBMem : B ∈ ParityP C :=
    ⟨vvWitnessLenPoly p r s q, vvOrWitnessPred Q p r s q,
      C.vvOrWitness_mem p r s q hQ, fun _ => rfl⟩
  refine ⟨rTot, B, hBMem, fun x => ?_⟩
  let n := x.length
  let pLen := p.eval n
  let rLen := (r.comp (pairLenPoly p)).eval n
  let t := 6 * (q.eval n + 1)
  let hBits := (pLen + 2) * (pLen + 1)
  let zLen := t * hBits
  let sLen := (s.comp ((pairLenPoly r).comp (pairLenPoly p))).eval n
  have hrTot : rTot.eval n = rLen + zLen := by
    simp [rTot, vvRandLenPoly, rLen, zLen, t, hBits, pLen, n]
  -- Equivalence between raw random bits `Fin (rTot.eval n) → Bool` and `(y, hs)`.
  let eHash : (Fin t → AffineHash pLen (pLen + 2)) ≃ (Fin zLen → Bool) :=
    (Equiv.piCongrRight fun _ => affineHashEquivBits pLen (pLen + 2)).trans
      (mulBitsEquiv t hBits)
  let eRand : (Fin (rTot.eval n) → Bool) ≃
      (Fin rLen → Bool) × (Fin t → AffineHash pLen (pLen + 2)) :=
    ((Equiv.arrowCongr (finCongr hrTot) (Equiv.refl Bool)).trans
      (addBitsEquiv rLen zLen).symm).trans
      (Equiv.prodCongr (Equiv.refl _) eHash.symm)
  -- Helper: evaluate `A` on `(x, w, y)` using `List.ofFn y` directly.
  let Axy : (Fin pLen → Bool) → (Fin rLen → Bool) → Bool := fun w y =>
    A (pairBits (pairBits x (List.ofFn w)) (List.ofFn y))
  -- Key characterization: `B (pairBits x yz) = true ↔ ∃ j i, Odd #{w | Axy w y ∧ hashHit j (hs i) w}`.
  have hBEval : ∀ yz : Fin (rTot.eval n) → Bool,
      B (pairBits x (List.ofFn yz)) = true ↔
        ∃ (j : Fin (pLen + 1)) (i : Fin t),
          (Finset.univ.filter fun w : Fin pLen → Bool =>
            Axy w (eRand yz).1 = true ∧ hashHit j ((eRand yz).2 i) w = true).card % 2 = 1 := by
    intro yz
    let xy := pairBits x (List.ofFn yz)
    let numBlocks := (pLen + 1) * t
    let bodyLen := pLen + sLen
    let exactLen := 1 + numBlocks * (1 + bodyLen)
    let totLen := (vvWitnessLenPoly p r s q).eval xy.length
    have hxyLen : n ≤ xy.length := by simp only [xy, n, pairBits_length]; omega
    have hExactEval : exactLen = (vvWitnessLenPoly p r s q).eval n := by
      simp [exactLen, numBlocks, bodyLen, vvWitnessLenPoly, pLen, t, sLen, n]
    have hle : exactLen ≤ totLen := by
      rw [hExactEval]
      exact poly_eval_mono (vvWitnessLenPoly p r s q) hxyLen
    let yVec := (eRand yz).1
    let hs := (eRand yz).2
    have hYZMatch :
        (addBitsEquiv rLen zLen).symm (listToVec (rLen + zLen) (List.ofFn yz)) =
          (yVec, eHash hs) := by
      rw [listToVec_ofFn_congr hrTot yz]
      simp [yVec, hs, eRand]
    have hHsEq :
        (fun i : Fin t =>
          (affineHashEquivBits pLen (pLen + 2)).symm
            ((mulBitsEquiv t hBits).symm
              ((addBitsEquiv rLen zLen).symm (listToVec (rLen + zLen) (List.ofFn yz))).2 i)) =
        hs := by
      rw [hYZMatch]
      funext i
      simp [eHash]
    have hYEq :
        ((addBitsEquiv rLen zLen).symm (listToVec (rLen + zLen) (List.ofFn yz))).1 = yVec := by
      rw [hYZMatch]
    -- Compute `witnessCount (vvOrWitnessPred Q p r s q) (vvWitnessLenPoly p r s q) xy`.
    change decide (witnessCount (vvOrWitnessPred Q p r s q) (vvWitnessLenPoly p r s q) xy % 2 = 1) =
      true ↔ _
    rw [decide_eq_true_eq]
    unfold witnessCount
    let blockPred : Fin numBlocks → (Fin bodyLen → Bool) → Bool := fun a bu =>
      let ji := finProdFinEquiv.symm a
      let wu := (addBitsEquiv pLen sLen).symm bu
      hashHit ji.1 (hs ji.2) wu.1 &&
        Q (pairBits (pairBits (pairBits x (List.ofFn wu.1)) (List.ofFn yVec)) (List.ofFn wu.2))
    let prodPred : (Fin (numBlocks * (1 + bodyLen)) → Bool) → Bool := fun u =>
      decide (∀ a : Fin numBlocks,
        let blk := (mulBitsEquiv numBlocks (1 + bodyLen)).symm u a
        if blk ⟨0, by omega⟩ = false then
          ∀ k : Fin bodyLen, blk ⟨1 + k.1, by omega⟩ = false
        else
          blockPred a (fun k => blk ⟨1 + k.1, by omega⟩) = true)
    let corePred : (Fin exactLen → Bool) → Bool := fun vCore =>
      if vCore ⟨0, by omega⟩ = false then
        decide (∀ k : Fin (numBlocks * (1 + bodyLen)), vCore ⟨1 + k.1, by omega⟩ = false)
      else
        prodPred (fun k => vCore ⟨1 + k.1, by omega⟩)
    have hSimp :
        (Finset.univ.filter fun v : Fin totLen → Bool =>
          vvOrWitnessPred Q p r s q (pairBits xy (List.ofFn v)) = true) =
        (Finset.univ.filter fun v : Fin totLen → Bool =>
          corePred (fun i => v ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩) = true ∧
          ∀ j : Fin totLen, exactLen ≤ j.1 → v j = false) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, xy]
      rw [vvOrWitnessPred_pairBits]
      dsimp only
      rw [dif_pos hle, listToVec_ofFn, Bool.and_eq_true, decide_eq_true_eq]
      refine and_congr ?_ Iff.rfl
      dsimp only [corePred]
      split_ifs with h0
      · rfl
      · simp only [prodPred, blockPred, decide_eq_true_eq, Bool.and_eq_true]
        refine forall_congr' fun a => ?_
        split_ifs with hblk
        · rfl
        · rw [hYEq]
          have hHsAt : (affineHashEquivBits pLen (pLen + 2)).symm
              ((mulBitsEquiv t hBits).symm
                ((addBitsEquiv rLen zLen).symm (listToVec (rLen + zLen) (List.ofFn yz))).2
                (finProdFinEquiv.symm a).2) = hs (finProdFinEquiv.symm a).2 :=
            congrFun hHsEq (finProdFinEquiv.symm a).2
          rw [hHsAt]
    rw [hSimp, card_padBits hle corePred]
    have hOnePlus :
        (Finset.univ.filter fun vCore : Fin exactLen → Bool => corePred vCore = true).card =
        1 + (Finset.univ.filter fun u : Fin (numBlocks * (1 + bodyLen)) → Bool =>
          prodPred u = true).card := by
      have hRewrite :
          (Finset.univ.filter fun vCore : Fin exactLen → Bool => corePred vCore = true) =
          (Finset.univ.filter fun vCore : Fin exactLen → Bool =>
            if vCore ⟨0, by omega⟩ = false then
              ∀ k : Fin (numBlocks * (1 + bodyLen)), vCore ⟨1 + k.1, by omega⟩ = false
            else
              prodPred (fun k => vCore ⟨1 + k.1, by omega⟩) = true) := by
        ext vCore
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, corePred]
        split_ifs <;> simp
      rw [hRewrite]
      exact card_onePlus prodPred
    rw [hOnePlus]
    have hProd :
        (Finset.univ.filter fun u : Fin (numBlocks * (1 + bodyLen)) → Bool =>
          prodPred u = true).card =
        ∏ a : Fin numBlocks,
          (1 + (Finset.univ.filter fun bu : Fin bodyLen → Bool => blockPred a bu = true).card) := by
      have hSimpProd :
          (Finset.univ.filter fun u : Fin (numBlocks * (1 + bodyLen)) → Bool =>
            prodPred u = true) =
          (Finset.univ.filter fun u : Fin (numBlocks * (1 + bodyLen)) → Bool =>
            ∀ a : Fin numBlocks,
              let blk := (mulBitsEquiv numBlocks (1 + bodyLen)).symm u a
              if blk ⟨0, by omega⟩ = false then
                ∀ k : Fin bodyLen, blk ⟨1 + k.1, by omega⟩ = false
              else
                blockPred a (fun k => blk ⟨1 + k.1, by omega⟩) = true) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, prodPred, decide_eq_true_eq]
      rw [hSimpProd]
      exact card_prodOnePlus blockPred
    rw [hProd, one_add_prod_one_add_mod_two]
    -- Helper lemma for the parity of any single `(j, i)` block.
    have hBlockParityJI : ∀ (j : Fin (pLen + 1)) (i : Fin t),
        (Finset.univ.filter fun bu : Fin bodyLen → Bool =>
          blockPred (finProdFinEquiv (j, i)) bu = true).card % 2 =
        (Finset.univ.filter fun w : Fin pLen → Bool =>
          Axy w yVec = true ∧ hashHit j (hs i) w = true).card % 2 := by
      intro j i
      have hSymm : finProdFinEquiv.symm (finProdFinEquiv (j, i)) = (j, i) :=
        finProdFinEquiv.symm_apply_apply (j, i)
      have hSplit :
          (Finset.univ.filter fun bu : Fin bodyLen → Bool =>
            blockPred (finProdFinEquiv (j, i)) bu = true).card =
          (Finset.univ.filter fun wu : (Fin pLen → Bool) × (Fin sLen → Bool) =>
            (hashHit j (hs i) wu.1 &&
              Q (pairBits (pairBits (pairBits x (List.ofFn wu.1)) (List.ofFn yVec)) (List.ofFn wu.2))) = true).card := by
        refine Finset.card_bij (fun bu _ => (addBitsEquiv pLen sLen).symm bu) ?_ ?_ ?_
        · intro bu hbu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbu ⊢
          dsimp only [blockPred] at hbu
          rw [hSymm] at hbu
          exact hbu
        · intro b₁ _ b₂ _ h; exact (addBitsEquiv pLen sLen).symm.injective h
        · intro wu hwu
          refine ⟨addBitsEquiv pLen sLen wu, ?_, (addBitsEquiv pLen sLen).symm_apply_apply wu⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwu ⊢
          dsimp only [blockPred]
          rw [hSymm, (addBitsEquiv pLen sLen).symm_apply_apply wu]
          exact hwu
      rw [hSplit, parity_flatten (fun w u =>
        hashHit j (hs i) w &&
          Q (pairBits (pairBits (pairBits x (List.ofFn w)) (List.ofFn yVec)) (List.ofFn u)))]
      congr 2
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
      by_cases hh : hashHit j (hs i) w = true
      · simp only [hh, true_and, and_true, Axy, hAQ, decide_eq_true_eq]
        have hsEq : sLen = s.eval (pairBits (pairBits x (List.ofFn w)) (List.ofFn yVec)).length := by
          simp only [sLen, Polynomial.eval_comp, pairLenPoly_eval, pairBits_length,
            List.length_ofFn, rLen, pLen, n]
        let eu : (Fin sLen → Bool) ≃
            (Fin (s.eval (pairBits (pairBits x (List.ofFn w)) (List.ofFn yVec)).length) → Bool) :=
          Equiv.arrowCongr (finCongr hsEq) (Equiv.refl Bool)
        have hInner :
            (Finset.univ.filter fun u : Fin sLen → Bool =>
              Q (pairBits (pairBits (pairBits x (List.ofFn w)) (List.ofFn yVec)) (List.ofFn u)) = true).card =
            witnessCount Q s (pairBits (pairBits x (List.ofFn w)) (List.ofFn yVec)) := by
          unfold witnessCount
          refine Finset.card_bij (fun u _ => eu u) ?_ ?_ ?_
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            have hOf : List.ofFn (eu u) = List.ofFn u := by
              apply List.ext_getElem
              · simp [hsEq]
              · intro k h1 h2; simp [eu]
            rwa [hOf]
          · intro u₁ _ u₂ _ h; exact eu.injective h
          · intro u hu
            refine ⟨eu.symm u, ?_, eu.apply_symm_apply u⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            have hOf : List.ofFn (eu.symm u) = List.ofFn u := by
              apply List.ext_getElem
              · simp [hsEq]
              · intro k h1 h2; simp [eu]
            rwa [hOf]
        rw [hInner]
      · simp [hh]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨(finProdFinEquiv.symm a).1, (finProdFinEquiv.symm a).2, ?_⟩
      have h := hBlockParityJI (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
      rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply a] at h
      rwa [← h]
    · rintro ⟨j, i, hji⟩
      refine ⟨finProdFinEquiv (j, i), ?_⟩
      rwa [hBlockParityJI j i]
  -- Transport the error count from `Fin (rTot.eval n) → Bool` to `(y, hs)`.
  let evalPair : (Fin rLen → Bool) → (Fin t → AffineHash pLen (pLen + 2)) → Bool := fun y hs =>
    decide (∃ (j : Fin (pLen + 1)) (i : Fin t),
      (Finset.univ.filter fun w : Fin pLen → Bool =>
        Axy w y = true ∧ hashHit j (hs i) w = true).card % 2 = 1)
  have hCardTransport :
      (Finset.univ.filter fun yz : Fin (rTot.eval n) → Bool =>
        B (pairBits x (List.ofFn yz)) ≠ L x).card =
      (Finset.univ.filter fun p : (Fin rLen → Bool) × (Fin t → AffineHash pLen (pLen + 2)) =>
        evalPair p.1 p.2 ≠ L x).card := by
    refine Finset.card_bij (fun yz _ => eRand yz) ?_ ?_ ?_
    · intro yz hyz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyz ⊢
      have hEqB : B (pairBits x (List.ofFn yz)) = evalPair (eRand yz).1 (eRand yz).2 := by
        apply Bool.eq_iff_iff.mpr
        simpa [evalPair] using hBEval yz
      rwa [← hEqB]
    · intro y₁ _ y₂ _ h; exact eRand.injective h
    · intro p hp
      refine ⟨eRand.symm p, ?_, eRand.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hEqB : B (pairBits x (List.ofFn (eRand.symm p))) = evalPair p.1 p.2 := by
        apply Bool.eq_iff_iff.mpr
        have h := hBEval (eRand.symm p)
        rw [eRand.apply_symm_apply p] at h
        simpa [evalPair] using h
      rwa [hEqB]
  rw [hCardTransport]
  -- Step 1: Bound `BadY = {y | ∃ w, Axy w y ≠ M (pairBits x w)}` by `2^{-(q n + 1)}`.
  let BadY : Finset (Fin rLen → Bool) :=
    Finset.univ.filter fun y => ∃ w : Fin pLen → Bool, Axy w y ≠ M (pairBits x (List.ofFn w))
  have hBadY : 2 ^ (q.eval n + 1) * BadY.card ≤ Fintype.card (Fin rLen → Bool) := by
    refine union_bound_all_agree Axy (fun w => M (pairBits x (List.ofFn w))) (2 ^ (q.eval n + 1)) ?_
    intro w
    have hrEq : rLen = r.eval (pairBits x (List.ofFn w)).length := by
      simp [rLen, n, Polynomial.eval_comp]
    let ey : (Fin rLen → Bool) ≃ (Fin (r.eval (pairBits x (List.ofFn w)).length) → Bool) :=
      Equiv.arrowCongr (finCongr hrEq) (Equiv.refl Bool)
    have hCardY :
        (Finset.univ.filter fun y : Fin rLen → Bool =>
          Axy w y ≠ M (pairBits x (List.ofFn w))).card =
        (Finset.univ.filter fun y : Fin (r.eval (pairBits x (List.ofFn w)).length) → Bool =>
          A (pairBits (pairBits x (List.ofFn w)) (List.ofFn y)) ≠
            M (pairBits x (List.ofFn w))).card := by
      refine Finset.card_bij (fun y _ => ey y) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Axy] at hy ⊢
        have hOf : List.ofFn (ey y) = List.ofFn y := by
          apply List.ext_getElem
          · simp [hrEq]
          · intro i h1 h2; simp [ey]
        rwa [hOf]
      · intro y₁ _ y₂ _ h; exact ey.injective h
      · intro y hy
        refine ⟨ey.symm y, ?_, ey.apply_symm_apply y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Axy] at hy ⊢
        have hOf : List.ofFn (ey.symm y) = List.ofFn y := by
          apply List.ext_getElem
          · simp [hrEq]
          · intro i h1 h2; simp [ey]
        rwa [hOf]
    rw [hCardY]
    have h0 := hErr (pairBits x (List.ofFn w))
    have hMono : p.eval n + q.eval n + 1 ≤
        (p + q + Polynomial.C 1).eval (pairBits x (List.ofFn w)).length := by
      have hle : n ≤ (pairBits x (List.ofFn w)).length := by
        simp only [n, pairBits_length]; omega
      have := poly_eval_mono (p + q + Polynomial.C 1) hle
      simpa using this
    have hPowLe : Fintype.card (Fin pLen → Bool) * 2 ^ (q.eval n + 1) ≤
        2 ^ ((p + q + Polynomial.C 1).eval (pairBits x (List.ofFn w)).length) := by
      have h1 : Fintype.card (Fin pLen → Bool) * 2 ^ (q.eval n + 1) =
          2 ^ (p.eval n + q.eval n + 1) := by
        simp [pLen, pow_add, mul_assoc]
      rw [h1]
      exact Nat.pow_le_pow_right (by decide) hMono
    calc Fintype.card (Fin pLen → Bool) * 2 ^ (q.eval n + 1) *
            (Finset.univ.filter fun y : Fin (r.eval (pairBits x (List.ofFn w)).length) → Bool =>
              A (pairBits (pairBits x (List.ofFn w)) (List.ofFn y)) ≠
                M (pairBits x (List.ofFn w))).card
        ≤ 2 ^ ((p + q + Polynomial.C 1).eval (pairBits x (List.ofFn w)).length) *
            (Finset.univ.filter fun y : Fin (r.eval (pairBits x (List.ofFn w)).length) → Bool =>
              A (pairBits (pairBits x (List.ofFn w)) (List.ofFn y)) ≠
                M (pairBits x (List.ofFn w))).card :=
          Nat.mul_le_mul_right _ hPowLe
      _ ≤ 2 ^ (r.eval (pairBits x (List.ofFn w)).length) := h0
      _ = Fintype.card (Fin rLen → Bool) := by simp [hrEq]
  -- Step 2: Combine `BadY` with Valiant–Vazirani one-sided amplification on `y ∉ BadY`.
  have hTotCard :
      Fintype.card (Fin rLen → Bool) * Fintype.card (Fin t → AffineHash pLen (pLen + 2)) =
      2 ^ (rTot.eval n) := by
    rw [← Fintype.card_prod, ← Fintype.card_congr eRand]
    simp
  rw [← hTotCard]
  -- For any good `y ∉ BadY`, the inner error over `hs` is at most `2^{-(q n + 1)}`.
  let Ygood : (Fin rLen → Bool) → Bool := fun y =>
    decide (∃ w : Fin pLen → Bool, Axy w y = true)
  have hOuterGood :
      2 * 2 ^ (q.eval n) *
        (Finset.univ.filter fun y : Fin rLen → Bool => Ygood y ≠ L x).card ≤
      Fintype.card (Fin rLen → Bool) := by
    have hSub :
        (Finset.univ.filter fun y : Fin rLen → Bool => Ygood y ≠ L x) ⊆ BadY := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, BadY] at hy ⊢
      by_contra hAll
      push Not at hAll
      apply hy
      apply Bool.eq_iff_iff.mpr
      rw [hSpec x]
      simp only [Ygood, decide_eq_true_eq]
      constructor
      · rintro ⟨w, hw⟩; exact ⟨w, by rwa [← hAll w]⟩
      · rintro ⟨w, hw⟩; exact ⟨w, by rwa [hAll w]⟩
    calc 2 * 2 ^ (q.eval n) *
            (Finset.univ.filter fun y : Fin rLen → Bool => Ygood y ≠ L x).card
        = 2 ^ (q.eval n + 1) *
            (Finset.univ.filter fun y : Fin rLen → Bool => Ygood y ≠ L x).card := by
          rw [pow_succ]; ring
      _ ≤ 2 ^ (q.eval n + 1) * BadY.card := Nat.mul_le_mul_left _ (Finset.card_le_card hSub)
      _ ≤ Fintype.card (Fin rLen → Bool) := hBadY
  have hInnerVV : ∀ y : Fin rLen → Bool,
      2 * 2 ^ (q.eval n) *
        (Finset.univ.filter fun hs : Fin t → AffineHash pLen (pLen + 2) =>
          evalPair y hs ≠ Ygood y).card ≤
      Fintype.card (Fin t → AffineHash pLen (pLen + 2)) := by
    intro y
    have hVV := valiant_vazirani_parity_amplified (fun w : Fin pLen → Bool => Axy w y) (q.eval n + 1)
    by_cases hEx : ∃ w : Fin pLen → Bool, Axy w y = true
    · have hYg : Ygood y = true := by simp [Ygood, hEx]
      have hFiltEq :
          (Finset.univ.filter fun hs : Fin t → AffineHash pLen (pLen + 2) =>
            evalPair y hs ≠ Ygood y) =
          (Finset.univ.filter fun hs : Fin (6 * (q.eval n + 1)) → AffineHash pLen (pLen + 2) =>
            ¬ ∃ (j : Fin (pLen + 1)) (i : Fin (6 * (q.eval n + 1))),
              (Finset.univ.filter fun w : Fin pLen → Bool =>
                Axy w y = true ∧ hashHit j (hs i) w = true).card % 2 = 1) := by
        ext hs
        simp [evalPair, hYg, t]
      rw [hFiltEq, show 2 * 2 ^ (q.eval n) = 2 ^ (q.eval n + 1) by rw [pow_succ]; ring]
      exact hVV.2 hEx
    · have hNone : ∀ w : Fin pLen → Bool, Axy w y = false := by
        intro w
        cases h : Axy w y with
        | false => rfl
        | true => exact False.elim (hEx ⟨w, h⟩)
      have hYg : Ygood y = false := by simp [Ygood, hEx]
      have hEmpty :
          (Finset.univ.filter fun hs : Fin t → AffineHash pLen (pLen + 2) =>
            evalPair y hs ≠ Ygood y) = ∅ := by
        ext hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          ne_eq, not_not, hYg, evalPair, decide_eq_false_iff_not, not_exists]
        intro j i hOdd
        have hEven := hVV.1 hNone hs j i
        omega
      simp [hEmpty]
  exact union_bound_bp_bp (L x) Ygood evalPair (2 ^ (q.eval n)) hOuterGood hInnerVV

/-- **Existential Collapse on `⊕P` (`∃ · ⊕P ⊆ BPExp · ⊕P`):**
direct corollary of `exists_bpExp_parityP_subset` and `parityP_subset_bpExp_parityP`. -/
theorem exists_parityP_subset_bpExp_parityP (C : TodaPolyClass) {L M : List Bool → Bool}
    (p : Polynomial ℕ) (hM : M ∈ ParityP C)
    (hSpec : ∀ x : List Bool, L x = true ↔
      ∃ w : Fin (p.eval x.length) → Bool, M (pairBits x (List.ofFn w)) = true) :
    L ∈ BPExp (ParityP C) :=
  exists_bpExp_parityP_subset C p (parityP_subset_bpExp_parityP C hM) hSpec

/-- **Universal Collapse Step (`∀ · BPExp · ⊕P ⊆ BPExp · ⊕P`):**
by De Morgan duality via `bpExp_parityP_compl` and `exists_bpExp_parityP_subset`. -/
theorem forall_bpExp_parityP_subset (C : TodaPolyClass) {L M : List Bool → Bool} (p : Polynomial ℕ)
    (hM : M ∈ BPExp (ParityP C))
    (hSpec : ∀ x : List Bool, L x = true ↔
      ∀ w : Fin (p.eval x.length) → Bool, M (pairBits x (List.ofFn w)) = true) :
    L ∈ BPExp (ParityP C) := by
  have hCompl : complLang L ∈ BPExp (ParityP C) := by
    refine exists_bpExp_parityP_subset C p (bpExp_parityP_compl C hM) fun x => ?_
    have hx := hSpec x
    simp only [complLang_apply, Bool.not_eq_true', Bool.eq_false_iff]
    constructor
    · intro hLx
      by_contra hNo
      push Not at hNo
      exact hLx (hx.mpr hNo)
    · rintro ⟨w, hw⟩ hLx
      exact hw ((hx.mp hLx) w)
  simpa using bpExp_parityP_compl C hCompl

/-- **Toda's Theorem Part 1 (All Levels of `PH`, Exponential Error):**
for every `k : ℕ` and every quantifier polarity `b : Bool`,
`PHLevel C b k ⊆ BPExp (ParityP C)`. -/
theorem phLevel_subset_bpExp_parityP (C : TodaPolyClass) (k : ℕ) :
    ∀ b : Bool, PHLevel C b k ⊆ BPExp (ParityP C) := by
  induction k with
  | zero =>
    intro b
    exact p_subset_bpExp_parityP C
  | succ k ih =>
    intro b L hL
    cases b with
    | true =>
      rcases hL with ⟨p, R, hR, hSpec⟩
      exact exists_bpExp_parityP_subset C p (ih false hR) hSpec
    | false =>
      rcases hL with ⟨p, R, hR, hSpec⟩
      exact forall_bpExp_parityP_subset C p (ih true hR) hSpec

/-- **Toda's Theorem Part 1 (`PH ⊆ BPExp · ⊕P`):**
every language in the Polynomial Hierarchy lies in `BP · ⊕P` with arbitrarily small
exponential error `≤ 2^(-q(|x|))`. -/
theorem ph_subset_bpExp_parityP (C : TodaPolyClass) :
    PH C ⊆ BPExp (ParityP C) := by
  intro L hL
  rcases Set.mem_iUnion.mp hL with ⟨k, hk⟩
  exact phLevel_subset_bpExp_parityP C k true hk

/-- **Toda's Theorem Part 1 (`PH ⊆ BP · ⊕P`):**
every language in the Polynomial Hierarchy lies in `BP · ⊕P` (error `≤ 1/4`). -/
theorem ph_subset_bp_parityP (C : TodaPolyClass) :
    PH C ⊆ BP (ParityP C) :=
  (ph_subset_bpExp_parityP C).trans bpExp_subset_bp

/-!
## Section 7: Toda's Theorem Part 2 (`BP · ⊕P ⊆ P^{#P[1]}`) and Headline Theorem (`PH ⊆ P^{#P[1]}`)
-/

/-- **Toda's Theorem Part 2 (`BP · ⊕P ⊆ P^{#P[1]}`):**
every language in `BP · ⊕P` is decided in deterministic polynomial time by making a **single**
oracle query to the `#P` function
`S(x) = ∑_{y ∈ {0,1}^{r(|x|)}} todaIter (todaM (r(|x|))) (count(x, y))`
and checking `2^(r(|x|)) ≤ 2 * ((2^(2^(todaM (r(|x|)))) - S(x) % 2^(2^(todaM (r(|x|))))) % 2^(2^(todaM (r(|x|)))))`. -/
theorem bp_parityP_subset_pSharpP1 (C : TodaPolyClass) :
    BP (ParityP C) ⊆ PSharpP1 C := by
  rintro L ⟨r, A, ⟨w, R, hR, hAR⟩, hErr⟩
  let S : List Bool → ℕ := fun x =>
    ∑ y : Fin (r.eval x.length) → Bool,
      todaIter (todaM (r.eval x.length)) (witnessCount R w (pairBits x (List.ofFn y)))
  refine ⟨S, sharpP_todaIter_sum C R hR r w, todaExtractPred r, C.todaExtract_mem r, fun x => ?_⟩
  simp only [todaExtractPred, unpairBits_pairBits, bitsToNat_natToBits]
  have hErr' :
      4 * (Finset.univ.filter fun y : Fin (r.eval x.length) → Bool =>
        decide (witnessCount R w (pairBits x (List.ofFn y)) % 2 = 1) ≠ L x).card ≤
      2 ^ (r.eval x.length) := by
    have h0 := hErr x
    have hEq :
        (Finset.univ.filter fun y : Fin (r.eval x.length) → Bool =>
          A (pairBits x (List.ofFn y)) ≠ L x) =
        (Finset.univ.filter fun y : Fin (r.eval x.length) → Bool =>
          decide (witnessCount R w (pairBits x (List.ofFn y)) % 2 = 1) ≠ L x) := by
      ext y; simp [hAR]
    rw [hEq] at h0
    simpa using h0
  exact toda_threshold_extraction (r.eval x.length)
    (fun y => witnessCount R w (pairBits x (List.ofFn y))) (L x) hErr'

/-- **Toda's Theorem (1991) — Headline Theorem (`PH ⊆ P^{#P[1]}`):**
every language in the entire Polynomial Hierarchy is decided in deterministic polynomial time
with a **single** query to a `#P` oracle. -/
theorem toda_theorem (C : TodaPolyClass) :
    PH C ⊆ PSharpP1 C :=
  (ph_subset_bp_parityP C).trans (bp_parityP_subset_pSharpP1 C)

/-- Corollary: every existential level `Σ_k^p` of `PH` is contained in `P^{#P[1]}`. -/
theorem sigmaP_subset_pSharpP1 (C : TodaPolyClass) (k : ℕ) :
    SigmaP C k ⊆ PSharpP1 C := fun _ hL =>
  toda_theorem C (Set.mem_iUnion.mpr ⟨k, hL⟩)

/-- Corollary: every universal level `Π_k^p` of `PH` is contained in `P^{#P[1]}`. -/
theorem piP_subset_pSharpP1 (C : TodaPolyClass) (k : ℕ) :
    PiP C k ⊆ PSharpP1 C := fun _ hL =>
  bp_parityP_subset_pSharpP1 C (bpExp_subset_bp (phLevel_subset_bpExp_parityP C k false hL))

end ComplexityTheory.TodaTheorem

