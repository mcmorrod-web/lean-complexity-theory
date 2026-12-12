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

public import LeanComplexity.CommunicationComplexity
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Two-Party Communication Complexity (`[PROVED]`)

This module develops the foundational theory of randomized two-party communication complexity on
top of the deterministic protocol model `CommProtocol` in `LeanComplexity.CommunicationComplexity`:

## Structure & Epistemic Status

1. **Section 1 — Public-Coin & Private-Coin Protocols and One-Sided Amplification (`[PROVED]`):**
   - `PubRandProtocol Ω α β γ`: finite public-coin space `[Fintype Ω] [Nonempty Ω]`, protocol
     family `proto : Ω → CommProtocol α β γ`, worst-case cost `depth := max_ω (proto ω).depth`,
     exact error count `errCount`, exact rational error probability `errProb : ℚ`, and bounded-error
     predicate `ComputesWithErr`.
   - `PrivRandProtocol ΩA ΩB α β γ`: private-coin model `CommProtocol (α × ΩA) (β × ΩB) γ`, exact
     inclusion `PrivRandProtocol.toPubRand` preserving depth and error, and explicit coin-transmission
     simulation `PubRandProtocol.toPrivRand` converting `Fin t` public coins into a private-coin
     protocol of depth `≤ Nat.clog 2 t + P.depth`.
   - `amplifyOneSided` / `amplifyOneSidedOr`: `k`-fold independent AND/OR repetition reducing
     one-sided error from `p` to `p ^ k` while multiplying depth by at most `k`.

2. **Section 2 — Exponential Separations for Equality (`EQ_n`) (`[PROVED]`):**
   - **Public-coin $O(1)$ Inner-Product Protocol** (`eqInnerProdProtocol`, `eqPubProtocol`):
     Alice and Bob share `k` uniform random strings `r_1, …, r_k : Fin n → Bool`; Alice sends the
     `k` inner-product bits `⟨x, r_i⟩ mod 2` and Bob sends one verdict bit (`depth = k + 1` in
     Yao's both-parties-output model). Exact error is `0` when `x = y` and `(1 / 2) ^ k` when
     `x ≠ y`, giving an unconditional exponential separation against `minCommDepth_eqFunc`
     ($D(\mathrm{EQ}_n) = n + 1$ for `n ≥ 1`).
   - **Private-coin $O(\log n)$ Polynomial Fingerprinting** (`eqPrivPolyProtocolWithPrime`,
     `eqPrivPolyProtocol`, `eqPolyHash_error`):
     Using Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) to pick a prime
     `3 * n < p ≤ 6 * n`, Alice encodes `x` as a degree-`< n` polynomial `P_x ∈ (ZMod p)[X]`,
     picks private `r : ZMod p`, and sends `(r, P_x(r))` in `2 * Nat.clog 2 p` bits (plus Bob's
     verdict bit, total depth `2 * Nat.clog 2 p + 1 ≤ 2 * Nat.clog 2 (6 * n) + 1`). By
     `Polynomial.card_roots'`, collision probability for `x ≠ y` is at most `(n - 1) / p < 1 / 3`.

3. **Section 3 — Newman's Theorem (1991) (`[PROVED]`):**
   - `newman_chernoff_bound`, `newman_exists_good_sample`, `newman_theorem`, and
     `newman_private_coin_simulation`: via the exponential-moment (Chernoff–Hoeffding) method and
     a union bound over all `|α| * |β|` input pairs, any public-coin protocol with error `≤ ε` can
     be restricted to `t = Nat.ceil (4 * Nat.clog 2 (|α| * |β| + 1) / δ ^ 2) + 1` coins with error
     `≤ ε + δ` on every input pair, converting any public-coin protocol on `{0, 1}^n × {0, 1}^n`
     into a private-coin protocol with `O(log n + log(1 / δ))` additional bits.

4. **Section 4 — Yao's Minimax Principle & Discrepancy Method (`[PROVED]`):**
   - `InputDist`, `uniformDist`, `distErr`, and `yao_minimax_easy`: if a public-coin protocol
     achieves worst-case error `≤ ε`, then for every input distribution `μ` there is a deterministic
     protocol `P.proto ω` of depth `≤ P.depth` with distributional error `≤ ε`.
   - `rectDisc`, `funcDisc`, `discrepancy_lower_bound`, and `pubRand_discrepancy_lower_bound`:
     every deterministic protocol `D` satisfies `1 - 2 * distErr D μ f ≤ 2 ^ D.depth * funcDisc μ f`,
     and hence every public-coin protocol `P` with error `≤ ε` satisfies
     `1 - 2 * ε ≤ 2 ^ P.depth * funcDisc μ f`.

5. **Section 5 — Lindsey's Lemma & Unconditional $\Omega(n)$ Lower Bound for `IP_n` (`[PROVED]`):**
   - `walsh_orthogonality`, `lindsey_lemma`: for all `A, B ⊆ (Fin n → Bool)`,
     `(∑ x ∈ A, ∑ y ∈ B, (-1)^{⟨x, y⟩}) ^ 2 ≤ |A| * |B| * 2 ^ n`.
   - `funcDisc_innerProd_sq_le`: under the uniform distribution, `(funcDisc μ (innerProdFunc n)) ^ 2 ≤ 1 / 2 ^ n`.
   - `innerProd_pubRand_lower_bound` and `innerProd_pubRand_lower_bound_one_third`: every
     public-coin protocol computing `IP_n` with error `ε ≤ 1 / 2` satisfies
     `(1 - 2 * ε) ^ 2 * 2 ^ n ≤ 2 ^ (2 * P.depth)`; in particular for `ε = 1 / 3`,
     `n ≤ 2 * P.depth + 3` and `n / 2 - 2 ≤ P.depth`.

6. **Section 6 — Concrete Verified Expressivity Witnesses (`[PROVED]`):**
   - Verified finite-`n` witnesses for `n = 2, 3, 4` (and `n = 10, 16`) for `eqPubProtocol`,
     `eqPrivPolyProtocolWithPrime`, and `innerProdFunc`.

*References:*
- A. C.-C. Yao, *Probabilistic computations: Toward a unified measure of complexity*, FOCS 1977.
- I. Newman, *Private vs. common random bits in communication complexity*, Information Processing
  Letters 39(2), 1991, pp. 67–71.
- B. Chor and O. Goldreich, *Unbiased bits from sources of weak randomness and probabilistic
  communication complexity*, SIAM J. Comput. 17(2), 1988, pp. 230–261.
- E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997.
- A. Rao and A. Yehudayoff, *Communication Complexity and Applications*, Cambridge University
  Press, 2020.
-/

@[expose] public section

namespace ComplexityTheory.CommunicationRandomized

open ComplexityTheory

/-! ## Section 1: Public-Coin & Private-Coin Randomized Protocols and 1-Sided Amplification -/

/-- A public-coin randomized two-party communication protocol over a finite nonempty coin space `Ω`
is a family of deterministic `CommProtocol` trees indexed by the shared coin outcome `ω : Ω`. -/
structure PubRandProtocol (Ω α β γ : Type*) [Fintype Ω] [Nonempty Ω] where
  /-- The deterministic protocol executed on public coin outcome `ω`. -/
  proto : Ω → CommProtocol α β γ

namespace PubRandProtocol

/-- The worst-case communication cost (maximum depth over all public coin outcomes). -/
def depth {Ω α β γ : Type*} [Fintype Ω] [Nonempty Ω] (P : PubRandProtocol Ω α β γ) : ℕ :=
  Finset.univ.sup fun ω => (P.proto ω).depth

theorem proto_depth_le {Ω α β γ : Type*} [Fintype Ω] [Nonempty Ω]
    (P : PubRandProtocol Ω α β γ) (ω : Ω) :
    (P.proto ω).depth ≤ P.depth :=
  Finset.le_sup (f := fun ω => (P.proto ω).depth) (Finset.mem_univ ω)

theorem depth_le_of_forall {Ω α β γ : Type*} [Fintype Ω] [Nonempty Ω]
    (P : PubRandProtocol Ω α β γ) {d : ℕ} (h : ∀ ω : Ω, (P.proto ω).depth ≤ d) :
    P.depth ≤ d :=
  Finset.sup_le fun ω _ => h ω

theorem exists_proto_depth_eq {Ω α β γ : Type*} [Fintype Ω] [Nonempty Ω]
    (P : PubRandProtocol Ω α β γ) :
    ∃ ω : Ω, (P.proto ω).depth = P.depth := by
  have hne : (Finset.univ : Finset Ω).Nonempty := Finset.univ_nonempty
  obtain ⟨ω, _, hmax⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun ω => (P.proto ω).depth)
  exact ⟨ω, hmax.symm⟩

theorem depth_eq_const {Ω α β γ : Type*} [Fintype Ω] [Nonempty Ω]
    (P : PubRandProtocol Ω α β γ) {d : ℕ} (h : ∀ ω : Ω, (P.proto ω).depth = d) :
    P.depth = d := by
  apply le_antisymm
  · exact P.depth_le_of_forall fun ω => (h ω).le
  · obtain ⟨ω⟩ := ‹Nonempty Ω›
    rw [← h ω]
    exact P.proto_depth_le ω

/-- Exact number of public coin outcomes `ω : Ω` on which `P` errs on input pair `(x, y)`. -/
def errCount {Ω α β γ : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq γ]
    (P : PubRandProtocol Ω α β γ) (f : α → β → γ) (x : α) (y : β) : ℕ :=
  (Finset.univ.filter fun ω => (P.proto ω).eval x y ≠ f x y).card

/-- Exact rational error probability of `P` for `f` on input pair `(x, y)`. -/
def errProb {Ω α β γ : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq γ]
    (P : PubRandProtocol Ω α β γ) (f : α → β → γ) (x : α) (y : β) : ℚ :=
  (P.errCount f x y : ℚ) / (Fintype.card Ω : ℚ)

theorem errCount_le_card {Ω α β γ : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq γ]
    (P : PubRandProtocol Ω α β γ) (f : α → β → γ) (x : α) (y : β) :
    P.errCount f x y ≤ Fintype.card Ω := by
  unfold errCount
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

theorem errProb_nonneg {Ω α β γ : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq γ]
    (P : PubRandProtocol Ω α β γ) (f : α → β → γ) (x : α) (y : β) :
    0 ≤ P.errProb f x y := by
  unfold errProb
  positivity

theorem errProb_le_one {Ω α β γ : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq γ]
    (P : PubRandProtocol Ω α β γ) (f : α → β → γ) (x : α) (y : β) :
    P.errProb f x y ≤ 1 := by
  unfold errProb
  have hpos : (0 : ℚ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_one hpos]
  exact Nat.cast_le.mpr (P.errCount_le_card f x y)

/-- `P` computes `f` with worst-case error probability at most `ε`. -/
def ComputesWithErr {Ω α β γ : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq γ]
    (P : PubRandProtocol Ω α β γ) (f : α → β → γ) (ε : ℚ) : Prop :=
  ∀ x y, P.errProb f x y ≤ ε

/-- One-sided error on `false` inputs (`coRP`-type): whenever `f x y = true`, `P` never errs. -/
def HasOneSidedFalseErr {Ω α β : Type*} [Fintype Ω] [Nonempty Ω]
    (P : PubRandProtocol Ω α β Bool) (f : α → β → Bool) : Prop :=
  ∀ x y, f x y = true → ∀ ω : Ω, (P.proto ω).eval x y = true

/-- One-sided error on `true` inputs (`RP`-type): whenever `f x y = false`, `P` never errs. -/
def HasOneSidedTrueErr {Ω α β : Type*} [Fintype Ω] [Nonempty Ω]
    (P : PubRandProtocol Ω α β Bool) (f : α → β → Bool) : Prop :=
  ∀ x y, f x y = false → ∀ ω : Ω, (P.proto ω).eval x y = false

/-- Embed a deterministic protocol as a public-coin protocol over `Unit` with zero error. -/
def ofDet {α β γ : Type*} (D : CommProtocol α β γ) : PubRandProtocol Unit α β γ where
  proto := fun _ => D

theorem ofDet_depth {α β γ : Type*} (D : CommProtocol α β γ) :
    (ofDet D).depth = D.depth :=
  depth_eq_const (ofDet D) fun _ => rfl

theorem ofDet_computesWithErr {α β γ : Type*} [DecidableEq γ]
    {D : CommProtocol α β γ} {f : α → β → γ} (hD : D.Computes f) :
    (ofDet D).ComputesWithErr f 0 := by
  intro x y
  simp [errProb, errCount, ofDet, hD x y]

end PubRandProtocol

/-! ### Private-Coin Protocols and Binary Coin Encoding -/

/-- A private-coin randomized two-party communication protocol: Alice receives independent private
coins `rA : ΩA`, Bob receives independent private coins `rB : ΩB`, and they run a deterministic
communication protocol `comm` on `(x, rA)` and `(y, rB)`. -/
structure PrivRandProtocol (ΩA ΩB α β γ : Type*)
    [Fintype ΩA] [Nonempty ΩA] [Fintype ΩB] [Nonempty ΩB] where
  /-- The underlying deterministic protocol on augmented inputs `(α × ΩA)` and `(β × ΩB)`. -/
  comm : CommProtocol (α × ΩA) (β × ΩB) γ

namespace PrivRandProtocol

/-- Worst-case communication cost of a private-coin protocol. -/
def depth {ΩA ΩB α β γ : Type*} [Fintype ΩA] [Nonempty ΩA] [Fintype ΩB] [Nonempty ΩB]
    (P : PrivRandProtocol ΩA ΩB α β γ) : ℕ :=
  P.comm.depth

/-- View any private-coin protocol as a public-coin protocol over `ΩA × ΩB` with identical depth
and output distribution. -/
def toPubRand {ΩA ΩB α β γ : Type*} [Fintype ΩA] [Nonempty ΩA] [Fintype ΩB] [Nonempty ΩB]
    (P : PrivRandProtocol ΩA ΩB α β γ) : PubRandProtocol (ΩA × ΩB) α β γ where
  proto r := (P.comm.mapAlice (fun x => (x, r.1))).mapBob (fun y => (y, r.2))

theorem toPubRand_eval {ΩA ΩB α β γ : Type*} [Fintype ΩA] [Nonempty ΩA] [Fintype ΩB] [Nonempty ΩB]
    (P : PrivRandProtocol ΩA ΩB α β γ) (r : ΩA × ΩB) (x : α) (y : β) :
    (P.toPubRand.proto r).eval x y = P.comm.eval (x, r.1) (y, r.2) := by
  simp [toPubRand]

theorem toPubRand_depth {ΩA ΩB α β γ : Type*} [Fintype ΩA] [Nonempty ΩA] [Fintype ΩB] [Nonempty ΩB]
    (P : PrivRandProtocol ΩA ΩB α β γ) :
    P.toPubRand.depth = P.depth :=
  PubRandProtocol.depth_eq_const P.toPubRand fun _ => by simp [toPubRand, depth]

/-- Exact rational error probability of a private-coin protocol on `(x, y)`. -/
def errProb {ΩA ΩB α β γ : Type*} [Fintype ΩA] [Nonempty ΩA] [Fintype ΩB] [Nonempty ΩB]
    [DecidableEq γ] (P : PrivRandProtocol ΩA ΩB α β γ) (f : α → β → γ) (x : α) (y : β) : ℚ :=
  P.toPubRand.errProb f x y

/-- `P` computes `f` with worst-case error probability at most `ε`. -/
def ComputesWithErr {ΩA ΩB α β γ : Type*} [Fintype ΩA] [Nonempty ΩA] [Fintype ΩB] [Nonempty ΩB]
    [DecidableEq γ] (P : PrivRandProtocol ΩA ΩB α β γ) (f : α → β → γ) (ε : ℚ) : Prop :=
  P.toPubRand.ComputesWithErr f ε

end PrivRandProtocol

/-- Binary encoding of a natural number `m` into `b` bits (LSB first). -/
def natToBits (b m : ℕ) : Fin b → Bool :=
  fun i => (m / 2 ^ (i : ℕ)) % 2 == 1

/-- Decode a `b`-bit vector (LSB first) back to a natural number. -/
def bitsToNat {b : ℕ} (v : Fin b → Bool) : ℕ :=
  ∑ i : Fin b, if v i then 2 ^ (i : ℕ) else 0

theorem bitsToNat_natToBits_mod (b m : ℕ) : bitsToNat (natToBits b m) = m % 2 ^ b := by
  induction b with
  | zero =>
    simp [bitsToNat, Nat.mod_one]
  | succ b ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_castSucc]
    have hlow : (∑ i : Fin b, if natToBits (b + 1) m i.castSucc then 2 ^ (i.castSucc : ℕ) else 0) =
        bitsToNat (natToBits b m) := by
      unfold bitsToNat natToBits
      rfl
    rw [hlow, ih]
    simp only [natToBits, Fin.val_last, beq_iff_eq]
    have hmod : m % 2 ^ (b + 1) = m % 2 ^ b + 2 ^ b * ((m / 2 ^ b) % 2) := by
      rw [pow_succ, Nat.mod_mul]
    rw [hmod]
    have hbit : (m / 2 ^ b) % 2 = 0 ∨ (m / 2 ^ b) % 2 = 1 := by omega
    rcases hbit with h0 | h1
    · simp [h0]
    · simp [h1]

theorem bitsToNat_natToBits {b m : ℕ} (hm : m < 2 ^ b) : bitsToNat (natToBits b m) = m := by
  rw [bitsToNat_natToBits_mod, Nat.mod_eq_of_lt hm]

/-- Concatenate two `b`-bit vectors into a `2 * b`-bit vector. -/
def pairBits (b : ℕ) (u v : Fin b → Bool) : Fin (2 * b) → Bool :=
  fun i => if h : (i : ℕ) < b then u ⟨i.1, h⟩ else v ⟨i.1 - b, by omega⟩

/-- Extract the first `b` bits of a `2 * b`-bit vector. -/
def fstBits (b : ℕ) (w : Fin (2 * b) → Bool) : Fin b → Bool :=
  fun i => w ⟨i.1, by omega⟩

/-- Extract the second `b` bits of a `2 * b`-bit vector. -/
def sndBits (b : ℕ) (w : Fin (2 * b) → Bool) : Fin b → Bool :=
  fun i => w ⟨b + i.1, by omega⟩

@[simp]
theorem fstBits_pairBits (b : ℕ) (u v : Fin b → Bool) :
    fstBits b (pairBits b u v) = u := by
  ext i
  simp [fstBits, pairBits, i.isLt]

@[simp]
theorem sndBits_pairBits (b : ℕ) (u v : Fin b → Bool) :
    sndBits b (pairBits b u v) = v := by
  ext i
  have hnot : ¬ (b + (i : ℕ) < b) := by omega
  simp [sndBits, pairBits, hnot]

/-- Alice sends `b` private bits `v : Fin b → Bool` one by one and then executes the deterministic
protocol `F v` on `(x, y)`. -/
def aliceSendBitsThen {α β γ : Type*} :
    (b : ℕ) → ((Fin b → Bool) → CommProtocol α β γ) →
      CommProtocol (α × (Fin b → Bool)) (β × Unit) γ
  | 0, F => ((F Fin.elim0).mapAlice Prod.fst).mapBob Prod.fst
  | b + 1, F =>
      .alice (fun p => p.2 0)
        ((aliceSendBitsThen b (fun v => F (Fin.cons false v))).mapAlice
          (fun p => (p.1, Fin.tail p.2)))
        ((aliceSendBitsThen b (fun v => F (Fin.cons true v))).mapAlice
          (fun p => (p.1, Fin.tail p.2)))

theorem eval_aliceSendBitsThen {α β γ : Type*} :
    ∀ (b : ℕ) (F : (Fin b → Bool) → CommProtocol α β γ)
      (x : α) (v : Fin b → Bool) (y : β),
      (aliceSendBitsThen b F).eval (x, v) (y, ()) = (F v).eval x y
  | 0, F, x, v, y => by
      have hv : v = Fin.elim0 := Subsingleton.elim _ _
      subst hv
      simp [aliceSendBitsThen]
  | b + 1, F, x, v, y => by
      simp only [aliceSendBitsThen, CommProtocol.eval, CommProtocol.eval_mapAlice]
      cases hv0 : v 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [eval_aliceSendBitsThen b (fun v' => F (Fin.cons false v')) x (Fin.tail v) y]
        have hcons : Fin.cons false (Fin.tail v) = v := by
          rw [← hv0]
          exact Fin.cons_self_tail v
        rw [hcons]
      · simp only [↓reduceIte]
        rw [eval_aliceSendBitsThen b (fun v' => F (Fin.cons true v')) x (Fin.tail v) y]
        have hcons : Fin.cons true (Fin.tail v) = v := by
          rw [← hv0]
          exact Fin.cons_self_tail v
        rw [hcons]

theorem depth_aliceSendBitsThen_le {α β γ : Type*} :
    ∀ (b : ℕ) (F : (Fin b → Bool) → CommProtocol α β γ) (d : ℕ),
      (∀ v, (F v).depth ≤ d) → (aliceSendBitsThen b F).depth ≤ b + d
  | 0, F, d, hd => by
      simpa [aliceSendBitsThen] using hd Fin.elim0
  | b + 1, F, d, hd => by
      simp only [aliceSendBitsThen, CommProtocol.depth, CommProtocol.depth_mapAlice]
      have hl := depth_aliceSendBitsThen_le b (fun v => F (Fin.cons false v)) d (fun v => hd _)
      have hr := depth_aliceSendBitsThen_le b (fun v => F (Fin.cons true v)) d (fun v => hd _)
      omega

/-- Convert any public-coin protocol over `Fin t` (`t ≥ 1`) into a private-coin protocol in which
Alice draws `i : Fin t` privately, sends its `Nat.clog 2 t`-bit binary encoding to Bob, and then
both parties run `P.proto i`. -/
def PubRandProtocol.toPrivRand {t : ℕ} [NeZero t] {α β γ : Type*}
    (P : PubRandProtocol (Fin t) α β γ) : PrivRandProtocol (Fin t) Unit α β γ where
  comm :=
    (aliceSendBitsThen (Nat.clog 2 t) fun v =>
      if h : bitsToNat v < t then P.proto ⟨bitsToNat v, h⟩ else P.proto ⟨0, NeZero.pos t⟩).mapAlice
      (fun p => (p.1, natToBits (Nat.clog 2 t) p.2.val))

theorem PubRandProtocol.toPrivRand_depth_le {t : ℕ} [NeZero t] {α β γ : Type*}
    (P : PubRandProtocol (Fin t) α β γ) :
    P.toPrivRand.depth ≤ Nat.clog 2 t + P.depth := by
  unfold PrivRandProtocol.depth toPrivRand
  rw [CommProtocol.depth_mapAlice]
  apply depth_aliceSendBitsThen_le
  intro v
  split_ifs
  · exact P.proto_depth_le _
  · exact P.proto_depth_le _

theorem PubRandProtocol.toPrivRand_eval {t : ℕ} [NeZero t] {α β γ : Type*}
    (P : PubRandProtocol (Fin t) α β γ) (i : Fin t) (x : α) (y : β) :
    P.toPrivRand.comm.eval (x, i) (y, ()) = (P.proto i).eval x y := by
  unfold toPrivRand
  rw [CommProtocol.eval_mapAlice, eval_aliceSendBitsThen]
  have hlt : i.val < 2 ^ Nat.clog 2 t := lt_of_lt_of_le i.isLt (Nat.le_pow_clog (by decide) t)
  rw [bitsToNat_natToBits hlt]
  simp [i.isLt]

theorem PubRandProtocol.toPrivRand_errProb {t : ℕ} [NeZero t] {α β γ : Type*} [DecidableEq γ]
    (P : PubRandProtocol (Fin t) α β γ) (f : α → β → γ) (x : α) (y : β) :
    P.toPrivRand.errProb f x y = P.errProb f x y := by
  unfold PrivRandProtocol.errProb errProb errCount
  have hcard :
      (Finset.univ.filter fun r : Fin t × Unit =>
        (P.toPrivRand.toPubRand.proto r).eval x y ≠ f x y).card =
      (Finset.univ.filter fun i : Fin t => (P.proto i).eval x y ≠ f x y).card := by
    refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rwa [PrivRandProtocol.toPubRand_eval, P.toPrivRand_eval] at hr
    · intro r₁ _ r₂ _ h
      exact Prod.ext h (Subsingleton.elim _ _)
    · intro i hi
      refine ⟨(i, ()), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rwa [PrivRandProtocol.toPubRand_eval, P.toPrivRand_eval]
  rw [hcard]
  simp

theorem PubRandProtocol.toPrivRand_computesWithErr {t : ℕ} [NeZero t] {α β γ : Type*}
    [DecidableEq γ] {P : PubRandProtocol (Fin t) α β γ} {f : α → β → γ} {ε : ℚ}
    (hP : P.ComputesWithErr f ε) :
    P.toPrivRand.ComputesWithErr f ε := by
  intro x y
  change P.toPrivRand.errProb f x y ≤ ε
  rw [P.toPrivRand_errProb]
  exact hP x y

/-! ### Sequential Composition and One-Sided Error Amplification -/

/-- Short-circuiting sequential AND of two Boolean deterministic protocols. -/
def seqAnd {α β : Type*} :
    CommProtocol α β Bool → CommProtocol α β Bool → CommProtocol α β Bool
  | .leaf false, _ => .leaf false
  | .leaf true, Q => Q
  | .alice msg l r, Q => .alice msg (seqAnd l Q) (seqAnd r Q)
  | .bob msg l r, Q => .bob msg (seqAnd l Q) (seqAnd r Q)

theorem eval_seqAnd {α β : Type*} (P Q : CommProtocol α β Bool) (x : α) (y : β) :
    (seqAnd P Q).eval x y = (P.eval x y && Q.eval x y) := by
  induction P with
  | leaf b => cases b <;> simp [seqAnd, CommProtocol.eval]
  | alice msg l r ihl ihr =>
      simp only [seqAnd, CommProtocol.eval]
      split_ifs <;> simp [ihl, ihr]
  | bob msg l r ihl ihr =>
      simp only [seqAnd, CommProtocol.eval]
      split_ifs <;> simp [ihl, ihr]

theorem depth_seqAnd_le {α β : Type*} (P Q : CommProtocol α β Bool) :
    (seqAnd P Q).depth ≤ P.depth + Q.depth := by
  induction P with
  | leaf b => cases b <;> simp [seqAnd, CommProtocol.depth]
  | alice _ l r ihl ihr =>
      simp only [seqAnd, CommProtocol.depth]
      omega
  | bob _ l r ihl ihr =>
      simp only [seqAnd, CommProtocol.depth]
      omega

/-- Short-circuiting sequential OR of two Boolean deterministic protocols. -/
def seqOr {α β : Type*} :
    CommProtocol α β Bool → CommProtocol α β Bool → CommProtocol α β Bool
  | .leaf true, _ => .leaf true
  | .leaf false, Q => Q
  | .alice msg l r, Q => .alice msg (seqOr l Q) (seqOr r Q)
  | .bob msg l r, Q => .bob msg (seqOr l Q) (seqOr r Q)

theorem eval_seqOr {α β : Type*} (P Q : CommProtocol α β Bool) (x : α) (y : β) :
    (seqOr P Q).eval x y = (P.eval x y || Q.eval x y) := by
  induction P with
  | leaf b => cases b <;> simp [seqOr, CommProtocol.eval]
  | alice msg l r ihl ihr =>
      simp only [seqOr, CommProtocol.eval]
      split_ifs <;> simp [ihl, ihr]
  | bob msg l r ihl ihr =>
      simp only [seqOr, CommProtocol.eval]
      split_ifs <;> simp [ihl, ihr]

theorem depth_seqOr_le {α β : Type*} (P Q : CommProtocol α β Bool) :
    (seqOr P Q).depth ≤ P.depth + Q.depth := by
  induction P with
  | leaf b => cases b <;> simp [seqOr, CommProtocol.depth]
  | alice _ l r ihl ihr =>
      simp only [seqOr, CommProtocol.depth]
      omega
  | bob _ l r ihl ihr =>
      simp only [seqOr, CommProtocol.depth]
      omega

/-- Run `k` Boolean deterministic protocols sequentially and take the logical AND of outputs. -/
def repeatAnd {α β : Type*} :
    (k : ℕ) → (Fin k → CommProtocol α β Bool) → CommProtocol α β Bool
  | 0, _ => .leaf true
  | k + 1, ps => seqAnd (ps 0) (repeatAnd k (fun i => ps i.succ))

theorem eval_repeatAnd_eq_true {α β : Type*} :
    ∀ (k : ℕ) (ps : Fin k → CommProtocol α β Bool) (x : α) (y : β),
      (repeatAnd k ps).eval x y = true ↔ ∀ i : Fin k, (ps i).eval x y = true
  | 0, _, _, _ => by simp [repeatAnd, CommProtocol.eval]
  | k + 1, ps, x, y => by
      simp only [repeatAnd, eval_seqAnd, Bool.and_eq_true, eval_repeatAnd_eq_true]
      exact ⟨fun ⟨h0, hs⟩ i => Fin.cases h0 hs i, fun h => ⟨h 0, fun i => h i.succ⟩⟩

theorem depth_repeatAnd_le {α β : Type*} :
    ∀ (k : ℕ) (ps : Fin k → CommProtocol α β Bool) (d : ℕ),
      (∀ i, (ps i).depth ≤ d) → (repeatAnd k ps).depth ≤ k * d
  | 0, _, _, _ => by simp [repeatAnd, CommProtocol.depth]
  | k + 1, ps, d, hd => by
      have h1 := depth_seqAnd_le (ps 0) (repeatAnd k (fun i => ps i.succ))
      have h2 := depth_repeatAnd_le k (fun i => ps i.succ) d (fun i => hd i.succ)
      have h0 := hd 0
      simp only [repeatAnd]
      calc
        (seqAnd (ps 0) (repeatAnd k (fun i => ps i.succ))).depth
            ≤ (ps 0).depth + (repeatAnd k (fun i => ps i.succ)).depth := h1
        _ ≤ d + k * d := Nat.add_le_add h0 h2
        _ = (k + 1) * d := by ring

/-- Run `k` Boolean deterministic protocols sequentially and take the logical OR of outputs. -/
def repeatOr {α β : Type*} :
    (k : ℕ) → (Fin k → CommProtocol α β Bool) → CommProtocol α β Bool
  | 0, _ => .leaf false
  | k + 1, ps => seqOr (ps 0) (repeatOr k (fun i => ps i.succ))

theorem eval_repeatOr_eq_false {α β : Type*} :
    ∀ (k : ℕ) (ps : Fin k → CommProtocol α β Bool) (x : α) (y : β),
      (repeatOr k ps).eval x y = false ↔ ∀ i : Fin k, (ps i).eval x y = false
  | 0, _, _, _ => by simp [repeatOr, CommProtocol.eval]
  | k + 1, ps, x, y => by
      simp only [repeatOr, eval_seqOr, Bool.or_eq_false_iff, eval_repeatOr_eq_false]
      exact ⟨fun ⟨h0, hs⟩ i => Fin.cases h0 hs i, fun h => ⟨h 0, fun i => h i.succ⟩⟩

theorem depth_repeatOr_le {α β : Type*} :
    ∀ (k : ℕ) (ps : Fin k → CommProtocol α β Bool) (d : ℕ),
      (∀ i, (ps i).depth ≤ d) → (repeatOr k ps).depth ≤ k * d
  | 0, _, _, _ => by simp [repeatOr, CommProtocol.depth]
  | k + 1, ps, d, hd => by
      have h1 := depth_seqOr_le (ps 0) (repeatOr k (fun i => ps i.succ))
      have h2 := depth_repeatOr_le k (fun i => ps i.succ) d (fun i => hd i.succ)
      have h0 := hd 0
      simp only [repeatOr]
      calc
        (seqOr (ps 0) (repeatOr k (fun i => ps i.succ))).depth
            ≤ (ps 0).depth + (repeatOr k (fun i => ps i.succ)).depth := h1
        _ ≤ d + k * d := Nat.add_le_add h0 h2
        _ = (k + 1) * d := by ring

/-- `k`-fold independent AND-repetition for amplifying one-sided error on `false` inputs (`coRP`).
Reduces error probability from `p` to `p ^ k` while multiplying depth by at most `k`. -/
def amplifyOneSided {Ω α β : Type*} [Fintype Ω] [Nonempty Ω]
    (P : PubRandProtocol Ω α β Bool) (k : ℕ) :
    PubRandProtocol (Fin k → Ω) α β Bool where
  proto ωs := repeatAnd k fun i => P.proto (ωs i)

theorem amplifyOneSided_depth_le {Ω α β : Type*} [Fintype Ω] [Nonempty Ω]
    (P : PubRandProtocol Ω α β Bool) (k : ℕ) :
    (amplifyOneSided P k).depth ≤ k * P.depth :=
  PubRandProtocol.depth_le_of_forall _ fun ωs =>
    depth_repeatAnd_le k (fun i => P.proto (ωs i)) P.depth fun i => P.proto_depth_le (ωs i)

theorem amplifyOneSided_hasOneSidedFalseErr {Ω α β : Type*} [Fintype Ω] [Nonempty Ω]
    {P : PubRandProtocol Ω α β Bool} {f : α → β → Bool}
    (h1 : P.HasOneSidedFalseErr f) (k : ℕ) :
    (amplifyOneSided P k).HasOneSidedFalseErr f := by
  intro x y hxy ωs
  exact (eval_repeatAnd_eq_true k (fun i => P.proto (ωs i)) x y).mpr fun i => h1 x y hxy (ωs i)

theorem amplifyOneSided_errProb_true {Ω α β : Type*} [Fintype Ω] [Nonempty Ω]
    {P : PubRandProtocol Ω α β Bool} {f : α → β → Bool}
    (h1 : P.HasOneSidedFalseErr f) (k : ℕ) {x : α} {y : β} (hxy : f x y = true) :
    (amplifyOneSided P k).errProb f x y = 0 := by
  unfold PubRandProtocol.errProb PubRandProtocol.errCount
  have hempty :
      (Finset.univ.filter fun ωs : Fin k → Ω =>
        ((amplifyOneSided P k).proto ωs).eval x y ≠ f x y) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro ωs _
    push Not
    rw [hxy]
    exact amplifyOneSided_hasOneSidedFalseErr h1 k x y hxy ωs
  simp [hempty]

/-- Helper cardinality identity: the tuples `ωs : Fin k → Ω` all belonging to a finset `E` have
cardinality `E.card ^ k`. -/
theorem card_pi_mem_finset {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (E : Finset Ω) (k : ℕ) :
    (Finset.univ.filter fun ωs : Fin k → Ω => ∀ i : Fin k, ωs i ∈ E).card = E.card ^ k := by
  have hEq :
      (Finset.univ.filter fun ωs : Fin k → Ω => ∀ i : Fin k, ωs i ∈ E) =
      Fintype.piFinset (fun _ : Fin k => E) := by
    ext ωs
    simp [Fintype.mem_piFinset]
  rw [hEq, Fintype.card_piFinset]
  simp

theorem amplifyOneSided_errProb_false {Ω α β : Type*} [Fintype Ω] [Nonempty Ω]
    (P : PubRandProtocol Ω α β Bool) (f : α → β → Bool) (k : ℕ)
    {x : α} {y : β} (hxy : f x y = false) :
    (amplifyOneSided P k).errProb f x y = (P.errProb f x y) ^ k := by
  classical
  unfold PubRandProtocol.errProb PubRandProtocol.errCount
  let E : Finset Ω := Finset.univ.filter fun ω => (P.proto ω).eval x y ≠ f x y
  have hfilt :
      (Finset.univ.filter fun ωs : Fin k → Ω =>
        ((amplifyOneSided P k).proto ωs).eval x y ≠ f x y) =
      Finset.univ.filter fun ωs : Fin k → Ω => ∀ i : Fin k, ωs i ∈ E := by
    ext ωs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hxy, ne_eq,
      Bool.not_eq_false, amplifyOneSided, eval_repeatAnd_eq_true, E]
  rw [hfilt, card_pi_mem_finset E k, Fintype.card_fun, Fintype.card_fin]
  rw [div_pow, Nat.cast_pow, Nat.cast_pow]

theorem amplifyOneSided_computesWithErr {Ω α β : Type*} [Fintype Ω] [Nonempty Ω]
    {P : PubRandProtocol Ω α β Bool} {f : α → β → Bool} {ε : ℚ}
    (h1 : P.HasOneSidedFalseErr f) (hP : P.ComputesWithErr f ε) (k : ℕ) :
    (amplifyOneSided P k).ComputesWithErr f (ε ^ k) := by
  intro x y
  have hε0 : 0 ≤ ε := (P.errProb_nonneg f x y).trans (hP x y)
  cases hxy : f x y
  · rw [amplifyOneSided_errProb_false P f k hxy]
    exact pow_le_pow_left₀ (P.errProb_nonneg f x y) (hP x y) k
  · rw [amplifyOneSided_errProb_true h1 k hxy]
    exact pow_nonneg hε0 k

/-- `k`-fold independent OR-repetition for amplifying one-sided error on `true` inputs (`RP`). -/
def amplifyOneSidedOr {Ω α β : Type*} [Fintype Ω] [Nonempty Ω]
    (P : PubRandProtocol Ω α β Bool) (k : ℕ) :
    PubRandProtocol (Fin k → Ω) α β Bool where
  proto ωs := repeatOr k fun i => P.proto (ωs i)

theorem amplifyOneSidedOr_depth_le {Ω α β : Type*} [Fintype Ω] [Nonempty Ω]
    (P : PubRandProtocol Ω α β Bool) (k : ℕ) :
    (amplifyOneSidedOr P k).depth ≤ k * P.depth :=
  PubRandProtocol.depth_le_of_forall _ fun ωs =>
    depth_repeatOr_le k (fun i => P.proto (ωs i)) P.depth fun i => P.proto_depth_le (ωs i)

theorem amplifyOneSidedOr_errProb_false {Ω α β : Type*} [Fintype Ω] [Nonempty Ω]
    {P : PubRandProtocol Ω α β Bool} {f : α → β → Bool}
    (h1 : P.HasOneSidedTrueErr f) (k : ℕ) {x : α} {y : β} (hxy : f x y = false) :
    (amplifyOneSidedOr P k).errProb f x y = 0 := by
  unfold PubRandProtocol.errProb PubRandProtocol.errCount
  have hempty :
      (Finset.univ.filter fun ωs : Fin k → Ω =>
        ((amplifyOneSidedOr P k).proto ωs).eval x y ≠ f x y) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro ωs _
    push Not
    rw [hxy]
    exact (eval_repeatOr_eq_false k (fun i => P.proto (ωs i)) x y).mpr fun i => h1 x y hxy (ωs i)
  simp [hempty]

theorem amplifyOneSidedOr_errProb_true {Ω α β : Type*} [Fintype Ω] [Nonempty Ω]
    (P : PubRandProtocol Ω α β Bool) (f : α → β → Bool) (k : ℕ)
    {x : α} {y : β} (hxy : f x y = true) :
    (amplifyOneSidedOr P k).errProb f x y = (P.errProb f x y) ^ k := by
  classical
  unfold PubRandProtocol.errProb PubRandProtocol.errCount
  let E : Finset Ω := Finset.univ.filter fun ω => (P.proto ω).eval x y ≠ f x y
  have hfilt :
      (Finset.univ.filter fun ωs : Fin k → Ω =>
        ((amplifyOneSidedOr P k).proto ωs).eval x y ≠ f x y) =
      Finset.univ.filter fun ωs : Fin k → Ω => ∀ i : Fin k, ωs i ∈ E := by
    ext ωs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hxy, ne_eq,
      Bool.not_eq_true, amplifyOneSidedOr, eval_repeatOr_eq_false, E]
  rw [hfilt, card_pi_mem_finset E k, Fintype.card_fun, Fintype.card_fin]
  rw [div_pow, Nat.cast_pow, Nat.cast_pow]

theorem amplifyOneSidedOr_computesWithErr {Ω α β : Type*} [Fintype Ω] [Nonempty Ω]
    {P : PubRandProtocol Ω α β Bool} {f : α → β → Bool} {ε : ℚ}
    (h1 : P.HasOneSidedTrueErr f) (hP : P.ComputesWithErr f ε) (k : ℕ) :
    (amplifyOneSidedOr P k).ComputesWithErr f (ε ^ k) := by
  intro x y
  have hε0 : 0 ≤ ε := (P.errProb_nonneg f x y).trans (hP x y)
  cases hxy : f x y
  · rw [amplifyOneSidedOr_errProb_false h1 k hxy]
    exact pow_nonneg hε0 k
  · rw [amplifyOneSidedOr_errProb_true P f k hxy]
    exact pow_le_pow_left₀ (P.errProb_nonneg f x y) (hP x y) k

/-! ## Section 2: Inner Product & Exponential Separation for Equality (`EQ_n`) -/

/-- The `n`-bit Inner Product modulo 2 function `IP_n : {0, 1}^n × {0, 1}^n → Bool`:
returns `true` iff the number of coordinates `i` with `x i = true ∧ y i = true` is odd. -/
def innerProdFunc (n : ℕ) (x y : Fin n → Bool) : Bool :=
  (Finset.univ.filter fun i : Fin n => x i && y i).card % 2 == 1

/-- Integer `{±1}` character of a Boolean value (`false ↦ 1`, `true ↦ -1`). -/
def boolSignInt (b : Bool) : ℤ :=
  if b then -1 else 1

/-- Rational `{±1}` character of a Boolean value (`false ↦ 1`, `true ↦ -1`). -/
def boolSign (b : Bool) : ℚ :=
  if b then -1 else 1

@[simp]
theorem boolSignInt_cast_rat (b : Bool) : (boolSignInt b : ℚ) = boolSign b := by
  cases b <;> rfl

theorem boolSignInt_mul_self (b : Bool) : boolSignInt b * boolSignInt b = 1 := by
  cases b <;> rfl

theorem boolSign_mul_eq (a b : Bool) :
    boolSign a * boolSign b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> norm_num [boolSign]

theorem boolSignInt_mul_eq (a b : Bool) :
    boolSignInt a * boolSignInt b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> rfl

/-- Factorization of the Walsh–Hadamard character `(-1)^{⟨x, y⟩}` across coordinates. -/
theorem boolSignInt_innerProdFunc (n : ℕ) (x y : Fin n → Bool) :
    boolSignInt (innerProdFunc n x y) = ∏ i : Fin n, if x i && y i then (-1 : ℤ) else 1 := by
  have hprod :
      (∏ i : Fin n, if x i && y i then (-1 : ℤ) else 1) =
      (-1 : ℤ) ^ (Finset.univ.filter fun i : Fin n => x i && y i).card := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [hprod]
  unfold boolSignInt innerProdFunc
  set c := (Finset.univ.filter fun i : Fin n => x i && y i).card
  rcases Nat.even_or_odd c with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk]
    have hmod : (k + k) % 2 = 0 := by omega
    rw [hmod]
    simp only [show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [← two_mul, pow_mul]
    norm_num
  · rw [hk]
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    rw [hmod]
    simp only [beq_self_eq_true, ↓reduceIte, pow_succ, pow_mul]
    norm_num

/-- Orthogonality of Walsh–Hadamard characters over `{0, 1}^n`:
`∑ r, (-1)^{⟨x, r⟩} (-1)^{⟨y, r⟩} = 2 ^ n` if `x = y` and `0` if `x ≠ y`. -/
theorem walsh_orthogonality (n : ℕ) (x y : Fin n → Bool) :
    (∑ r : Fin n → Bool,
      boolSignInt (innerProdFunc n x r) * boolSignInt (innerProdFunc n y r)) =
    if x = y then (2 ^ n : ℤ) else 0 := by
  have hterm : ∀ r : Fin n → Bool,
      boolSignInt (innerProdFunc n x r) * boolSignInt (innerProdFunc n y r) =
      ∏ i : Fin n,
        ((if x i && r i then (-1 : ℤ) else 1) * (if y i && r i then (-1 : ℤ) else 1)) := by
    intro r
    rw [boolSignInt_innerProdFunc, boolSignInt_innerProdFunc, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (f := fun (i : Fin n) (b : Bool) =>
    (if x i && b then (-1 : ℤ) else 1) * (if y i && b then (-1 : ℤ) else 1))]
  have hcoord : ∀ i : Fin n,
      (∑ b : Bool, (if x i && b then (-1 : ℤ) else 1) * (if y i && b then (-1 : ℤ) else 1)) =
      if x i = y i then (2 : ℤ) else 0 := by
    intro i
    rw [Fintype.sum_bool]
    cases x i <;> cases y i <;> decide
  simp_rw [hcoord]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp only [hxy, ↓reduceIte]
    rcases Function.ne_iff.mp hxy with ⟨i, hi⟩
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

/-- Exact collision count for random inner-product hashing: for `x ≠ y`, exactly half of all
`r : Fin n → Bool` satisfy `⟨x, r⟩ = ⟨y, r⟩`. -/
theorem card_innerProd_eq_mul_two {n : ℕ} {x y : Fin n → Bool} (hne : x ≠ y) :
    (Finset.univ.filter fun r : Fin n → Bool =>
      innerProdFunc n x r = innerProdFunc n y r).card * 2 = 2 ^ n := by
  have horth := walsh_orthogonality n x y
  simp only [hne, ↓reduceIte] at horth
  simp_rw [boolSignInt_mul_eq] at horth
  let S := Finset.univ.filter fun r : Fin n → Bool => innerProdFunc n x r = innerProdFunc n y r
  let T := Finset.univ.filter fun r : Fin n → Bool => innerProdFunc n x r ≠ innerProdFunc n y r
  have hsum :
      (∑ r : Fin n → Bool, if innerProdFunc n x r = innerProdFunc n y r then (1 : ℤ) else -1) =
      (S.card : ℤ) - (T.card : ℤ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    simp only [nsmul_eq_mul, mul_one, mul_neg, sub_eq_add_neg, S, T]
  rw [hsum] at horth
  have htot : S.card + T.card = 2 ^ n := by
    have hdisj : Disjoint S T := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : S ∪ T = Finset.univ := by
      ext r
      simp [S, T, em]
    rw [hunion]
    simp
  change S.card * 2 = 2 ^ n
  omega

/-! ### Part 2A: Public-Coin $O(1)$ Inner-Product Protocol for `EQ_n` -/

/-- Single-round deterministic inner-product equality test for fixed public coin `r : Fin n → Bool`:
Alice sends `⟨x, r⟩ mod 2` (1 bit) and Bob replies with the verdict `⟨x, r⟩ = ⟨y, r⟩` (1 bit). -/
def eqInnerProdDet (n : ℕ) (r : Fin n → Bool) :
    CommProtocol (Fin n → Bool) (Fin n → Bool) Bool :=
  .alice (fun x => innerProdFunc n x r)
    (.bob (fun y => innerProdFunc n y r) (.leaf true) (.leaf false))
    (.bob (fun y => innerProdFunc n y r) (.leaf false) (.leaf true))

theorem eqInnerProdDet_depth (n : ℕ) (r : Fin n → Bool) :
    (eqInnerProdDet n r).depth = 2 := rfl

theorem eqInnerProdDet_eval (n : ℕ) (r x y : Fin n → Bool) :
    (eqInnerProdDet n r).eval x y = decide (innerProdFunc n x r = innerProdFunc n y r) := by
  unfold eqInnerProdDet
  simp only [CommProtocol.eval]
  by_cases h1 : innerProdFunc n x r = true <;> by_cases h2 : innerProdFunc n y r = true <;>
    simp [h1, h2]

/-- Single-round public-coin inner-product protocol for `EQ_n` (`depth = 2`, exact one-sided error
`0` when `x = y` and `1 / 2` when `x ≠ y`). -/
def eqInnerProdProtocol (n : ℕ) :
    PubRandProtocol (Fin n → Bool) (Fin n → Bool) (Fin n → Bool) Bool where
  proto r := eqInnerProdDet n r

theorem eqInnerProdProtocol_depth (n : ℕ) :
    (eqInnerProdProtocol n).depth = 2 :=
  PubRandProtocol.depth_eq_const _ (eqInnerProdDet_depth n)

theorem eqInnerProdProtocol_hasOneSidedFalseErr (n : ℕ) :
    (eqInnerProdProtocol n).HasOneSidedFalseErr (eqFunc n) := by
  intro x y hxy r
  simp only [eqFunc, decide_eq_true_eq] at hxy
  subst hxy
  simp [eqInnerProdProtocol, eqInnerProdDet_eval]

theorem eqInnerProdProtocol_errProb_eq (n : ℕ) (x : Fin n → Bool) :
    (eqInnerProdProtocol n).errProb (eqFunc n) x x = 0 := by
  unfold PubRandProtocol.errProb PubRandProtocol.errCount
  have hempty :
      (Finset.univ.filter fun r : Fin n → Bool =>
        ((eqInnerProdProtocol n).proto r).eval x x ≠ eqFunc n x x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro r _
    simp [eqInnerProdProtocol, eqInnerProdDet_eval, eqFunc]
  simp [hempty]

theorem eqInnerProdProtocol_errProb_ne {n : ℕ} {x y : Fin n → Bool} (hne : x ≠ y) :
    (eqInnerProdProtocol n).errProb (eqFunc n) x y = 1 / 2 := by
  unfold PubRandProtocol.errProb PubRandProtocol.errCount
  have hfilt :
      (Finset.univ.filter fun r : Fin n → Bool =>
        ((eqInnerProdProtocol n).proto r).eval x y ≠ eqFunc n x y) =
      Finset.univ.filter fun r : Fin n → Bool => innerProdFunc n x r = innerProdFunc n y r := by
    ext r
    simp [eqInnerProdProtocol, eqInnerProdDet_eval, eqFunc, hne]
  rw [hfilt]
  have hmul := card_innerProd_eq_mul_two hne
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  have hpos : (2 ^ n : ℚ) ≠ 0 := by positivity
  rw [div_eq_div_iff hpos (by norm_num : (2 : ℚ) ≠ 0), one_mul]
  exact_mod_cast hmul

theorem eqInnerProdProtocol_computesWithErr (n : ℕ) :
    (eqInnerProdProtocol n).ComputesWithErr (eqFunc n) (1 / 2) := by
  intro x y
  by_cases h : x = y
  · subst h
    rw [eqInnerProdProtocol_errProb_eq]
    norm_num
  · rw [eqInnerProdProtocol_errProb_ne h]

/-- `k`-hash batched deterministic protocol for `EQ_n`: Alice sends all `k` inner-product bits
`⟨x, r_0⟩, …, ⟨x, r_{k-1}⟩` and Bob replies with one verdict bit (`depth = k + 1`). -/
def eqPubDetProtocol (n k : ℕ) (rs : Fin k → Fin n → Bool) :
    CommProtocol (Fin n → Bool) (Fin n → Bool) Bool :=
  (CommProtocol.aliceSendPrefix k fun (a : Fin k → Bool) (y : Fin n → Bool) =>
    decide (∀ i : Fin k, a i = innerProdFunc n y (rs i))).mapAlice
    (fun x i => innerProdFunc n x (rs i))

theorem eqPubDetProtocol_depth (n k : ℕ) (rs : Fin k → Fin n → Bool) :
    (eqPubDetProtocol n k rs).depth = k + 1 := by
  unfold eqPubDetProtocol
  rw [CommProtocol.depth_mapAlice, CommProtocol.aliceSendPrefix_depth]

theorem eqPubDetProtocol_eval (n k : ℕ) (rs : Fin k → Fin n → Bool) (x y : Fin n → Bool) :
    (eqPubDetProtocol n k rs).eval x y =
      decide (∀ i : Fin k, innerProdFunc n x (rs i) = innerProdFunc n y (rs i)) := by
  unfold eqPubDetProtocol
  rw [CommProtocol.eval_mapAlice, CommProtocol.aliceSendPrefix_computes]

/-- `k`-round public-coin equality protocol (`depth = k + 1`, exact one-sided error `0` on `x = y`
and `(1 / 2) ^ k` on `x ≠ y`). -/
def eqPubProtocol (n k : ℕ) :
    PubRandProtocol (Fin k → Fin n → Bool) (Fin n → Bool) (Fin n → Bool) Bool where
  proto rs := eqPubDetProtocol n k rs

theorem eqPubProtocol_depth (n k : ℕ) :
    (eqPubProtocol n k).depth = k + 1 :=
  PubRandProtocol.depth_eq_const _ (eqPubDetProtocol_depth n k)

theorem eqPubProtocol_hasOneSidedFalseErr (n k : ℕ) :
    (eqPubProtocol n k).HasOneSidedFalseErr (eqFunc n) := by
  intro x y hxy rs
  simp only [eqFunc, decide_eq_true_eq] at hxy
  subst hxy
  simp [eqPubProtocol, eqPubDetProtocol_eval]

theorem eqPubProtocol_errProb_eq (n k : ℕ) (x : Fin n → Bool) :
    (eqPubProtocol n k).errProb (eqFunc n) x x = 0 := by
  unfold PubRandProtocol.errProb PubRandProtocol.errCount
  have hempty :
      (Finset.univ.filter fun rs : Fin k → Fin n → Bool =>
        ((eqPubProtocol n k).proto rs).eval x x ≠ eqFunc n x x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro rs _
    simp [eqPubProtocol, eqPubDetProtocol_eval, eqFunc]
  simp [hempty]

theorem eqPubProtocol_errProb_ne {n : ℕ} (k : ℕ) {x y : Fin n → Bool} (hne : x ≠ y) :
    (eqPubProtocol n k).errProb (eqFunc n) x y = (1 / 2 : ℚ) ^ k := by
  unfold PubRandProtocol.errProb PubRandProtocol.errCount
  let E : Finset (Fin n → Bool) :=
    Finset.univ.filter fun r => innerProdFunc n x r = innerProdFunc n y r
  have hfilt :
      (Finset.univ.filter fun rs : Fin k → Fin n → Bool =>
        ((eqPubProtocol n k).proto rs).eval x y ≠ eqFunc n x y) =
      Finset.univ.filter fun rs : Fin k → Fin n → Bool => ∀ i : Fin k, rs i ∈ E := by
    ext rs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eqPubProtocol, eqPubDetProtocol_eval,
      eqFunc, hne, decide_false, ne_eq, decide_eq_false_iff_not, not_not, E]
  rw [hfilt, card_pi_mem_finset E k, Fintype.card_fun, Fintype.card_fin]
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  rw [hcard, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← div_pow]
  have hsingle : (E.card : ℚ) / (2 ^ n : ℚ) = 1 / 2 := by
    have hmul := card_innerProd_eq_mul_two hne
    have hpos : (2 ^ n : ℚ) ≠ 0 := by positivity
    rw [div_eq_div_iff hpos (by norm_num : (2 : ℚ) ≠ 0), one_mul]
    exact_mod_cast hmul
  rw [hsingle]

theorem eqPubProtocol_computesWithErr (n k : ℕ) :
    (eqPubProtocol n k).ComputesWithErr (eqFunc n) ((1 / 2 : ℚ) ^ k) := by
  intro x y
  by_cases h : x = y
  · subst h
    rw [eqPubProtocol_errProb_eq]
    positivity
  · rw [eqPubProtocol_errProb_ne k h]

/-- Unconditional separation between public-coin randomized and deterministic communication
complexity of `EQ_n`: for every `k ≥ 1` and `n ≥ k + 1`, `eqPubProtocol n k` achieves error
`(1 / 2) ^ k` with constant depth `k + 1`, strictly below the deterministic complexity
`minCommDepth (eqFunc n) = n + 1`. -/
theorem eq_pubRand_vs_det_separation {n k : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ n) :
    (eqPubProtocol n k).depth = k + 1 ∧
    minCommDepth (eqFunc n) = n + 1 ∧
    (eqPubProtocol n k).depth < minCommDepth (eqFunc n) ∧
    (eqPubProtocol n k).ComputesWithErr (eqFunc n) ((1 / 2 : ℚ) ^ k) := by
  have hd : (eqPubProtocol n k).depth = k + 1 := eqPubProtocol_depth n k
  have hmin : minCommDepth (eqFunc n) = n + 1 := minCommDepth_eqFunc (by omega)
  exact ⟨hd, hmin, by omega, eqPubProtocol_computesWithErr n k⟩

/-! ### Part 2B: Private-Coin $O(\log n)$ Polynomial Fingerprinting for `EQ_n` -/

/-- Encode an `n`-bit vector `x : Fin n → Bool` as a degree-`< n` polynomial over `ZMod p`. -/
noncomputable def boolVecToPoly (p n : ℕ) (x : Fin n → Bool) : Polynomial (ZMod p) :=
  ∑ i : Fin n, Polynomial.C (if x i then (1 : ZMod p) else 0) * Polynomial.X ^ (i : ℕ)

theorem coeff_boolVecToPoly (p n : ℕ) (x : Fin n → Bool) (k : ℕ) :
    (boolVecToPoly p n x).coeff k =
      if hk : k < n then (if x ⟨k, hk⟩ then (1 : ZMod p) else 0) else 0 := by
  unfold boolVecToPoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < n
  · rw [dif_pos hk, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hne
      have hval : k ≠ (i : ℕ) := fun h => hne (Fin.ext h.symm)
      simp [hval]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · rw [dif_neg hk]
    apply Finset.sum_eq_zero
    intro i _
    have hval : k ≠ (i : ℕ) := fun h => hk (h ▸ i.isLt)
    simp [hval]

theorem boolVecToPoly_ne_of_ne {p n : ℕ} [Fact p.Prime] {x y : Fin n → Bool} (hne : x ≠ y) :
    boolVecToPoly p n x ≠ boolVecToPoly p n y := by
  intro heq
  rcases Function.ne_iff.mp hne with ⟨i, hi⟩
  have hc := congrArg (fun P : Polynomial (ZMod p) => P.coeff (i : ℕ)) heq
  rw [coeff_boolVecToPoly, coeff_boolVecToPoly, dif_pos i.isLt, dif_pos i.isLt] at hc
  cases hx : x i <;> cases hy : y i
  · exact hi (hx.trans hy.symm)
  · simp [hx, hy] at hc
  · simp [hx, hy] at hc
  · exact hi (hx.trans hy.symm)

theorem natDegree_boolVecToPoly_le (p n : ℕ) (x : Fin n → Bool) :
    (boolVecToPoly p n x).natDegree ≤ n - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_boolVecToPoly]
  have hnot : ¬ k < n := by omega
  rw [dif_neg hnot]

theorem natDegree_boolVecToPoly_sub_le (p n : ℕ) (x y : Fin n → Bool) :
    (boolVecToPoly p n x - boolVecToPoly p n y).natDegree ≤ n - 1 :=
  (Polynomial.natDegree_sub_le _ _).trans
    (max_le (natDegree_boolVecToPoly_le p n x) (natDegree_boolVecToPoly_le p n y))

/-- Collision-count bound for polynomial fingerprinting over `ZMod p`: distinct `n`-bit strings
agree on at most `n - 1` evaluation points `r : ZMod p`. -/
theorem eqPolyHash_collision_card_le {p n : ℕ} [Fact p.Prime]
    {x y : Fin n → Bool} (hne : x ≠ y) :
    (Finset.univ.filter fun r : ZMod p =>
      (boolVecToPoly p n x).eval r = (boolVecToPoly p n y).eval r).card ≤ n - 1 := by
  let Q : Polynomial (ZMod p) := boolVecToPoly p n x - boolVecToPoly p n y
  have hQne : Q ≠ 0 := sub_ne_zero.mpr (boolVecToPoly_ne_of_ne hne)
  have hsub :
      (Finset.univ.filter fun r : ZMod p =>
        (boolVecToPoly p n x).eval r = (boolVecToPoly p n y).eval r) ⊆ Q.roots.toFinset := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot.def]
    simp [Q, Polynomial.eval_sub, hr]
  calc
    (Finset.univ.filter fun r : ZMod p =>
        (boolVecToPoly p n x).eval r = (boolVecToPoly p n y).eval r).card
        ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Q.roots.card := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ n - 1 := natDegree_boolVecToPoly_sub_le p n x y

/-- Exact collision probability bound for polynomial fingerprinting over `ZMod p`. -/
theorem eqPolyHash_error {p n : ℕ} [Fact p.Prime] {x y : Fin n → Bool} (hne : x ≠ y) :
    ((Finset.univ.filter fun r : ZMod p =>
      (boolVecToPoly p n x).eval r = (boolVecToPoly p n y).eval r).card : ℚ) / (p : ℚ) ≤
    ((n - 1 : ℕ) : ℚ) / (p : ℚ) := by
  have hp : (0 : ℚ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (eqPolyHash_collision_card_le hne)) hp.le

theorem eqPolyHash_error_lt_one_third {p n : ℕ} [Fact p.Prime] (hp : 3 * n < p)
    {x y : Fin n → Bool} (hne : x ≠ y) :
    ((Finset.univ.filter fun r : ZMod p =>
      (boolVecToPoly p n x).eval r = (boolVecToPoly p n y).eval r).card : ℚ) / (p : ℚ) <
    1 / 3 := by
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  calc
    ((Finset.univ.filter fun r : ZMod p =>
        (boolVecToPoly p n x).eval r = (boolVecToPoly p n y).eval r).card : ℚ) / (p : ℚ)
        ≤ ((n - 1 : ℕ) : ℚ) / (p : ℚ) := eqPolyHash_error hne
    _ < 1 / 3 := by
        rw [div_lt_div_iff₀ hp_pos (by norm_num : (0 : ℚ) < 3)]
        have hnat : (n - 1) * 3 < 1 * p := by omega
        exact_mod_cast hnat

/-- Private-coin polynomial fingerprinting protocol for `EQ_n` modulo a prime `p`:
Alice draws private `r : ZMod p`, encodes `(r.val, P_x(r).val)` into `2 * Nat.clog 2 p` bits,
sends them to Bob, and Bob outputs `P_x(r) = P_y(r)` (1 verdict bit, total depth
`2 * Nat.clog 2 p + 1`). -/
noncomputable def eqPrivPolyProtocolWithPrime (n p : ℕ) [Fact p.Prime] :
    PrivRandProtocol (ZMod p) Unit (Fin n → Bool) (Fin n → Bool) Bool where
  comm :=
    let b := Nat.clog 2 p
    ((CommProtocol.aliceSendPrefix (2 * b)
      fun (w : Fin (2 * b) → Bool) (yu : (Fin n → Bool) × Unit) =>
        let r : ZMod p := (bitsToNat (fstBits b w) : ZMod p)
        let v : ℕ := bitsToNat (sndBits b w)
        decide (v = ((boolVecToPoly p n yu.1).eval r).val)).mapAlice
      (fun xr : (Fin n → Bool) × ZMod p =>
        pairBits b (natToBits b xr.2.val)
          (natToBits b ((boolVecToPoly p n xr.1).eval xr.2).val)))

theorem eqPrivPolyProtocolWithPrime_depth (n p : ℕ) [Fact p.Prime] :
    (eqPrivPolyProtocolWithPrime n p).depth = 2 * Nat.clog 2 p + 1 := by
  unfold PrivRandProtocol.depth eqPrivPolyProtocolWithPrime
  rw [CommProtocol.depth_mapAlice, CommProtocol.aliceSendPrefix_depth]

theorem eqPrivPolyProtocolWithPrime_eval (n p : ℕ) [Fact p.Prime]
    (x y : Fin n → Bool) (r : ZMod p) :
    (eqPrivPolyProtocolWithPrime n p).comm.eval (x, r) (y, ()) =
      decide ((boolVecToPoly p n x).eval r = (boolVecToPoly p n y).eval r) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  unfold eqPrivPolyProtocolWithPrime
  dsimp only
  rw [CommProtocol.eval_mapAlice, CommProtocol.aliceSendPrefix_computes]
  rw [fstBits_pairBits, sndBits_pairBits]
  have hrlt : r.val < 2 ^ Nat.clog 2 p :=
    lt_of_lt_of_le r.val_lt (Nat.le_pow_clog (by decide) p)
  have hvlt : ((boolVecToPoly p n x).eval r).val < 2 ^ Nat.clog 2 p :=
    lt_of_lt_of_le (ZMod.val_lt _) (Nat.le_pow_clog (by decide) p)
  rw [bitsToNat_natToBits hrlt, bitsToNat_natToBits hvlt, ZMod.natCast_zmod_val]
  congr 1
  exact propext ⟨fun h => ZMod.val_injective p h, fun h => congrArg ZMod.val h⟩

theorem eqPrivPolyProtocolWithPrime_errProb_eq (n p : ℕ) [Fact p.Prime] (x : Fin n → Bool) :
    (eqPrivPolyProtocolWithPrime n p).errProb (eqFunc n) x x = 0 := by
  unfold PrivRandProtocol.errProb PubRandProtocol.errProb PubRandProtocol.errCount
  have hempty :
      (Finset.univ.filter fun ru : ZMod p × Unit =>
        ((eqPrivPolyProtocolWithPrime n p).toPubRand.proto ru).eval x x ≠ eqFunc n x x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro ⟨r, ⟨⟩⟩ _
    simp [PrivRandProtocol.toPubRand_eval, eqPrivPolyProtocolWithPrime_eval, eqFunc]
  simp [hempty]

theorem eqPrivPolyProtocolWithPrime_errProb_ne {n p : ℕ} [Fact p.Prime]
    {x y : Fin n → Bool} (hne : x ≠ y) :
    (eqPrivPolyProtocolWithPrime n p).errProb (eqFunc n) x y ≤ ((n - 1 : ℕ) : ℚ) / (p : ℚ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  unfold PrivRandProtocol.errProb PubRandProtocol.errProb PubRandProtocol.errCount
  have hcard_filt :
      (Finset.univ.filter fun ru : ZMod p × Unit =>
        ((eqPrivPolyProtocolWithPrime n p).toPubRand.proto ru).eval x y ≠ eqFunc n x y).card =
      (Finset.univ.filter fun r : ZMod p =>
        (boolVecToPoly p n x).eval r = (boolVecToPoly p n y).eval r).card := by
    refine Finset.card_bij (fun ru _ => ru.1) ?_ ?_ ?_
    · rintro ⟨r, ⟨⟩⟩ hru
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, PrivRandProtocol.toPubRand_eval,
        eqPrivPolyProtocolWithPrime_eval, eqFunc, hne, decide_false, ne_eq,
        decide_eq_false_iff_not, not_not] at hru ⊢
      exact hru
    · intro r₁ _ r₂ _ h
      exact Prod.ext h (Subsingleton.elim _ _)
    · intro r hr
      refine ⟨(r, ()), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, PrivRandProtocol.toPubRand_eval,
        eqPrivPolyProtocolWithPrime_eval, eqFunc, hne, decide_false, ne_eq,
        decide_eq_false_iff_not, not_not] at hr ⊢
      exact hr
  rw [hcard_filt]
  have hcard_dom : Fintype.card (ZMod p × Unit) = p := by simp [ZMod.card]
  rw [hcard_dom]
  exact eqPolyHash_error hne

theorem eqPrivPolyProtocolWithPrime_computesWithErr {n p : ℕ} [Fact p.Prime] (hp : 3 * n < p) :
    (eqPrivPolyProtocolWithPrime n p).ComputesWithErr (eqFunc n) (1 / 3) := by
  intro x y
  change (eqPrivPolyProtocolWithPrime n p).errProb (eqFunc n) x y ≤ 1 / 3
  by_cases h : x = y
  · subst h
    rw [eqPrivPolyProtocolWithPrime_errProb_eq]
    norm_num
  · have hle := eqPrivPolyProtocolWithPrime_errProb_ne (p := p) h
    have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hlt : ((n - 1 : ℕ) : ℚ) / (p : ℚ) < 1 / 3 := by
      rw [div_lt_div_iff₀ hp_pos (by norm_num : (0 : ℚ) < 3)]
      have hnat : (n - 1) * 3 < 1 * p := by omega
      exact_mod_cast hnat
    exact hle.trans hlt.le

/-- Prime selected via Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) in
`(3 * n, 6 * n]` for any `n ≥ 1`. -/
noncomputable def eqPrivPolyPrime (n : ℕ) (hn : 1 ≤ n) : ℕ :=
  Classical.choose (Nat.exists_prime_lt_and_le_two_mul (3 * n) (by omega))

theorem eqPrivPolyPrime_spec (n : ℕ) (hn : 1 ≤ n) :
    (eqPrivPolyPrime n hn).Prime ∧ 3 * n < eqPrivPolyPrime n hn ∧
      eqPrivPolyPrime n hn ≤ 6 * n := by
  unfold eqPrivPolyPrime
  have h := Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul (3 * n) (by omega))
  exact ⟨h.1, h.2.1, by omega⟩

instance eqPrivPolyPrime_fact (n : ℕ) (hn : 1 ≤ n) : Fact (eqPrivPolyPrime n hn).Prime :=
  ⟨(eqPrivPolyPrime_spec n hn).1⟩

/-- Private-coin $O(\log n)$ polynomial fingerprinting protocol for `EQ_n` (`n ≥ 1`) using
Bertrand's postulate to select a prime `3 * n < p ≤ 6 * n`. -/
noncomputable def eqPrivPolyProtocol (n : ℕ) (hn : 1 ≤ n) :
    PrivRandProtocol (ZMod (eqPrivPolyPrime n hn)) Unit (Fin n → Bool) (Fin n → Bool) Bool :=
  eqPrivPolyProtocolWithPrime n (eqPrivPolyPrime n hn)

/-- Private-coin $O(\log n)$ polynomial fingerprinting theorem for `EQ_n`: for every `n ≥ 1`,
`eqPrivPolyProtocol n hn` achieves depth `≤ 2 * Nat.clog 2 (6 * n) + 1` and worst-case error
`≤ 1 / 3` (with exact error `0` on `x = y` and `< 1 / 3` on `x ≠ y` via
`eqPrivPolyProtocolWithPrime_errProb_eq` and `eqPolyHash_error_lt_one_third`). -/
theorem eqPrivPolyProtocol_spec (n : ℕ) (hn : 1 ≤ n) :
    (eqPrivPolyProtocol n hn).depth ≤ 2 * Nat.clog 2 (6 * n) + 1 ∧
    (eqPrivPolyProtocol n hn).ComputesWithErr (eqFunc n) (1 / 3) := by
  have hspec := eqPrivPolyPrime_spec n hn
  refine ⟨?_, eqPrivPolyProtocolWithPrime_computesWithErr hspec.2.1⟩
  unfold eqPrivPolyProtocol
  rw [eqPrivPolyProtocolWithPrime_depth]
  have hclog : Nat.clog 2 (eqPrivPolyPrime n hn) ≤ Nat.clog 2 (6 * n) :=
    Nat.clog_mono_right 2 hspec.2.2
  omega

/-! ## Section 3: Newman's Theorem (1991) -/

/-- Restrict a public-coin protocol `P` to a finite sample `S : Fin t → Ω` of `t ≥ 1` coins. -/
def PubRandProtocol.restrict {Ω α β γ : Type*} [Fintype Ω] [Nonempty Ω]
    (P : PubRandProtocol Ω α β γ) {t : ℕ} [NeZero t] (S : Fin t → Ω) :
    PubRandProtocol (Fin t) α β γ where
  proto i := P.proto (S i)

theorem PubRandProtocol.restrict_depth_le {Ω α β γ : Type*} [Fintype Ω] [Nonempty Ω]
    (P : PubRandProtocol Ω α β γ) {t : ℕ} [NeZero t] (S : Fin t → Ω) :
    (P.restrict S).depth ≤ P.depth :=
  PubRandProtocol.depth_le_of_forall _ fun i => P.proto_depth_le (S i)

/-- Elementary quadratic exponential upper bound on `[0, 1]`: `exp(x) ≤ 1 + x + x ^ 2`. -/
theorem exp_le_one_add_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hb := Real.exp_bound' hx0 hx1 (n := 2) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
    Nat.factorial_two, pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat, div_one, zero_add] at hb
  nlinarith [sq_nonneg x]

/-- Elementary MGF bound for a `Bernoulli(p)` random variable:
`(1 - p) + p * exp(s) ≤ exp(p * s + s ^ 2)` for `p ∈ [0, 1]` and `s ∈ [0, 1]`. -/
theorem bernoulli_mgf_le {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - p) + p * Real.exp s ≤ Real.exp (p * s + s ^ 2) := by
  have hexp : Real.exp s ≤ 1 + s + s ^ 2 := exp_le_one_add_add_sq hs0 hs1
  have h1 : (1 - p) + p * Real.exp s ≤ (1 - p) + p * (1 + s + s ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left hexp hp0]
  have h2 : (1 - p) + p * (1 + s + s ^ 2) ≤ (p * s + s ^ 2) + 1 := by
    nlinarith [sq_nonneg s]
  exact (h1.trans h2).trans (Real.add_one_le_exp (p * s + s ^ 2))

/-- Exponential-moment (Chernoff–Hoeffding) tail bound on `t` i.i.d. coin samples `S : Fin t → Ω`:
for a fixed input pair `(x, y)` with `P.errProb f x y ≤ ε` and `0 < δ ≤ 1`, the number of samples
`S` whose empirical error exceeds `ε + δ` is at most `|Ω| ^ t * exp(-t * δ ^ 2 / 4)`. -/
theorem newman_chernoff_bound {Ω α β γ : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq γ]
    (P : PubRandProtocol Ω α β γ) (f : α → β → γ) {ε δ : ℚ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (t : ℕ) [NeZero t] (x : α) (y : β) (hxy : P.errProb f x y ≤ ε) :
    ((Finset.univ.filter fun S : Fin t → Ω => ε + δ < (P.restrict S).errProb f x y).card : ℝ) ≤
      (Fintype.card Ω : ℝ) ^ t * Real.exp (-((t : ℝ) * (δ : ℝ) ^ 2 / 4)) := by
  classical
  let p : ℝ := (P.errProb f x y : ℝ)
  let s : ℝ := (δ : ℝ) / 2
  have hp0 : 0 ≤ p := by dsimp only [p]; exact_mod_cast P.errProb_nonneg f x y
  have hp1 : p ≤ 1 := by dsimp only [p]; exact_mod_cast P.errProb_le_one f x y
  have hs0 : 0 ≤ s := by
    dsimp only [s]
    have : (0 : ℝ) < δ := by exact_mod_cast hδ0
    linarith
  have hs1 : s ≤ 1 := by
    dsimp only [s]
    have : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ1
    linarith
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (NeZero.pos t)
  have hΩ_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  let ind : Ω → ℝ := fun ω => if (P.proto ω).eval x y ≠ f x y then 1 else 0
  let bad : Finset (Fin t → Ω) :=
    Finset.univ.filter fun S : Fin t → Ω => ε + δ < (P.restrict S).errProb f x y
  -- Step 1: Lower bound on each bad sample via Markov's inequality on `exp(s * ∑ ind (S i))`.
  have hbad_lb : ∀ S ∈ bad,
      Real.exp (s * (t : ℝ) * (p + (δ : ℝ))) ≤ ∏ i : Fin t, Real.exp (s * ind (S i)) := by
    intro S hS
    rw [Finset.mem_filter] at hS
    have hgt_q : ε + δ < (P.restrict S).errProb f x y := hS.2
    have hgt_r : (ε : ℝ) + (δ : ℝ) < ((P.restrict S).errProb f x y : ℝ) := by
      exact_mod_cast hgt_q
    have hp_le_ε : p ≤ (ε : ℝ) := by dsimp only [p]; exact_mod_cast hxy
    have hsum_eq : (∑ i : Fin t, ind (S i)) = ((P.restrict S).errCount f x y : ℝ) := by
      unfold PubRandProtocol.errCount PubRandProtocol.restrict ind
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
    have herr_eq :
        ((P.restrict S).errProb f x y : ℝ) = ((P.restrict S).errCount f x y : ℝ) / (t : ℝ) := by
      unfold PubRandProtocol.errProb
      simp
    have hsum_gt : (t : ℝ) * (p + (δ : ℝ)) < ∑ i : Fin t, ind (S i) := by
      rw [hsum_eq]
      have h1 : p + (δ : ℝ) < ((P.restrict S).errCount f x y : ℝ) / (t : ℝ) := by
        linarith [herr_eq]
      have h2 := (lt_div_iff₀ ht_pos).mp h1
      linarith
    rw [← Real.exp_sum, ← Finset.mul_sum]
    apply Real.exp_le_exp.mpr
    have : s * ((t : ℝ) * (p + (δ : ℝ))) ≤ s * ∑ i : Fin t, ind (S i) :=
      mul_le_mul_of_nonneg_left hsum_gt.le hs0
    linarith
  -- Step 2: Sum over `bad` and extend to all `S : Fin t → Ω`.
  have hmarkov :
      (bad.card : ℝ) * Real.exp (s * (t : ℝ) * (p + (δ : ℝ))) ≤
      ∑ S : Fin t → Ω, ∏ i : Fin t, Real.exp (s * ind (S i)) := by
    calc
      (bad.card : ℝ) * Real.exp (s * (t : ℝ) * (p + (δ : ℝ)))
          = ∑ _S ∈ bad, Real.exp (s * (t : ℝ) * (p + (δ : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ S ∈ bad, ∏ i : Fin t, Real.exp (s * ind (S i)) := Finset.sum_le_sum hbad_lb
      _ ≤ ∑ S : Fin t → Ω, ∏ i : Fin t, Real.exp (s * ind (S i)) :=
          Finset.sum_le_univ_sum_of_nonneg fun S =>
            Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
  -- Step 3: Factor the sum of products into the `t`-th power of the single-coin MGF.
  have hfactor :
      (∑ S : Fin t → Ω, ∏ i : Fin t, Real.exp (s * ind (S i))) =
      (∑ ω : Ω, Real.exp (s * ind ω)) ^ t := by
    rw [← Fintype.prod_sum (f := fun (_ : Fin t) (ω : Ω) => Real.exp (s * ind ω))]
    simp
  have hsingle :
      (∑ ω : Ω, Real.exp (s * ind ω)) =
      (Fintype.card Ω : ℝ) * ((1 - p) + p * Real.exp s) := by
    have hsplit :
        (∑ ω : Ω, Real.exp (s * ind ω)) =
        (P.errCount f x y : ℝ) * Real.exp s +
          ((Fintype.card Ω - P.errCount f x y : ℕ) : ℝ) * 1 := by
      have hite : ∀ ω : Ω,
          Real.exp (s * ind ω) =
          if (P.proto ω).eval x y ≠ f x y then Real.exp s else 1 := by
        intro ω
        dsimp only [ind]
        split_ifs <;> simp
      simp_rw [hite]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hcompl :
          (Finset.univ.filter fun ω : Ω => ¬ (P.proto ω).eval x y ≠ f x y).card =
          Fintype.card Ω - P.errCount f x y := by
        let E1 := Finset.univ.filter fun ω : Ω => (P.proto ω).eval x y ≠ f x y
        let E2 := Finset.univ.filter fun ω : Ω => ¬ (P.proto ω).eval x y ≠ f x y
        have hdisj : Disjoint E1 E2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hunion : E1 ∪ E2 = Finset.univ := by
          ext ω
          by_cases h : (P.proto ω).eval x y = f x y <;> simp [E1, E2, h]
        have hsum : E1.card + E2.card = Fintype.card Ω := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
        unfold PubRandProtocol.errCount
        change E2.card = Fintype.card Ω - E1.card
        omega
      rw [hcompl]
      rfl
    rw [hsplit, mul_one, Nat.cast_sub (P.errCount_le_card f x y)]
    have hp_def : p = (P.errCount f x y : ℝ) / (Fintype.card Ω : ℝ) := by
      dsimp only [p]
      unfold PubRandProtocol.errProb
      simp
    rw [hp_def]
    field_simp [hΩ_pos.ne']
    ring
  -- Step 4: Apply `bernoulli_mgf_le` and divide by `exp(s * t * (p + δ))`.
  have hmgf :
      (∑ ω : Ω, Real.exp (s * ind ω)) ^ t ≤
      (Fintype.card Ω : ℝ) ^ t * Real.exp ((t : ℝ) * (p * s + s ^ 2)) := by
    rw [hsingle, mul_pow]
    gcongr
    calc
      ((1 - p) + p * Real.exp s) ^ t
          ≤ (Real.exp (p * s + s ^ 2)) ^ t :=
            pow_le_pow_left₀ (by linarith [Real.exp_pos s, mul_nonneg hp0 (Real.exp_pos s).le])
              (bernoulli_mgf_le hp0 hp1 hs0 hs1) t
      _ = Real.exp ((t : ℝ) * (p * s + s ^ 2)) := by
            rw [← Real.exp_nat_mul]
  have hcomb :
      (bad.card : ℝ) * Real.exp (s * (t : ℝ) * (p + (δ : ℝ))) ≤
      (Fintype.card Ω : ℝ) ^ t * Real.exp ((t : ℝ) * (p * s + s ^ 2)) :=
    hmarkov.trans (hfactor ▸ hmgf)
  have hpos_exp : 0 < Real.exp (s * (t : ℝ) * (p + (δ : ℝ))) := Real.exp_pos _
  rw [← le_div_iff₀ hpos_exp] at hcomb
  calc
    (bad.card : ℝ)
        ≤ (Fintype.card Ω : ℝ) ^ t * Real.exp ((t : ℝ) * (p * s + s ^ 2)) /
            Real.exp (s * (t : ℝ) * (p + (δ : ℝ))) := hcomb
    _ = (Fintype.card Ω : ℝ) ^ t *
          Real.exp ((t : ℝ) * (p * s + s ^ 2) - s * (t : ℝ) * (p + (δ : ℝ))) := by
          rw [mul_div_assoc, Real.exp_sub]
    _ = (Fintype.card Ω : ℝ) ^ t * Real.exp (-((t : ℝ) * (δ : ℝ) ^ 2 / 4)) := by
          congr 2
          dsimp only [s]
          ring

/-- Probabilistic-method core of Newman's Theorem: whenever `t ≥ 1` satisfies
`|α| * |β| < exp(t * δ ^ 2 / 4)`, there exists a sample `S : Fin t → Ω` such that `P.restrict S`
computes `f` with error `≤ ε + δ` on every input pair `(x, y)`. -/
theorem newman_exists_good_sample {Ω α β γ : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype α] [Fintype β] [DecidableEq γ]
    {P : PubRandProtocol Ω α β γ} {f : α → β → γ} {ε δ : ℚ}
    (hP : P.ComputesWithErr f ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {t : ℕ} [NeZero t]
    (ht : (Fintype.card α * Fintype.card β : ℝ) < Real.exp ((t : ℝ) * (δ : ℝ) ^ 2 / 4)) :
    ∃ S : Fin t → Ω,
      (P.restrict S).depth ≤ P.depth ∧ (P.restrict S).ComputesWithErr f (ε + δ) := by
  classical
  let badAt : α × β → Finset (Fin t → Ω) := fun p =>
    Finset.univ.filter fun S : Fin t → Ω => ε + δ < (P.restrict S).errProb f p.1 p.2
  let badAll : Finset (Fin t → Ω) := Finset.univ.biUnion badAt
  have hcard_le : (badAll.card : ℝ) ≤
      ∑ p : α × β, ((badAt p).card : ℝ) := by
    have hnat : badAll.card ≤ ∑ p : α × β, (badAt p).card := Finset.card_biUnion_le
    exact_mod_cast hnat
  have hterm_le : ∀ p : α × β,
      ((badAt p).card : ℝ) ≤
      (Fintype.card Ω : ℝ) ^ t * Real.exp (-((t : ℝ) * (δ : ℝ) ^ 2 / 4)) := fun p =>
    newman_chernoff_bound P f hδ0 hδ1 t p.1 p.2 (hP p.1 p.2)
  have hsum_le :
      (badAll.card : ℝ) ≤
      (Fintype.card α * Fintype.card β : ℝ) *
        ((Fintype.card Ω : ℝ) ^ t * Real.exp (-((t : ℝ) * (δ : ℝ) ^ 2 / 4))) := by
    calc
      (badAll.card : ℝ) ≤ ∑ p : α × β, ((badAt p).card : ℝ) := hcard_le
      _ ≤ ∑ _p : α × β,
            ((Fintype.card Ω : ℝ) ^ t * Real.exp (-((t : ℝ) * (δ : ℝ) ^ 2 / 4))) :=
          Finset.sum_le_sum fun p _ => hterm_le p
      _ = (Fintype.card (α × β) : ℝ) *
            ((Fintype.card Ω : ℝ) ^ t * Real.exp (-((t : ℝ) * (δ : ℝ) ^ 2 / 4))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Fintype.card α * Fintype.card β : ℝ) *
            ((Fintype.card Ω : ℝ) ^ t * Real.exp (-((t : ℝ) * (δ : ℝ) ^ 2 / 4))) := by
          rw [Fintype.card_prod, Nat.cast_mul]
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) ^ t :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) t
  have hlt_univ : (badAll.card : ℝ) < (Fintype.card (Fin t → Ω) : ℝ) := by
    have hcard_fun : (Fintype.card (Fin t → Ω) : ℝ) = (Fintype.card Ω : ℝ) ^ t := by
      simp
    rw [hcard_fun]
    have hprod_lt :
        (Fintype.card α * Fintype.card β : ℝ) * Real.exp (-((t : ℝ) * (δ : ℝ) ^ 2 / 4)) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      exact ht
    calc
      (badAll.card : ℝ)
          ≤ (Fintype.card Ω : ℝ) ^ t *
              ((Fintype.card α * Fintype.card β : ℝ) *
                Real.exp (-((t : ℝ) * (δ : ℝ) ^ 2 / 4))) := by linarith
      _ < (Fintype.card Ω : ℝ) ^ t * 1 := by gcongr
      _ = (Fintype.card Ω : ℝ) ^ t := mul_one _
  have hlt_nat : badAll.card < (Finset.univ : Finset (Fin t → Ω)).card := by
    rw [Finset.card_univ]
    exact_mod_cast hlt_univ
  have hne : (Finset.univ \ badAll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin t → Ω)) ⊆ badAll := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hlt_nat)
  obtain ⟨S, hS⟩ := hne
  rw [Finset.mem_sdiff] at hS
  refine ⟨S, P.restrict_depth_le S, ?_⟩
  intro x y
  by_contra hgt
  push Not at hgt
  apply hS.2
  rw [Finset.mem_biUnion]
  exact ⟨(x, y), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩

/-- Explicit coin-sample size for Newman's Theorem:
`t = ⌈4 * ⌈log₂(N + 1)⌉ / δ²⌉ + 1` where `N = |α| * |β|`. -/
def newmanSampleSize (N : ℕ) (δ : ℚ) : ℕ :=
  Nat.ceil ((4 * (Nat.clog 2 (N + 1) : ℚ)) / δ ^ 2) + 1

instance newmanSampleSize_neZero (N : ℕ) (δ : ℚ) : NeZero (newmanSampleSize N δ) :=
  ⟨Nat.succ_ne_zero _⟩

/-- Newman's Theorem (1991): any public-coin protocol `P` computing `f : α → β → γ` with error `≤ ε`
can be restricted to `t = newmanSampleSize (|α| * |β|) δ` coins with depth `≤ P.depth` and error
`≤ ε + δ` on every input pair. -/
theorem newman_theorem {Ω α β γ : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype α] [Fintype β] [DecidableEq γ]
    {P : PubRandProtocol Ω α β γ} {f : α → β → γ} {ε δ : ℚ}
    (hP : P.ComputesWithErr f ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ S : Fin (newmanSampleSize (Fintype.card α * Fintype.card β) δ) → Ω,
      (P.restrict S).depth ≤ P.depth ∧ (P.restrict S).ComputesWithErr f (ε + δ) := by
  let N := Fintype.card α * Fintype.card β
  let m := Nat.clog 2 (N + 1)
  let t := newmanSampleSize N δ
  apply newman_exists_good_sample hP hδ0 hδ1
  have hN_lt : (N : ℝ) < (2 : ℝ) ^ m := by
    have hnat : N < 2 ^ m :=
      lt_of_lt_of_le (Nat.lt_succ_self N) (Nat.le_pow_clog (by decide) (N + 1))
    exact_mod_cast hnat
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hpow_le : (2 : ℝ) ^ m ≤ Real.exp (m : ℝ) := by
    calc
      (2 : ℝ) ^ m ≤ (Real.exp 1) ^ m := by gcongr
      _ = Real.exp ((m : ℝ) * 1) := (Real.exp_nat_mul 1 m).symm
      _ = Real.exp (m : ℝ) := by rw [mul_one]
  have hm_lt : (m : ℝ) < (t : ℝ) * (δ : ℝ) ^ 2 / 4 := by
    have hδr : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ0
    have hceil_q : (4 * (m : ℚ)) / δ ^ 2 ≤ (Nat.ceil ((4 * (m : ℚ)) / δ ^ 2) : ℚ) :=
      Nat.le_ceil _
    have hceil_r : (4 * (m : ℝ)) / (δ : ℝ) ^ 2 ≤ (Nat.ceil ((4 * (m : ℚ)) / δ ^ 2) : ℝ) := by
      exact_mod_cast hceil_q
    have ht_eq : (t : ℝ) = (Nat.ceil ((4 * (m : ℚ)) / δ ^ 2) : ℝ) + 1 := by
      simp [t, newmanSampleSize, m]
    have ht_gt : (4 * (m : ℝ)) / (δ : ℝ) ^ 2 < (t : ℝ) := by linarith
    have hmul : 4 * (m : ℝ) < (t : ℝ) * (δ : ℝ) ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hδr)).mp ht_gt
    linarith
  have hN_cast : (Fintype.card α * Fintype.card β : ℝ) = (N : ℝ) := by
    simp [N]
  rw [hN_cast]
  exact hN_lt.trans_le (hpow_le.trans (Real.exp_lt_exp.mpr hm_lt).le)

/-- Private-coin simulation corollary of Newman's Theorem on `{0, 1}^n × {0, 1}^n`:
every public-coin protocol `P` of cost `P.depth` with error `≤ ε` converts to a private-coin
protocol with error `≤ ε + δ` using `t ≤ ⌈4 * (2 * n + 1) / δ²⌉ + 1` private coin states and
total communication depth `≤ Nat.clog 2 t + P.depth` (`O(log n + log(1/δ))` extra bits). -/
theorem newman_private_coin_simulation {Ω γ : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq γ]
    (n : ℕ) {P : PubRandProtocol Ω (Fin n → Bool) (Fin n → Bool) γ}
    {f : (Fin n → Bool) → (Fin n → Bool) → γ} {ε δ : ℚ}
    (hP : P.ComputesWithErr f ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (t : ℕ) (_ : NeZero t) (Q : PrivRandProtocol (Fin t) Unit (Fin n → Bool) (Fin n → Bool) γ),
      t ≤ Nat.ceil ((4 * (2 * n + 1 : ℚ)) / δ ^ 2) + 1 ∧
      Q.depth ≤ Nat.clog 2 t + P.depth ∧
      Q.ComputesWithErr f (ε + δ) := by
  obtain ⟨S, hdepth, herr⟩ := newman_theorem hP hδ0 hδ1
  let t := newmanSampleSize (Fintype.card (Fin n → Bool) * Fintype.card (Fin n → Bool)) δ
  let Q := (P.restrict S).toPrivRand
  refine ⟨t, inferInstance, Q, ?_, ?_, ?_⟩
  · unfold t newmanSampleSize
    have hcard : Fintype.card (Fin n → Bool) * Fintype.card (Fin n → Bool) = 2 ^ (2 * n) := by
      simp [two_mul, pow_add]
    rw [hcard]
    have hclog : Nat.clog 2 (2 ^ (2 * n) + 1) ≤ 2 * n + 1 := by
      rw [Nat.clog_le_iff_le_pow (by decide)]
      have hpos : 1 ≤ 2 ^ (2 * n) := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    have hmono :
        (4 * (Nat.clog 2 (2 ^ (2 * n) + 1) : ℚ)) / δ ^ 2 ≤
        (4 * (2 * n + 1 : ℚ)) / δ ^ 2 := by
      have hsq : (0 : ℚ) < δ ^ 2 := sq_pos_of_pos hδ0
      gcongr
      exact_mod_cast hclog
    exact Nat.add_le_add_right (Nat.ceil_mono hmono) 1
  · exact (P.restrict S).toPrivRand_depth_le.trans (Nat.add_le_add_left hdepth _)
  · exact (P.restrict S).toPrivRand_computesWithErr herr

/-! ## Section 4: Yao's Minimax Principle & Discrepancy Method -/

/-- A finite rational probability distribution on input pairs `α × β`. -/
structure InputDist (α β : Type*) [Fintype α] [Fintype β] where
  /-- Probability weight assigned to each input pair `(x, y)`. -/
  weight : α × β → ℚ
  /-- All probability weights are nonnegative. -/
  nonneg : ∀ p, 0 ≤ weight p
  /-- Total probability mass equals `1`. -/
  sum_eq_one : ∑ p : α × β, weight p = 1

/-- The uniform probability distribution on `α × β`. -/
def uniformDist (α β : Type*) [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    InputDist α β where
  weight := fun _ => 1 / ((Fintype.card α : ℚ) * (Fintype.card β : ℚ))
  nonneg := fun _ => by positivity
  sum_eq_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
    have ha : (Fintype.card α : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hb : (Fintype.card β : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [ha, hb]

/-- Distributional error of a deterministic protocol `D` for `f` under input distribution `μ`. -/
def distErr {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (D : CommProtocol α β γ) (μ : InputDist α β) (f : α → β → γ) : ℚ :=
  ∑ p : α × β, if D.eval p.1 p.2 ≠ f p.1 p.2 then μ.weight p else 0

theorem distErr_nonneg {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (D : CommProtocol α β γ) (μ : InputDist α β) (f : α → β → γ) :
    0 ≤ distErr D μ f := by
  unfold distErr
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · exact μ.nonneg p
  · exact le_refl 0

/-- Yao's Minimax Principle (easy / averaging direction): if a public-coin protocol `P` computes `f`
with worst-case error `≤ ε`, then for EVERY distribution `μ`, there exists a coin outcome `ω : Ω`
whose deterministic protocol `P.proto ω` has depth `≤ P.depth` and distributional error `≤ ε`. -/
theorem yao_minimax_easy {Ω α β γ : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype α] [Fintype β] [DecidableEq γ]
    {P : PubRandProtocol Ω α β γ} {f : α → β → γ} {ε : ℚ}
    (hP : P.ComputesWithErr f ε) (μ : InputDist α β) :
    ∃ ω : Ω, (P.proto ω).depth ≤ P.depth ∧ distErr (P.proto ω) μ f ≤ ε := by
  have hΩ_pos : (0 : ℚ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hsum :
      (∑ ω : Ω, distErr (P.proto ω) μ f) ≤ (Fintype.card Ω : ℚ) * ε := by
    unfold distErr
    rw [Finset.sum_comm]
    have hinner : ∀ p : α × β,
        (∑ ω : Ω, if (P.proto ω).eval p.1 p.2 ≠ f p.1 p.2 then μ.weight p else 0) =
        (Fintype.card Ω : ℚ) * (μ.weight p * P.errProb f p.1 p.2) := by
      intro p
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      unfold PubRandProtocol.errProb PubRandProtocol.errCount
      field_simp [hΩ_pos.ne']
    simp_rw [hinner, ← Finset.mul_sum]
    gcongr
    calc
      (∑ p : α × β, μ.weight p * P.errProb f p.1 p.2)
          ≤ ∑ p : α × β, μ.weight p * ε :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hP p.1 p.2) (μ.nonneg p)
      _ = (∑ p : α × β, μ.weight p) * ε := (Finset.sum_mul _ _ _).symm
      _ = ε := by rw [μ.sum_eq_one, one_mul]
  by_contra hno
  push Not at hno
  have hgt : ∀ ω : Ω, ε < distErr (P.proto ω) μ f := fun ω => hno ω (P.proto_depth_le ω)
  have hsum_gt : (Fintype.card Ω : ℚ) * ε < ∑ ω : Ω, distErr (P.proto ω) μ f := by
    calc
      (Fintype.card Ω : ℚ) * ε = ∑ _ω : Ω, ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ < ∑ ω : Ω, distErr (P.proto ω) μ f :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ => hgt ω
  linarith

/-- Discrepancy of a Boolean function `f` on combinatorial rectangle `A × B` under distribution `μ`. -/
def rectDisc {α β : Type*} [Fintype α] [Fintype β]
    (μ : InputDist α β) (f : α → β → Bool) (A : Finset α) (B : Finset β) : ℚ :=
  |∑ x ∈ A, ∑ y ∈ B, μ.weight (x, y) * boolSign (f x y)|

theorem rectDisc_nonneg {α β : Type*} [Fintype α] [Fintype β]
    (μ : InputDist α β) (f : α → β → Bool) (A : Finset α) (B : Finset β) :
    0 ≤ rectDisc μ f A B :=
  abs_nonneg _

/-- Maximum discrepancy of `f` under distribution `μ` over all combinatorial rectangles `A × B`. -/
def funcDisc {α β : Type*} [Fintype α] [Fintype β]
    (μ : InputDist α β) (f : α → β → Bool) : ℚ :=
  (Finset.univ : Finset (Finset α × Finset β)).sup' Finset.univ_nonempty
    fun R => rectDisc μ f R.1 R.2

theorem rectDisc_le_funcDisc {α β : Type*} [Fintype α] [Fintype β]
    (μ : InputDist α β) (f : α → β → Bool) (A : Finset α) (B : Finset β) :
    rectDisc μ f A B ≤ funcDisc μ f :=
  Finset.le_sup' (f := fun R : Finset α × Finset β => rectDisc μ f R.1 R.2)
    (Finset.mem_univ (A, B))

theorem funcDisc_nonneg {α β : Type*} [Fintype α] [Fintype β]
    (μ : InputDist α β) (f : α → β → Bool) :
    0 ≤ funcDisc μ f :=
  (rectDisc_nonneg μ f ∅ ∅).trans (rectDisc_le_funcDisc μ f ∅ ∅)

theorem exists_rectDisc_eq_funcDisc {α β : Type*} [Fintype α] [Fintype β]
    (μ : InputDist α β) (f : α → β → Bool) :
    ∃ (A : Finset α) (B : Finset β), rectDisc μ f A B = funcDisc μ f := by
  obtain ⟨R, _, hR⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun R : Finset α × Finset β => rectDisc μ f R.1 R.2)
  exact ⟨R.1, R.2, hR.symm⟩

/-- Correlation identity: `∑ μ(p) * (-1)^{D(p)} * (-1)^{f(p)} = 1 - 2 * distErr D μ f`. -/
theorem sum_boolSign_eq_one_sub_two_distErr {α β : Type*} [Fintype α] [Fintype β]
    (D : CommProtocol α β Bool) (μ : InputDist α β) (f : α → β → Bool) :
    (∑ p : α × β, μ.weight p * boolSign (D.eval p.1 p.2) * boolSign (f p.1 p.2)) =
    1 - 2 * distErr D μ f := by
  have hpoint : ∀ p : α × β,
      μ.weight p * boolSign (D.eval p.1 p.2) * boolSign (f p.1 p.2) =
      μ.weight p - 2 * (if D.eval p.1 p.2 ≠ f p.1 p.2 then μ.weight p else 0) := by
    intro p
    rw [mul_assoc, boolSign_mul_eq]
    by_cases h : D.eval p.1 p.2 = f p.1 p.2
    · simp [h]
    · simp [h]
      ring
  simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [μ.sum_eq_one]
  rfl

/-- Discrepancy Lower Bound for deterministic protocols: every deterministic protocol `D` computing
`f` with distributional error `distErr D μ f` satisfies
`1 - 2 * distErr D μ f ≤ D.leafCount * funcDisc μ f ≤ 2 ^ D.depth * funcDisc μ f`. -/
theorem discrepancy_lower_bound {α β : Type*} [Fintype α] [Fintype β]
    (D : CommProtocol α β Bool) (μ : InputDist α β) (f : α → β → Bool) :
    1 - 2 * distErr D μ f ≤ (D.leafCount : ℚ) * funcDisc μ f ∧
    1 - 2 * distErr D μ f ≤ (2 ^ D.depth : ℚ) * funcDisc μ f := by
  classical
  rw [← sum_boolSign_eq_one_sub_two_distErr D μ f]
  -- Partition `Finset.univ : Finset (α × β)` by leaf transcript `t ∈ D.leafTranscripts.toFinset`.
  let rowFin : Transcript → Finset α := fun t =>
    Finset.univ.filter fun x => D.leafRowMem t x = true
  let colFin : Transcript → Finset β := fun t =>
    Finset.univ.filter fun y => D.leafColMem t y = true
  have hmem_rect : ∀ (t : Transcript) (p : α × β),
      p ∈ rowFin t ×ˢ colFin t ↔ D.transcript p.1 p.2 = t := by
    intro t p
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, rowFin, colFin]
    rw [← Bool.and_eq_true, D.leafRowMem_and_leafColMem_iff]
  have hpart :
      (∑ p : α × β, μ.weight p * boolSign (D.eval p.1 p.2) * boolSign (f p.1 p.2)) =
      ∑ t ∈ D.leafTranscripts.toFinset,
        ∑ p ∈ rowFin t ×ˢ colFin t,
          μ.weight p * boolSign (D.eval p.1 p.2) * boolSign (f p.1 p.2) := by
    symm
    rw [← Finset.sum_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
      exact ⟨D.transcript p.1 p.2,
        List.mem_toFinset.mpr (D.transcript_mem_leafTranscripts p.1 p.2),
        (hmem_rect _ _).mpr rfl⟩
    · intro t₁ _ t₂ _ hne
      change Disjoint (rowFin t₁ ×ˢ colFin t₁) (rowFin t₂ ×ˢ colFin t₂)
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rw [hmem_rect] at hp₁ hp₂
      exact hne (hp₁.symm.trans hp₂)
  -- Bound each leaf rectangle's signed sum by `funcDisc μ f`.
  have hleaf_le : ∀ t ∈ D.leafTranscripts.toFinset,
      (∑ p ∈ rowFin t ×ˢ colFin t,
        μ.weight p * boolSign (D.eval p.1 p.2) * boolSign (f p.1 p.2)) ≤
      funcDisc μ f := by
    intro t ht
    obtain ⟨c, hc⟩ := D.exists_leafOutput_of_mem_leafTranscripts (List.mem_toFinset.mp ht)
    have heval : ∀ p ∈ rowFin t ×ˢ colFin t, D.eval p.1 p.2 = c := by
      intro p hp
      have htr := (hmem_rect t p).mp hp
      have h1 := D.leafOutput_transcript p.1 p.2
      rw [htr, hc] at h1
      exact Option.some.inj h1.symm
    have hconst :
        (∑ p ∈ rowFin t ×ˢ colFin t,
          μ.weight p * boolSign (D.eval p.1 p.2) * boolSign (f p.1 p.2)) =
        boolSign c *
          (∑ x ∈ rowFin t, ∑ y ∈ colFin t, μ.weight (x, y) * boolSign (f x y)) := by
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hxy : (x, y) ∈ rowFin t ×ˢ colFin t := Finset.mem_product.mpr ⟨hx, hy⟩
      rw [heval (x, y) hxy]
      ring
    rw [hconst]
    have habs :
        |boolSign c * (∑ x ∈ rowFin t, ∑ y ∈ colFin t, μ.weight (x, y) * boolSign (f x y))| =
        rectDisc μ f (rowFin t) (colFin t) := by
      rw [abs_mul]
      have hc1 : |boolSign c| = 1 := by cases c <;> simp [boolSign]
      rw [hc1, one_mul]
      rfl
    exact (le_abs_self _).trans (habs.le.trans (rectDisc_le_funcDisc μ f (rowFin t) (colFin t)))
  have h1 :
      (∑ p : α × β, μ.weight p * boolSign (D.eval p.1 p.2) * boolSign (f p.1 p.2)) ≤
      (D.leafCount : ℚ) * funcDisc μ f := by
    rw [hpart]
    calc
      (∑ t ∈ D.leafTranscripts.toFinset,
          ∑ p ∈ rowFin t ×ˢ colFin t,
            μ.weight p * boolSign (D.eval p.1 p.2) * boolSign (f p.1 p.2))
          ≤ ∑ _t ∈ D.leafTranscripts.toFinset, funcDisc μ f := Finset.sum_le_sum hleaf_le
      _ = (D.leafTranscripts.toFinset.card : ℚ) * funcDisc μ f := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (D.leafCount : ℚ) * funcDisc μ f := by rw [D.card_leafTranscripts_toFinset]
  have h2 : (D.leafCount : ℚ) * funcDisc μ f ≤ (2 ^ D.depth : ℚ) * funcDisc μ f := by
    have hpow : (D.leafCount : ℚ) ≤ (2 ^ D.depth : ℚ) := by
      exact_mod_cast D.leafCount_le_two_pow_depth
    exact mul_le_mul_of_nonneg_right hpow (funcDisc_nonneg μ f)
  exact ⟨h1, h1.trans h2⟩

/-- Combined Yao's Minimax + Discrepancy Lower Bound for public-coin randomized protocols:
every public-coin protocol `P` computing `f` with error `≤ ε` satisfies
`1 - 2 * ε ≤ 2 ^ P.depth * funcDisc μ f` for every distribution `μ`. -/
theorem pubRand_discrepancy_lower_bound {Ω α β : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype α] [Fintype β]
    {P : PubRandProtocol Ω α β Bool} {f : α → β → Bool} {ε : ℚ}
    (hP : P.ComputesWithErr f ε) (μ : InputDist α β) :
    1 - 2 * ε ≤ (2 ^ P.depth : ℚ) * funcDisc μ f := by
  obtain ⟨ω, hdepth, herr⟩ := yao_minimax_easy hP μ
  have hdisc := (discrepancy_lower_bound (P.proto ω) μ f).2
  have hpow : (2 ^ (P.proto ω).depth : ℚ) ≤ (2 ^ P.depth : ℚ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) hdepth
  calc
    1 - 2 * ε ≤ 1 - 2 * distErr (P.proto ω) μ f := by linarith
    _ ≤ (2 ^ (P.proto ω).depth : ℚ) * funcDisc μ f := hdisc
    _ ≤ (2 ^ P.depth : ℚ) * funcDisc μ f :=
        mul_le_mul_of_nonneg_right hpow (funcDisc_nonneg μ f)

theorem pubRand_discrepancy_div_lower_bound {Ω α β : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype α] [Fintype β]
    {P : PubRandProtocol Ω α β Bool} {f : α → β → Bool} {ε : ℚ}
    (hP : P.ComputesWithErr f ε) (μ : InputDist α β) (hpos : 0 < funcDisc μ f) :
    (1 - 2 * ε) / funcDisc μ f ≤ (2 ^ P.depth : ℚ) :=
  (div_le_iff₀ hpos).mpr (pubRand_discrepancy_lower_bound hP μ)

/-! ## Section 5: Lindsey's Lemma & Unconditional $\Omega(n)$ Randomized Lower Bound for `IP_n` -/

/-- Lindsey's Lemma (exact squared integer form): for any subsets `A, B ⊆ (Fin n → Bool)`,
`(∑ x ∈ A, ∑ y ∈ B, (-1)^{⟨x, y⟩}) ^ 2 ≤ |A| * |B| * 2 ^ n`. -/
theorem lindsey_lemma (n : ℕ) (A B : Finset (Fin n → Bool)) :
    (∑ x ∈ A, ∑ y ∈ B, boolSignInt (innerProdFunc n x y)) ^ 2 ≤
    (A.card : ℤ) * (B.card : ℤ) * (2 ^ n : ℤ) := by
  let S : (Fin n → Bool) → ℤ := fun y => ∑ x ∈ A, boolSignInt (innerProdFunc n x y)
  have hswap : (∑ x ∈ A, ∑ y ∈ B, boolSignInt (innerProdFunc n x y)) = ∑ y ∈ B, S y :=
    Finset.sum_comm
  rw [hswap]
  have hcs : (∑ y ∈ B, S y) ^ 2 ≤ (B.card : ℤ) * ∑ y ∈ B, (S y) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hext : (∑ y ∈ B, (S y) ^ 2) ≤ ∑ y : Fin n → Bool, (S y) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun y => sq_nonneg (S y)
  have hexpand : (∑ y : Fin n → Bool, (S y) ^ 2) = (A.card : ℤ) * (2 ^ n : ℤ) := by
    have hsq : ∀ y : Fin n → Bool,
        (S y) ^ 2 = ∑ x₁ ∈ A, ∑ x₂ ∈ A,
          boolSignInt (innerProdFunc n x₁ y) * boolSignInt (innerProdFunc n x₂ y) := by
      intro y
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hswap2 :
        (∑ x₁ ∈ A, ∑ y : Fin n → Bool, ∑ x₂ ∈ A,
          boolSignInt (innerProdFunc n x₁ y) * boolSignInt (innerProdFunc n x₂ y)) =
        ∑ x₁ ∈ A, ∑ x₂ ∈ A, ∑ y : Fin n → Bool,
          boolSignInt (innerProdFunc n x₁ y) * boolSignInt (innerProdFunc n x₂ y) :=
      Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
    rw [hswap2]
    simp_rw [walsh_orthogonality]
    have hdiag : ∀ x₁ ∈ A, (∑ x₂ ∈ A, if x₁ = x₂ then (2 ^ n : ℤ) else 0) = (2 ^ n : ℤ) := by
      intro x₁ hx₁
      rw [Finset.sum_ite_eq A x₁]
      simp [hx₁]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul]
  calc
    (∑ y ∈ B, S y) ^ 2 ≤ (B.card : ℤ) * ∑ y ∈ B, (S y) ^ 2 := hcs
    _ ≤ (B.card : ℤ) * ∑ y : Fin n → Bool, (S y) ^ 2 :=
        mul_le_mul_of_nonneg_left hext (Nat.cast_nonneg B.card)
    _ = (B.card : ℤ) * ((A.card : ℤ) * (2 ^ n : ℤ)) := by rw [hexpand]
    _ = (A.card : ℤ) * (B.card : ℤ) * (2 ^ n : ℤ) := by ring

/-- Rectangle discrepancy bound for `IP_n` under the uniform distribution:
`(rectDisc uniformDist (innerProdFunc n) A B) ^ 2 ≤ 1 / 2 ^ n`. -/
theorem rectDisc_innerProd_sq_le (n : ℕ) (A B : Finset (Fin n → Bool)) :
    (rectDisc (uniformDist (Fin n → Bool) (Fin n → Bool)) (innerProdFunc n) A B) ^ 2 ≤
    1 / (2 ^ n : ℚ) := by
  unfold rectDisc uniformDist
  dsimp only
  rw [sq_abs]
  have hcard : (Fintype.card (Fin n → Bool) : ℚ) = (2 ^ n : ℚ) := by simp
  rw [hcard]
  have hpull :
      (∑ x ∈ A, ∑ y ∈ B, (1 / ((2 ^ n : ℚ) * (2 ^ n : ℚ))) * boolSign (innerProdFunc n x y)) =
      (1 / ((2 ^ n : ℚ) * (2 ^ n : ℚ))) *
        ((∑ x ∈ A, ∑ y ∈ B, boolSignInt (innerProdFunc n x y) : ℤ) : ℚ) := by
    simp only [← Finset.mul_sum]
    congr 1
    push_cast
    simp
  rw [hpull, mul_pow]
  have hlind_q :
      (((∑ x ∈ A, ∑ y ∈ B, boolSignInt (innerProdFunc n x y) : ℤ) : ℚ) ^ 2) ≤
      (A.card : ℚ) * (B.card : ℚ) * (2 ^ n : ℚ) := by
    exact_mod_cast lindsey_lemma n A B
  have hA : (A.card : ℚ) ≤ (2 ^ n : ℚ) := by
    have : A.card ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ A
    simpa using (Nat.cast_le (α := ℚ)).mpr this
  have hB : (B.card : ℚ) ≤ (2 ^ n : ℚ) := by
    have : B.card ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ B
    simpa using (Nat.cast_le (α := ℚ)).mpr this
  have hnum : (A.card : ℚ) * (B.card : ℚ) * (2 ^ n : ℚ) ≤
      (2 ^ n : ℚ) * (2 ^ n : ℚ) * (2 ^ n : ℚ) := by
    have hpos : (0 : ℚ) ≤ 2 ^ n := by positivity
    have hA0 : (0 : ℚ) ≤ A.card := Nat.cast_nonneg _
    have hB0 : (0 : ℚ) ≤ B.card := Nat.cast_nonneg _
    have hAB : (A.card : ℚ) * (B.card : ℚ) ≤ (2 ^ n : ℚ) * (2 ^ n : ℚ) :=
      mul_le_mul hA hB hB0 hpos
    exact mul_le_mul_of_nonneg_right hAB hpos
  have h2pos : (2 ^ n : ℚ) ≠ 0 := by positivity
  calc
    (1 / ((2 ^ n : ℚ) * (2 ^ n : ℚ))) ^ 2 *
        (((∑ x ∈ A, ∑ y ∈ B, boolSignInt (innerProdFunc n x y) : ℤ) : ℚ) ^ 2)
        ≤ (1 / ((2 ^ n : ℚ) * (2 ^ n : ℚ))) ^ 2 * ((2 ^ n : ℚ) * (2 ^ n : ℚ) * (2 ^ n : ℚ)) :=
          mul_le_mul_of_nonneg_left (hlind_q.trans hnum) (sq_nonneg _)
    _ = 1 / (2 ^ n : ℚ) := by
          field_simp [h2pos]

/-- Discrepancy bound for `IP_n` under the uniform distribution:
`(funcDisc uniformDist (innerProdFunc n)) ^ 2 ≤ 1 / 2 ^ n` (i.e. `funcDisc ≤ 2 ^ (-n/2)`). -/
theorem funcDisc_innerProd_sq_le (n : ℕ) :
    (funcDisc (uniformDist (Fin n → Bool) (Fin n → Bool)) (innerProdFunc n)) ^ 2 ≤
    1 / (2 ^ n : ℚ) := by
  obtain ⟨A, B, hAB⟩ :=
    exists_rectDisc_eq_funcDisc (uniformDist (Fin n → Bool) (Fin n → Bool)) (innerProdFunc n)
  rw [← hAB]
  exact rectDisc_innerProd_sq_le n A B

/-- Unconditional Public-Coin Randomized Lower Bound for Inner Product (`IP_n`):
every public-coin randomized protocol `P` computing `IP_n` with error `ε ≤ 1 / 2` satisfies
`(1 - 2 * ε) ^ 2 * 2 ^ n ≤ 2 ^ (2 * P.depth)`. -/
theorem innerProd_pubRand_lower_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {n : ℕ} {P : PubRandProtocol Ω (Fin n → Bool) (Fin n → Bool) Bool} {ε : ℚ}
    (hε : ε ≤ 1 / 2) (hP : P.ComputesWithErr (innerProdFunc n) ε) :
    (1 - 2 * ε) ^ 2 * (2 ^ n : ℚ) ≤ (2 ^ (2 * P.depth) : ℚ) := by
  let μ := uniformDist (Fin n → Bool) (Fin n → Bool)
  have h1 : 1 - 2 * ε ≤ (2 ^ P.depth : ℚ) * funcDisc μ (innerProdFunc n) :=
    pubRand_discrepancy_lower_bound hP μ
  have h0 : 0 ≤ 1 - 2 * ε := by linarith
  have hsq : (1 - 2 * ε) ^ 2 ≤ ((2 ^ P.depth : ℚ) * funcDisc μ (innerProdFunc n)) ^ 2 :=
    pow_le_pow_left₀ h0 h1 2
  rw [mul_pow] at hsq
  have hdisc := funcDisc_innerProd_sq_le n
  have h2pow : ((2 ^ P.depth : ℚ) ^ 2) = (2 ^ (2 * P.depth) : ℚ) := by
    rw [← pow_mul, mul_comm]
  have hbound : (1 - 2 * ε) ^ 2 ≤ (2 ^ (2 * P.depth) : ℚ) * (1 / (2 ^ n : ℚ)) := by
    calc
      (1 - 2 * ε) ^ 2 ≤ (2 ^ P.depth : ℚ) ^ 2 * (funcDisc μ (innerProdFunc n)) ^ 2 := hsq
      _ ≤ (2 ^ P.depth : ℚ) ^ 2 * (1 / (2 ^ n : ℚ)) :=
          mul_le_mul_of_nonneg_left hdisc (sq_nonneg _)
      _ = (2 ^ (2 * P.depth) : ℚ) * (1 / (2 ^ n : ℚ)) := by rw [h2pow]
  have h2n_pos : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
  calc
    (1 - 2 * ε) ^ 2 * (2 ^ n : ℚ)
        ≤ ((2 ^ (2 * P.depth) : ℚ) * (1 / (2 ^ n : ℚ))) * (2 ^ n : ℚ) :=
          mul_le_mul_of_nonneg_right hbound h2n_pos.le
    _ = (2 ^ (2 * P.depth) : ℚ) := by field_simp [h2n_pos.ne']

/-- Explicit $\Omega(n)$ randomized communication lower bound for `IP_n` at constant error `1 / 3`:
every public-coin randomized protocol computing `IP_n` with error `≤ 1 / 3` satisfies
`n ≤ 2 * P.depth + 3`, hence `n / 2 - 1 ≤ P.depth` and `n / 2 - 2 ≤ P.depth`. -/
theorem innerProd_pubRand_lower_bound_one_third {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {n : ℕ} {P : PubRandProtocol Ω (Fin n → Bool) (Fin n → Bool) Bool}
    (hP : P.ComputesWithErr (innerProdFunc n) (1 / 3)) :
    n ≤ 2 * P.depth + 3 ∧ n / 2 - 1 ≤ P.depth ∧ n / 2 - 2 ≤ P.depth := by
  have h := innerProd_pubRand_lower_bound (by norm_num : (1 / 3 : ℚ) ≤ 1 / 2) hP
  have h9 : (2 ^ n : ℚ) ≤ 9 * (2 ^ (2 * P.depth) : ℚ) := by linarith
  have hlt_q : (2 ^ n : ℚ) < (2 ^ (2 * P.depth + 4) : ℚ) := by
    have h16 : (2 ^ (2 * P.depth + 4) : ℚ) = 16 * (2 ^ (2 * P.depth) : ℚ) := by
      rw [pow_add]
      norm_num
      ring
    have hpos : (0 : ℚ) < (2 ^ (2 * P.depth) : ℚ) := by positivity
    linarith
  have hlt_nat : 2 ^ n < 2 ^ (2 * P.depth + 4) := by exact_mod_cast hlt_q
  have hn_lt : n < 2 * P.depth + 4 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_nat
  refine ⟨by omega, by omega, by omega⟩

/-- Corollary for private-coin randomized protocols computing `IP_n` with error `≤ 1 / 3`. -/
theorem innerProd_privRand_lower_bound_one_third {ΩA ΩB : Type*}
    [Fintype ΩA] [Nonempty ΩA] [Fintype ΩB] [Nonempty ΩB]
    {n : ℕ} {P : PrivRandProtocol ΩA ΩB (Fin n → Bool) (Fin n → Bool) Bool}
    (hP : P.ComputesWithErr (innerProdFunc n) (1 / 3)) :
    n ≤ 2 * P.depth + 3 ∧ n / 2 - 1 ≤ P.depth ∧ n / 2 - 2 ≤ P.depth := by
  have h := innerProd_pubRand_lower_bound_one_third hP
  rwa [P.toPubRand_depth] at h

/-! ## Section 6: Concrete Verified Expressivity Witnesses (`n = 2, 3, 4` and Finite-`n` Separations) -/

/-- Witness 1 (`n = 2`): public-coin `eqPubProtocol 2 2` has depth `3`, error `≤ 1 / 4`, exact
error `0` on equal inputs and exact error `1 / 4` on `![false, true] ≠ ![true, false]`. -/
theorem witness_eqPub_n2 :
    (eqPubProtocol 2 2).depth = 3 ∧
    (eqPubProtocol 2 2).ComputesWithErr (eqFunc 2) (1 / 4) ∧
    (eqPubProtocol 2 2).errProb (eqFunc 2) ![false, true] ![false, true] = 0 ∧
    (eqPubProtocol 2 2).errProb (eqFunc 2) ![false, true] ![true, false] = 1 / 4 := by
  refine ⟨eqPubProtocol_depth 2 2, ?_, eqPubProtocol_errProb_eq 2 2 _, ?_⟩
  · have h := eqPubProtocol_computesWithErr 2 2
    norm_num at h
    exact h
  · have hne : (![false, true] : Fin 2 → Bool) ≠ ![true, false] := by decide
    have h := eqPubProtocol_errProb_ne 2 hne
    norm_num at h
    exact h

/-- Witness 2 (`n = 3`): public-coin `eqPubProtocol 3 2` has depth `3 < 4 = minCommDepth (eqFunc 3)`
and error `≤ 1 / 4`. -/
theorem witness_eqPub_n3 :
    (eqPubProtocol 3 2).depth = 3 ∧
    minCommDepth (eqFunc 3) = 4 ∧
    (eqPubProtocol 3 2).depth < minCommDepth (eqFunc 3) ∧
    (eqPubProtocol 3 2).ComputesWithErr (eqFunc 3) (1 / 4) := by
  have h := eq_pubRand_vs_det_separation (n := 3) (k := 2) (by decide) (by decide)
  norm_num at h
  exact h

/-- Witness 3 (`n = 4`): public-coin `eqPubProtocol 4 3` achieves depth `4 < 5 = minCommDepth (eqFunc 4)`
with error `≤ 1 / 8`, and exact error `1 / 8` on distinct `4`-bit vectors. -/
theorem witness_eqPub_n4 :
    (eqPubProtocol 4 3).depth = 4 ∧
    minCommDepth (eqFunc 4) = 5 ∧
    (eqPubProtocol 4 3).depth < minCommDepth (eqFunc 4) ∧
    (eqPubProtocol 4 3).ComputesWithErr (eqFunc 4) (1 / 8) ∧
    (eqPubProtocol 4 3).errProb (eqFunc 4) ![true, false, true, false]
      ![true, false, false, true] = 1 / 8 := by
  have hsep := eq_pubRand_vs_det_separation (n := 4) (k := 3) (by decide) (by decide)
  have hne : (![true, false, true, false] : Fin 4 → Bool) ≠ ![true, false, false, true] := by decide
  refine ⟨hsep.1, hsep.2.1, hsep.2.2.1, ?_, ?_⟩
  · have h := hsep.2.2.2
    norm_num at h
    exact h
  · have h := eqPubProtocol_errProb_ne 3 hne
    norm_num at h
    exact h

/-- Witness 4 (`n = 2, p = 7`): private-coin polynomial fingerprinting has depth `7` and error
`≤ 1 / 3` (in fact `≤ 1 / 7` on every distinct pair). -/
theorem witness_eqPrivPoly_n2 :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    (eqPrivPolyProtocolWithPrime 2 7).depth = 7 ∧
    (eqPrivPolyProtocolWithPrime 2 7).ComputesWithErr (eqFunc 2) (1 / 3) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ⟨by rw [eqPrivPolyProtocolWithPrime_depth]; decide,
    eqPrivPolyProtocolWithPrime_computesWithErr (by decide)⟩

/-- Witness 5 (`n = 3, p = 11`): private-coin polynomial fingerprinting has depth `9` and error
`≤ 1 / 3` (in fact `≤ 2 / 11`). -/
theorem witness_eqPrivPoly_n3 :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    (eqPrivPolyProtocolWithPrime 3 11).depth = 9 ∧
    (eqPrivPolyProtocolWithPrime 3 11).ComputesWithErr (eqFunc 3) (1 / 3) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact ⟨by rw [eqPrivPolyProtocolWithPrime_depth]; decide,
    eqPrivPolyProtocolWithPrime_computesWithErr (by decide)⟩

/-- Witness 6 (`n = 4, p = 13`): private-coin polynomial fingerprinting has depth `9` and error
`≤ 1 / 3` (in fact `≤ 3 / 13`). -/
theorem witness_eqPrivPoly_n4 :
    have : Fact (Nat.Prime 13) := ⟨by decide⟩
    (eqPrivPolyProtocolWithPrime 4 13).depth = 9 ∧
    (eqPrivPolyProtocolWithPrime 4 13).ComputesWithErr (eqFunc 4) (1 / 3) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact ⟨by rw [eqPrivPolyProtocolWithPrime_depth]; decide,
    eqPrivPolyProtocolWithPrime_computesWithErr (by decide)⟩

/-- Witness 7 (`n = 16, p = 53`): concrete finite-`n` separation showing private-coin polynomial
fingerprinting (`depth = 13`) strictly beats deterministic `minCommDepth (eqFunc 16) = 17`. -/
theorem witness_eqPrivPoly_n16_beats_det :
    have : Fact (Nat.Prime 53) := ⟨by decide⟩
    (eqPrivPolyProtocolWithPrime 16 53).depth = 13 ∧
    minCommDepth (eqFunc 16) = 17 ∧
    (eqPrivPolyProtocolWithPrime 16 53).depth < minCommDepth (eqFunc 16) ∧
    (eqPrivPolyProtocolWithPrime 16 53).ComputesWithErr (eqFunc 16) (1 / 3) := by
  have : Fact (Nat.Prime 53) := ⟨by decide⟩
  have hd : (eqPrivPolyProtocolWithPrime 16 53).depth = 13 := by
    rw [eqPrivPolyProtocolWithPrime_depth]
    decide
  have hmin : minCommDepth (eqFunc 16) = 17 := minCommDepth_eqFunc (by decide)
  exact ⟨hd, hmin, by omega, eqPrivPolyProtocolWithPrime_computesWithErr (by decide)⟩

/-- Witness 8 (`n = 2, 3, 4`): concrete evaluations and uniform discrepancy bounds for `IP_n`. -/
theorem witness_innerProd_evals :
    innerProdFunc 2 ![true, true] ![true, false] = true ∧
    innerProdFunc 2 ![true, true] ![true, true] = false ∧
    innerProdFunc 3 ![true, false, true] ![true, true, true] = false ∧
    innerProdFunc 4 ![true, true, true, false] ![true, false, false, true] = true ∧
    (funcDisc (uniformDist (Fin 2 → Bool) (Fin 2 → Bool)) (innerProdFunc 2)) ^ 2 ≤ 1 / 4 ∧
    (funcDisc (uniformDist (Fin 3 → Bool) (Fin 3 → Bool)) (innerProdFunc 3)) ^ 2 ≤ 1 / 8 ∧
    (funcDisc (uniformDist (Fin 4 → Bool) (Fin 4 → Bool)) (innerProdFunc 4)) ^ 2 ≤ 1 / 16 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · have h := funcDisc_innerProd_sq_le 2; norm_num at h; exact h
  · have h := funcDisc_innerProd_sq_le 3; norm_num at h; exact h
  · have h := funcDisc_innerProd_sq_le 4; norm_num at h; exact h

/-- Witness 9 (`n = 4` and `n = 10`): any public-coin randomized protocol computing `IP_4` with
error `≤ 1 / 3` needs depth `≥ 1`, and any such protocol for `IP_10` needs depth `≥ 4`. -/
theorem witness_innerProd_lower_bounds {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {P4 : PubRandProtocol Ω (Fin 4 → Bool) (Fin 4 → Bool) Bool}
    (hP4 : P4.ComputesWithErr (innerProdFunc 4) (1 / 3))
    {P10 : PubRandProtocol Ω (Fin 10 → Bool) (Fin 10 → Bool) Bool}
    (hP10 : P10.ComputesWithErr (innerProdFunc 10) (1 / 3)) :
    1 ≤ P4.depth ∧ 4 ≤ P10.depth := by
  have h4 := (innerProd_pubRand_lower_bound_one_third hP4).1
  have h10 := (innerProd_pubRand_lower_bound_one_third hP10).1
  omega

end ComplexityTheory.CommunicationRandomized
