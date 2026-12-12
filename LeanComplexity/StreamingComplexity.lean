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
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Count
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Data-Stream Complexity & Sketching

`[PROVED]` Formalization of foundational data-stream lower bounds, linear sketching, deterministic
heavy-hitter algorithms, and reservoir sampling:

1. **Deterministic & Multi-Pass Streaming Model and Communication Reduction**:
   - `DetStreamAlg Σ S γ` with state space `S`, bit-space `spaceBits := Nat.clog 2 (Fintype.card S)`,
     single-pass `runPass`, and `p`-pass execution `runMultiPass p`.
   - `multiPass_stream_to_comm`: any `p`-pass (`p ≥ 1`) deterministic streaming algorithm computing a
     two-party Boolean function `f x y` over a concatenated stream `encA x ++ encB y` yields a
     two-party `CommProtocol` of depth at most `(2 * p - 1) * spaceBits + 1` (the final `+ 1` bit
     conveys the Boolean output back to Alice in Yao's model where both parties output the answer).
   - `multiPass_stream_to_comm_general`: for arbitrary output type `γ`, yields a `CommProtocol` of
     depth at most `2 * p * spaceBits`.
   - Unconditional multi-pass space lower bounds via `minCommDepth_eqFunc` and
     `minCommDepth_disjFunc`:
     - `multiPass_eq_space_lower_bound`: any `p`-pass streaming algorithm deciding `EQ_n` needs
       `(2 * p - 1) * spaceBits ≥ n`, hence `spaceBits ≥ ⌈n / (2 * p - 1)⌉` (and `spaceBits ≥ n` in
       1 pass, which is proved exact and tight via `eq_onePass_upper_bound`).
     - `multiPass_disj_space_lower_bound`: any `p`-pass streaming algorithm deciding `DISJ_n` needs
       `(2 * p - 1) * spaceBits ≥ n`, hence `spaceBits ≥ ⌈n / (2 * p - 1)⌉` (and `spaceBits ≥ n` in
       1 pass).
2. **Exact 1-Pass Space Lower Bounds for Stream Statistics**:
   - Frequency vector `freqVec`, distinct element count `F0`, second frequency moment `F2`, fourth
     frequency moment `F4`, and maximum frequency `Finfty`.
   - `exact_F0_space_lower_bound`: any 1-pass deterministic streaming algorithm computing exact `F0`
     on streams over `Fin n` has `Fintype.card S ≥ 2 ^ n` and `spaceBits ≥ n`.
   - `exact_Finfty_space_lower_bound`: any 1-pass deterministic streaming algorithm computing exact
     `Finfty` on streams over `Fin n` has `Fintype.card S ≥ 2 ^ n` and `spaceBits ≥ n`.
   - `exact_F2_space_lower_bound`: any 1-pass deterministic streaming algorithm computing exact `F2`
     on streams over `Fin n` has `Fintype.card S ≥ 2 ^ n` and `spaceBits ≥ n`.
3. **Alon–Matias–Szegedy (1999) Tug-of-War `F_2` Sketch**:
   - `FourWiseIndepSignFamily Ω n`: finite sample space of 4-wise independent uniform `{-1, +1}`
     sign vectors, with constructive existence `fourWiseIndep_exists` for all `n`.
   - Linear 1-pass Tug-of-War sketch `amsSketch` and estimator `amsEst` (`ams_sketch_streaming`).
   - Exact unbiasedness `ams_expectation_eq_F2`: `𝔼[Z^2] = F_2`.
   - Exact fourth-moment and variance identities `ams_second_moment_eq`
     (`𝔼[Z^4] = 3 F_2^2 - 2 F_4`), `ams_variance_eq` (`Var[Z^2] = 2 (F_2^2 - F_4)`), and
     `ams_variance_le_two_F2_sq` (`Var[Z^2] ≤ 2 F_2^2`).
   - Exact rational Chebyshev concentration `ams_chebyshev_bound` for the average of `t ≥ 1`
     independent estimators: `Pr[|Y_t - F_2| ≥ ε * F_2] ≤ 2 / (t * ε^2)`.
4. **Boyer–Moore Majority & Misra–Gries Heavy Hitters (Deterministic Upper Bounds)**:
   - `boyerMoore`: 1-pass 2-variable algorithm with exact invariant `boyerMoore_invariant` and
     correctness `boyerMoore_majority_correct`.
   - `misraGries k`: 1-pass `k`-counter table with exact invariant `misraGries_invariant`, error
     bound `misraGries_error_bound` (`freq x w - est(x) ≤ w.length / (k + 1)`), and guarantee
     `misraGries_heavy_hitter_mem`.
5. **Vitter (1985) Reservoir Sampling**:
   - Exact rational marginal probability distribution `reservoirProb m i` for 1-item reservoir
     sampling on a stream of length `m`, with exact uniformity proof `reservoirSample_uniform`
     (`reservoirProb m i = 1 / m`) and element-frequency corollary `reservoirSample_prob_elem`.
6. **Non-trivial Expressivity Witnesses**:
   - Concrete verified witnesses for exact lower bounds, tightness of `EQ_1`, multi-pass `DISJ`,
     AMS expectation/variance, Boyer–Moore, Misra–Gries, and reservoir sampling.

*References:*
- N. Alon, Y. Matias, and M. Szegedy, *The space complexity of approximating the frequency moments*,
  Journal of Computer and System Sciences 58(1), 1999, pp. 137–147.
- R. S. Boyer and J. S. Moore, *MJRTY — A Fast Majority Vote Algorithm*, Automated Reasoning:
  Essays in Honor of Woody Bledsoe, 1991, pp. 105–117.
- J. Misra and D. Gries, *Finding repeated elements*, Science of Computer Programming 2(2), 1982,
  pp. 143–152.
- J. S. Vitter, *Random sampling with a reservoir*, ACM Transactions on Mathematical Software
  11(1), 1985, pp. 37–57.
- A. Chakrabarti, *Data Stream Algorithms*, Lecture Notes, Dartmouth College.
-/

@[expose] public section

namespace ComplexityTheory.StreamingComplexity

open ComplexityTheory

/-! ## Section 1: Deterministic & Multi-Pass Streaming Model & Communication Reduction -/

/-- A deterministic streaming algorithm over input alphabet `σ` with memory state space `S` and
output type `γ`. -/
structure DetStreamAlg (σ S γ : Type*) where
  init : S
  step : S → σ → S
  out : S → γ

namespace DetStreamAlg

/-- The space complexity (in bits) of a deterministic streaming algorithm with finite state space
`S`: `⌈log₂ |S|⌉ = Nat.clog 2 (Fintype.card S)`. -/
def spaceBits {σ S γ : Type*} [Fintype S] (_alg : DetStreamAlg σ S γ) : ℕ :=
  Nat.clog 2 (Fintype.card S)

/-- Execute a streaming algorithm starting from state `s` over a stream `w`. -/
def runFrom {σ S γ : Type*} (alg : DetStreamAlg σ S γ) (s : S) (w : List σ) : S :=
  w.foldl alg.step s

/-- Execute a single left-to-right pass over stream `w` starting from `alg.init`. -/
def runPass {σ S γ : Type*} (alg : DetStreamAlg σ S γ) (w : List σ) : S :=
  alg.runFrom alg.init w

/-- Execute `p` left-to-right passes over stream `w`, returning the final memory state. -/
def runMultiPassState {σ S γ : Type*} (alg : DetStreamAlg σ S γ) : ℕ → List σ → S
  | 0, _ => alg.init
  | p + 1, w => alg.runFrom (alg.runMultiPassState p w) w

/-- Execute `p` left-to-right passes over stream `w`, returning the output value. -/
def runMultiPass {σ S γ : Type*} (alg : DetStreamAlg σ S γ) (p : ℕ) (w : List σ) : γ :=
  alg.out (alg.runMultiPassState p w)

/-- Execute `p` additional left-to-right passes over stream `w` starting from an arbitrary state
`s`. -/
def runMultiPassFrom {σ S γ : Type*} (alg : DetStreamAlg σ S γ) : ℕ → S → List σ → S
  | 0, s, _ => s
  | p + 1, s, w => alg.runMultiPassFrom p (alg.runFrom s w) w

@[simp]
theorem runFrom_nil {σ S γ : Type*} (alg : DetStreamAlg σ S γ) (s : S) :
    alg.runFrom s [] = s := rfl

@[simp]
theorem runFrom_cons {σ S γ : Type*} (alg : DetStreamAlg σ S γ) (s : S) (a : σ) (w : List σ) :
    alg.runFrom s (a :: w) = alg.runFrom (alg.step s a) w := rfl

theorem runFrom_append {σ S γ : Type*} (alg : DetStreamAlg σ S γ) (s : S) (w₁ w₂ : List σ) :
    alg.runFrom s (w₁ ++ w₂) = alg.runFrom (alg.runFrom s w₁) w₂ :=
  List.foldl_append

theorem runPass_append {σ S γ : Type*} (alg : DetStreamAlg σ S γ) (w₁ w₂ : List σ) :
    alg.runPass (w₁ ++ w₂) = alg.runFrom (alg.runPass w₁) w₂ :=
  alg.runFrom_append alg.init w₁ w₂

theorem runMultiPassFrom_succ_right {σ S γ : Type*} (alg : DetStreamAlg σ S γ)
    (p : ℕ) (s : S) (w : List σ) :
    alg.runMultiPassFrom (p + 1) s w = alg.runFrom (alg.runMultiPassFrom p s w) w := by
  induction p generalizing s with
  | zero => rfl
  | succ p ih =>
    simp only [runMultiPassFrom]
    exact ih (alg.runFrom s w)

theorem runMultiPassFrom_init {σ S γ : Type*} (alg : DetStreamAlg σ S γ)
    (p : ℕ) (w : List σ) :
    alg.runMultiPassFrom p alg.init w = alg.runMultiPassState p w := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [runMultiPassFrom_succ_right, ih]
    rfl

theorem runMultiPass_one {σ S γ : Type*} (alg : DetStreamAlg σ S γ) (w : List σ) :
    alg.runMultiPass 1 w = alg.out (alg.runPass w) := rfl

/-- Predicate stating that `alg` computes `f` in `p` passes over streams `w : List σ`. -/
def ComputesInPasses {σ S γ : Type*} (alg : DetStreamAlg σ S γ) (p : ℕ) (f : List σ → γ) : Prop :=
  ∀ w, alg.runMultiPass p w = f w

/-- Predicate stating that `alg` computes a two-party function `f : α → β → γ` in `p` passes over
the concatenated stream `encA x ++ encB y`. -/
def ComputesTwoParty {σ S α β γ : Type*} (alg : DetStreamAlg σ S γ) (p : ℕ)
    (encA : α → List σ) (encB : β → List σ) (f : α → β → γ) : Prop :=
  ∀ x y, alg.runMultiPass p (encA x ++ encB y) = f x y

end DetStreamAlg

/-! ### Bit-Encoding Protocol Gadgets for Streaming Simulation -/

/-- Protocol gadget in which Alice transmits `k` bits encoding `f x < 2 ^ k` (LSB first) and then
continues with protocol `cont (f x)`. -/
def aliceSendNat {α β γ : Type*} :
    (k : ℕ) → (α → ℕ) → (ℕ → CommProtocol α β γ) → CommProtocol α β γ
  | 0, _, cont => cont 0
  | k + 1, f, cont =>
      .alice (fun x => decide (f x % 2 = 1))
        (aliceSendNat k (fun x => f x / 2) (fun m => cont (2 * m)))
        (aliceSendNat k (fun x => f x / 2) (fun m => cont (2 * m + 1)))

/-- Protocol gadget in which Bob transmits `k` bits encoding `g y < 2 ^ k` (LSB first) and then
continues with protocol `cont (g y)`. -/
def bobSendNat {α β γ : Type*} :
    (k : ℕ) → (β → ℕ) → (ℕ → CommProtocol α β γ) → CommProtocol α β γ
  | 0, _, cont => cont 0
  | k + 1, g, cont =>
      .bob (fun y => decide (g y % 2 = 1))
        (bobSendNat k (fun y => g y / 2) (fun m => cont (2 * m)))
        (bobSendNat k (fun y => g y / 2) (fun m => cont (2 * m + 1)))

theorem aliceSendNat_eval {α β γ : Type*} :
    ∀ (k : ℕ) (f : α → ℕ) (cont : ℕ → CommProtocol α β γ) (x : α) (y : β),
      f x < 2 ^ k → (aliceSendNat k f cont).eval x y = (cont (f x)).eval x y
  | 0, f, cont, x, y, hlt => by
    have h0 : f x = 0 := by omega
    simp [aliceSendNat, h0]
  | k + 1, f, cont, x, y, hlt => by
    simp only [aliceSendNat, CommProtocol.eval]
    have hdiv : f x / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    split_ifs with hmod
    · rw [decide_eq_true_eq] at hmod
      rw [aliceSendNat_eval k (fun x => f x / 2) (fun m => cont (2 * m + 1)) x y hdiv]
      have hrec : 2 * (f x / 2) + 1 = f x := by omega
      rw [hrec]
    · rw [decide_eq_true_eq] at hmod
      rw [aliceSendNat_eval k (fun x => f x / 2) (fun m => cont (2 * m)) x y hdiv]
      have hrec : 2 * (f x / 2) = f x := by omega
      rw [hrec]

theorem bobSendNat_eval {α β γ : Type*} :
    ∀ (k : ℕ) (g : β → ℕ) (cont : ℕ → CommProtocol α β γ) (x : α) (y : β),
      g y < 2 ^ k → (bobSendNat k g cont).eval x y = (cont (g y)).eval x y
  | 0, g, cont, x, y, hlt => by
    have h0 : g y = 0 := by omega
    simp [bobSendNat, h0]
  | k + 1, g, cont, x, y, hlt => by
    simp only [bobSendNat, CommProtocol.eval]
    have hdiv : g y / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    split_ifs with hmod
    · rw [decide_eq_true_eq] at hmod
      rw [bobSendNat_eval k (fun y => g y / 2) (fun m => cont (2 * m + 1)) x y hdiv]
      have hrec : 2 * (g y / 2) + 1 = g y := by omega
      rw [hrec]
    · rw [decide_eq_true_eq] at hmod
      rw [bobSendNat_eval k (fun y => g y / 2) (fun m => cont (2 * m)) x y hdiv]
      have hrec : 2 * (g y / 2) = g y := by omega
      rw [hrec]

theorem aliceSendNat_depth_le {α β γ : Type*} :
    ∀ (k : ℕ) (f : α → ℕ) (cont : ℕ → CommProtocol α β γ) (d : ℕ),
      (∀ m, (cont m).depth ≤ d) → (aliceSendNat k f cont).depth ≤ k + d
  | 0, _, cont, d, hd => by simpa [aliceSendNat] using hd 0
  | k + 1, f, cont, d, hd => by
    simp only [aliceSendNat, CommProtocol.depth]
    have hl := aliceSendNat_depth_le k (fun x => f x / 2) (fun m => cont (2 * m)) d (fun m => hd _)
    have hr := aliceSendNat_depth_le k (fun x => f x / 2) (fun m => cont (2 * m + 1)) d
      (fun m => hd _)
    omega

theorem bobSendNat_depth_le {α β γ : Type*} :
    ∀ (k : ℕ) (g : β → ℕ) (cont : ℕ → CommProtocol α β γ) (d : ℕ),
      (∀ m, (cont m).depth ≤ d) → (bobSendNat k g cont).depth ≤ k + d
  | 0, _, cont, d, hd => by simpa [bobSendNat] using hd 0
  | k + 1, g, cont, d, hd => by
    simp only [bobSendNat, CommProtocol.depth]
    have hl := bobSendNat_depth_le k (fun y => g y / 2) (fun m => cont (2 * m)) d (fun m => hd _)
    have hr := bobSendNat_depth_le k (fun y => g y / 2) (fun m => cont (2 * m + 1)) d
      (fun m => hd _)
    omega

/-- Alice transmits a state `f x : S` using `Nat.clog 2 (Fintype.card S)` bits. -/
noncomputable def aliceSendState {σ S α β γ γ' : Type*} [Fintype S]
    (alg : DetStreamAlg σ S γ') (f : α → S) (cont : S → CommProtocol α β γ) :
    CommProtocol α β γ :=
  let e := Fintype.equivFin S
  aliceSendNat alg.spaceBits (fun x => (e (f x)).val) fun m =>
    cont (if h : m < Fintype.card S then e.symm ⟨m, h⟩ else alg.init)

/-- Bob transmits a state `g y : S` using `Nat.clog 2 (Fintype.card S)` bits. -/
noncomputable def bobSendState {σ S α β γ γ' : Type*} [Fintype S]
    (alg : DetStreamAlg σ S γ') (g : β → S) (cont : S → CommProtocol α β γ) :
    CommProtocol α β γ :=
  let e := Fintype.equivFin S
  bobSendNat alg.spaceBits (fun y => (e (g y)).val) fun m =>
    cont (if h : m < Fintype.card S then e.symm ⟨m, h⟩ else alg.init)

theorem aliceSendState_eval {σ S α β γ γ' : Type*} [Fintype S]
    (alg : DetStreamAlg σ S γ') (f : α → S) (cont : S → CommProtocol α β γ)
    (x : α) (y : β) :
    (aliceSendState alg f cont).eval x y = (cont (f x)).eval x y := by
  unfold aliceSendState
  have hlt : ((Fintype.equivFin S) (f x)).val < 2 ^ alg.spaceBits :=
    lt_of_lt_of_le ((Fintype.equivFin S) (f x)).isLt (Nat.le_pow_clog (by decide) _)
  rw [aliceSendNat_eval alg.spaceBits _ _ x y hlt]
  simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

theorem bobSendState_eval {σ S α β γ γ' : Type*} [Fintype S]
    (alg : DetStreamAlg σ S γ') (g : β → S) (cont : S → CommProtocol α β γ)
    (x : α) (y : β) :
    (bobSendState alg g cont).eval x y = (cont (g y)).eval x y := by
  unfold bobSendState
  have hlt : ((Fintype.equivFin S) (g y)).val < 2 ^ alg.spaceBits :=
    lt_of_lt_of_le ((Fintype.equivFin S) (g y)).isLt (Nat.le_pow_clog (by decide) _)
  rw [bobSendNat_eval alg.spaceBits _ _ x y hlt]
  simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

theorem aliceSendState_depth_le {σ S α β γ γ' : Type*} [Fintype S]
    (alg : DetStreamAlg σ S γ') (f : α → S) (cont : S → CommProtocol α β γ) (d : ℕ)
    (hd : ∀ s, (cont s).depth ≤ d) :
    (aliceSendState alg f cont).depth ≤ alg.spaceBits + d :=
  aliceSendNat_depth_le alg.spaceBits _ _ d (fun _ => hd _)

theorem bobSendState_depth_le {σ S α β γ γ' : Type*} [Fintype S]
    (alg : DetStreamAlg σ S γ') (g : β → S) (cont : S → CommProtocol α β γ) (d : ℕ)
    (hd : ∀ s, (cont s).depth ≤ d) :
    (bobSendState alg g cont).depth ≤ alg.spaceBits + d :=
  bobSendNat_depth_le alg.spaceBits _ _ d (fun _ => hd _)

/-! ### Multi-Pass Streaming-to-Communication Reduction -/

/-- Simulate `p` passes of a Boolean-output streaming algorithm from state `s`, exchanging at most
`(2 * p - 1) * spaceBits + 1` bits for `p ≥ 1` (the final bit sends Bob's output to Alice). -/
noncomputable def simPassesBool {σ S α β : Type*} [Fintype S]
    (alg : DetStreamAlg σ S Bool) (encA : α → List σ) (encB : β → List σ) :
    ℕ → S → CommProtocol α β Bool
  | 0, s => .leaf (alg.out s)
  | 1, s =>
      aliceSendState alg (fun x => alg.runFrom s (encA x)) fun sA =>
        .bob (fun y => alg.out (alg.runFrom sA (encB y))) (.leaf false) (.leaf true)
  | p + 2, s =>
      aliceSendState alg (fun x => alg.runFrom s (encA x)) fun sA =>
        bobSendState alg (fun y => alg.runFrom sA (encB y)) fun sB =>
          simPassesBool alg encA encB (p + 1) sB

theorem simPassesBool_eval {σ S α β : Type*} [Fintype S]
    (alg : DetStreamAlg σ S Bool) (encA : α → List σ) (encB : β → List σ) :
    ∀ (p : ℕ) (s : S) (x : α) (y : β),
      (simPassesBool alg encA encB p s).eval x y =
        alg.out (alg.runMultiPassFrom p s (encA x ++ encB y))
  | 0, s, _, _ => rfl
  | 1, s, x, y => by
    simp only [simPassesBool, aliceSendState_eval, CommProtocol.eval,
      DetStreamAlg.runMultiPassFrom, DetStreamAlg.runFrom_append]
    simp
  | p + 2, s, x, y => by
    simp only [simPassesBool, aliceSendState_eval, bobSendState_eval]
    rw [simPassesBool_eval alg encA encB (p + 1) (alg.runFrom (alg.runFrom s (encA x)) (encB y))
      x y]
    simp only [DetStreamAlg.runMultiPassFrom, DetStreamAlg.runFrom_append]

theorem simPassesBool_depth_le {σ S α β : Type*} [Fintype S]
    (alg : DetStreamAlg σ S Bool) (encA : α → List σ) (encB : β → List σ) :
    ∀ (p : ℕ) (_hp : 1 ≤ p) (s : S),
      (simPassesBool alg encA encB p s).depth ≤ (2 * p - 1) * alg.spaceBits + 1
  | 0, hp, _ => by omega
  | 1, _, s => by
    unfold simPassesBool
    have h := aliceSendState_depth_le alg (fun x => alg.runFrom s (encA x))
      (fun sA => .bob (fun y => alg.out (alg.runFrom sA (encB y))) (.leaf false) (.leaf true))
      1 (fun _ => by simp [CommProtocol.depth])
    simpa using h
  | p + 2, _, s => by
    unfold simPassesBool
    have hinner := fun sA =>
      bobSendState_depth_le alg (fun y => alg.runFrom sA (encB y))
        (fun sB => simPassesBool alg encA encB (p + 1) sB)
        ((2 * (p + 1) - 1) * alg.spaceBits + 1)
        (fun sB => simPassesBool_depth_le alg encA encB (p + 1) (by omega) sB)
    have houter := aliceSendState_depth_le alg (fun x => alg.runFrom s (encA x)) _
      (alg.spaceBits + ((2 * (p + 1) - 1) * alg.spaceBits + 1)) hinner
    have harith :
        alg.spaceBits + (alg.spaceBits + ((2 * (p + 1) - 1) * alg.spaceBits + 1)) =
          (2 * (p + 2) - 1) * alg.spaceBits + 1 := by
      have h1 : 2 * (p + 1) - 1 = 2 * p + 1 := by omega
      have h2 : 2 * (p + 2) - 1 = 2 * p + 3 := by omega
      rw [h1, h2]
      ring
    omega

/-- **Multi-Pass Streaming-to-Communication Reduction** (Boolean output):
Any `p`-pass (`p ≥ 1`) deterministic streaming algorithm with finite state space `S` computing
`f x y` on `encA x ++ encB y` yields a deterministic two-party communication protocol computing `f`
of depth at most `(2 * p - 1) * alg.spaceBits + 1`. -/
theorem multiPass_stream_to_comm {σ S α β : Type*} [Fintype S]
    (alg : DetStreamAlg σ S Bool) {p : ℕ} (hp : 1 ≤ p)
    {encA : α → List σ} {encB : β → List σ} {f : α → β → Bool}
    (hcomp : alg.ComputesTwoParty p encA encB f) :
    ∃ P : CommProtocol α β Bool,
      P.Computes f ∧ P.depth ≤ (2 * p - 1) * alg.spaceBits + 1 := by
  refine ⟨simPassesBool alg encA encB p alg.init, ?_,
    simPassesBool_depth_le alg encA encB p hp alg.init⟩
  intro x y
  rw [simPassesBool_eval, DetStreamAlg.runMultiPassFrom_init]
  exact hcomp x y

/-- Specialization of `multiPass_stream_to_comm` to functions `f : List σ → Bool` evaluated directly
on concatenated streams `x ++ y`. -/
theorem multiPass_stream_to_comm_concat {σ S : Type*} [Fintype S]
    (alg : DetStreamAlg σ S Bool) {p : ℕ} (hp : 1 ≤ p) {f : List σ → Bool}
    (hcomp : alg.ComputesInPasses p f) :
    ∃ P : CommProtocol (List σ) (List σ) Bool,
      P.Computes (fun x y => f (x ++ y)) ∧ P.depth ≤ (2 * p - 1) * alg.spaceBits + 1 :=
  multiPass_stream_to_comm alg hp (encA := id) (encB := id) (fun x y => hcomp (x ++ y))

/-- Simulate `p` passes of an arbitrary-output streaming algorithm by sending the state after each
half-pass, using at most `2 * p * alg.spaceBits` bits. -/
noncomputable def simPassesGeneral {σ S α β γ : Type*} [Fintype S]
    (alg : DetStreamAlg σ S γ) (encA : α → List σ) (encB : β → List σ) :
    ℕ → S → CommProtocol α β γ
  | 0, s => .leaf (alg.out s)
  | p + 1, s =>
      aliceSendState alg (fun x => alg.runFrom s (encA x)) fun sA =>
        bobSendState alg (fun y => alg.runFrom sA (encB y)) fun sB =>
          simPassesGeneral alg encA encB p sB

theorem simPassesGeneral_eval {σ S α β γ : Type*} [Fintype S]
    (alg : DetStreamAlg σ S γ) (encA : α → List σ) (encB : β → List σ) :
    ∀ (p : ℕ) (s : S) (x : α) (y : β),
      (simPassesGeneral alg encA encB p s).eval x y =
        alg.out (alg.runMultiPassFrom p s (encA x ++ encB y))
  | 0, _, _, _ => rfl
  | p + 1, s, x, y => by
    simp only [simPassesGeneral, aliceSendState_eval, bobSendState_eval]
    rw [simPassesGeneral_eval alg encA encB p (alg.runFrom (alg.runFrom s (encA x)) (encB y)) x y]
    simp only [DetStreamAlg.runMultiPassFrom, DetStreamAlg.runFrom_append]

theorem simPassesGeneral_depth_le {σ S α β γ : Type*} [Fintype S]
    (alg : DetStreamAlg σ S γ) (encA : α → List σ) (encB : β → List σ) :
    ∀ (p : ℕ) (s : S),
      (simPassesGeneral alg encA encB p s).depth ≤ 2 * p * alg.spaceBits
  | 0, _ => by simp [simPassesGeneral, CommProtocol.depth]
  | p + 1, s => by
    unfold simPassesGeneral
    have hinner := fun sA =>
      bobSendState_depth_le alg (fun y => alg.runFrom sA (encB y))
        (fun sB => simPassesGeneral alg encA encB p sB)
        (2 * p * alg.spaceBits)
        (fun sB => simPassesGeneral_depth_le alg encA encB p sB)
    have houter := aliceSendState_depth_le alg (fun x => alg.runFrom s (encA x)) _
      (alg.spaceBits + 2 * p * alg.spaceBits) hinner
    have : alg.spaceBits + (alg.spaceBits + 2 * p * alg.spaceBits) =
        2 * (p + 1) * alg.spaceBits := by ring
    omega

/-- General multi-pass streaming-to-communication reduction for arbitrary output type `γ`. -/
theorem multiPass_stream_to_comm_general {σ S α β γ : Type*} [Fintype S]
    (alg : DetStreamAlg σ S γ) (p : ℕ)
    {encA : α → List σ} {encB : β → List σ} {f : α → β → γ}
    (hcomp : alg.ComputesTwoParty p encA encB f) :
    ∃ P : CommProtocol α β γ, P.Computes f ∧ P.depth ≤ 2 * p * alg.spaceBits := by
  refine ⟨simPassesGeneral alg encA encB p alg.init, ?_,
    simPassesGeneral_depth_le alg encA encB p alg.init⟩
  intro x y
  rw [simPassesGeneral_eval, DetStreamAlg.runMultiPassFrom_init]
  exact hcomp x y

/-! ### Multi-Pass Space Lower Bounds for `EQ_n` and `DISJ_n` -/

/-- Canonical bit-stream encoding of a Boolean vector `x : Fin n → Bool`. -/
def vecToStream {n : ℕ} (x : Fin n → Bool) : List Bool :=
  List.ofFn x

/-- **Unconditional Multi-Pass Space Lower Bound for Equality (`EQ_n`)**:
Any `p`-pass (`p ≥ 1`) deterministic streaming algorithm computing `eqFunc n` on `encA x ++ encB y`
satisfies `n ≤ (2 * p - 1) * alg.spaceBits`, hence `n / (2 * p - 1) ≤ alg.spaceBits` and
`(n + (2 * p - 2)) / (2 * p - 1) ≤ alg.spaceBits` (in 1 pass, `n ≤ alg.spaceBits`). -/
theorem multiPass_eq_space_lower_bound {σ S : Type*} [Fintype S] {n p : ℕ} (hp : 1 ≤ p)
    (alg : DetStreamAlg σ S Bool) {encA encB : (Fin n → Bool) → List σ}
    (hcomp : alg.ComputesTwoParty p encA encB (eqFunc n)) :
    n ≤ (2 * p - 1) * alg.spaceBits ∧
      (n + (2 * p - 2)) / (2 * p - 1) ≤ alg.spaceBits := by
  have hmul : n ≤ (2 * p - 1) * alg.spaceBits := by
    by_cases hn : n = 0
    · subst hn; exact Nat.zero_le _
    · rcases multiPass_stream_to_comm alg hp hcomp with ⟨P, hP, hdepth⟩
      have hmin : n + 1 ≤ P.depth := by
        have := minCommDepth_eqFunc (n := n) (by omega)
        have hle := minCommDepth_le hP
        omega
      omega
  refine ⟨hmul, ?_⟩
  have hpos : 0 < 2 * p - 1 := by omega
  exact (Nat.div_le_iff_le_mul_add_pred hpos).mpr (by omega)

/-- Single-pass specialization of `multiPass_eq_space_lower_bound`: `n ≤ alg.spaceBits`. -/
theorem onePass_eq_space_lower_bound {σ S : Type*} [Fintype S] {n : ℕ}
    (alg : DetStreamAlg σ S Bool) {encA encB : (Fin n → Bool) → List σ}
    (hcomp : alg.ComputesTwoParty 1 encA encB (eqFunc n)) :
    n ≤ alg.spaceBits := by
  have h := (multiPass_eq_space_lower_bound (by omega) alg hcomp).1
  simpa using h

/-- **Unconditional Multi-Pass Space Lower Bound for Set Disjointness (`DISJ_n`)**:
Any `p`-pass (`p ≥ 1`) deterministic streaming algorithm computing `disjFunc n` on
`encA x ++ encB y` satisfies `n ≤ (2 * p - 1) * alg.spaceBits`, hence
`(n + (2 * p - 2)) / (2 * p - 1) ≤ alg.spaceBits` (in 1 pass, `n ≤ alg.spaceBits`). -/
theorem multiPass_disj_space_lower_bound {σ S : Type*} [Fintype S] {n p : ℕ} (hp : 1 ≤ p)
    (alg : DetStreamAlg σ S Bool) {encA encB : (Fin n → Bool) → List σ}
    (hcomp : alg.ComputesTwoParty p encA encB (disjFunc n)) :
    n ≤ (2 * p - 1) * alg.spaceBits ∧
      (n + (2 * p - 2)) / (2 * p - 1) ≤ alg.spaceBits := by
  have hmul : n ≤ (2 * p - 1) * alg.spaceBits := by
    by_cases hn : n = 0
    · subst hn; exact Nat.zero_le _
    · rcases multiPass_stream_to_comm alg hp hcomp with ⟨P, hP, hdepth⟩
      have hmin : n + 1 ≤ P.depth := by
        have := minCommDepth_disjFunc (n := n) (by omega)
        have hle := minCommDepth_le hP
        omega
      omega
  refine ⟨hmul, ?_⟩
  have hpos : 0 < 2 * p - 1 := by omega
  exact (Nat.div_le_iff_le_mul_add_pred hpos).mpr (by omega)

/-- Single-pass specialization of `multiPass_disj_space_lower_bound`: `n ≤ alg.spaceBits`. -/
theorem onePass_disj_space_lower_bound {σ S : Type*} [Fintype S] {n : ℕ}
    (alg : DetStreamAlg σ S Bool) {encA encB : (Fin n → Bool) → List σ}
    (hcomp : alg.ComputesTwoParty 1 encA encB (disjFunc n)) :
    n ≤ alg.spaceBits := by
  have h := (multiPass_disj_space_lower_bound (by omega) alg hcomp).1
  simpa using h

/-- **Tightness of the 1-Pass `EQ_n` Lower Bound**:
For every `n : ℕ`, the XOR-accumulator streaming algorithm over indexed bit-updates `Fin n × Bool`
computes `eqFunc n` in 1 pass using exact space `alg.spaceBits = n` (`2 ^ n` states). -/
def eqOnePassAlg (n : ℕ) : DetStreamAlg (Fin n × Bool) (Fin n → Bool) Bool where
  init := fun _ => false
  step s p := Function.update s p.1 (xor (s p.1) p.2)
  out s := decide (∀ i, s i = false)

theorem eqOnePassAlg_runFrom_ofFn_aux {n : ℕ} :
    ∀ (l : List (Fin n)) (_hnodup : l.Nodup) (s x : Fin n → Bool) (i : Fin n),
      (eqOnePassAlg n).runFrom s (l.map fun j => (j, x j)) i =
        if i ∈ l then xor (s i) (x i) else s i
  | [], _, s, _, i => by simp [DetStreamAlg.runFrom]
  | a :: l, hnodup, s, x, i => by
    rw [List.nodup_cons] at hnodup
    simp only [List.map_cons, DetStreamAlg.runFrom_cons]
    rw [eqOnePassAlg_runFrom_ofFn_aux l hnodup.2 _ x i]
    by_cases hil : i ∈ l
    · have hia : i ≠ a := fun h => hnodup.1 (h ▸ hil)
      simp [eqOnePassAlg, hil, hia, Function.update_of_ne]
    · by_cases hia : i = a
      · subst hia
        simp [eqOnePassAlg, hil]
      · simp [eqOnePassAlg, hil, hia, Function.update_of_ne]

theorem eq_onePass_upper_bound (n : ℕ) :
    (eqOnePassAlg n).ComputesTwoParty 1
      (fun x => (List.finRange n).map fun i => (i, x i))
      (fun y => (List.finRange n).map fun i => (i, y i))
      (eqFunc n) ∧
    (eqOnePassAlg n).spaceBits = n := by
  constructor
  · intro x y
    rw [DetStreamAlg.runMultiPass_one, DetStreamAlg.runPass_append]
    have hstate : ∀ i : Fin n,
        (eqOnePassAlg n).runFrom ((eqOnePassAlg n).runPass
          ((List.finRange n).map fun j => (j, x j)))
          ((List.finRange n).map fun j => (j, y j)) i = xor (x i) (y i) := by
      intro i
      rw [eqOnePassAlg_runFrom_ofFn_aux (List.finRange n) (List.nodup_finRange n)]
      simp only [List.mem_finRange, ↓reduceIte]
      unfold DetStreamAlg.runPass
      rw [eqOnePassAlg_runFrom_ofFn_aux (List.finRange n) (List.nodup_finRange n)]
      simp [eqOnePassAlg]
    have hout : ∀ s : Fin n → Bool,
        (eqOnePassAlg n).out s = decide (∀ i, s i = false) := fun _ => rfl
    rw [hout, eqFunc, decide_eq_decide]
    constructor
    · intro h
      funext i
      have hi := h i
      rw [hstate i] at hi
      cases hx : x i <;> cases hy : y i <;> simp_all
    · intro h i
      rw [hstate i, h]
      cases y i <;> rfl
  · unfold DetStreamAlg.spaceBits
    simp [Nat.clog_pow 2 n (by decide)]

/-! ## Section 2: Exact Space Lower Bounds for Stream Statistics (`F_0`, `F_2`, `F_∞`) -/

/-- Frequency vector of a stream `w : List (Fin n)`: `freqVec w i` counts occurrences of `i`. -/
def freqVec {n : ℕ} (w : List (Fin n)) (i : Fin n) : ℕ :=
  w.count i

/-- `F_0(w)`: the number of distinct elements appearing in stream `w`. -/
def F0 {n : ℕ} (w : List (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin n => 0 < freqVec w i).card

/-- `F_2(w)`: the second frequency moment `∑ i, (freqVec w i) ^ 2`. -/
def F2 {n : ℕ} (w : List (Fin n)) : ℕ :=
  ∑ i : Fin n, (freqVec w i) ^ 2

/-- `F_4(w)`: the fourth frequency moment `∑ i, (freqVec w i) ^ 4`. -/
def F4 {n : ℕ} (w : List (Fin n)) : ℕ :=
  ∑ i : Fin n, (freqVec w i) ^ 4

/-- `F_∞(w)`: the maximum frequency `max_i freqVec w i` (equal to `0` on the empty stream). -/
def Finfty {n : ℕ} (w : List (Fin n)) : ℕ :=
  Finset.univ.sup (freqVec w)

theorem freqVec_nil {n : ℕ} (i : Fin n) : freqVec ([] : List (Fin n)) i = 0 := rfl

theorem freqVec_append {n : ℕ} (w₁ w₂ : List (Fin n)) (i : Fin n) :
    freqVec (w₁ ++ w₂) i = freqVec w₁ i + freqVec w₂ i :=
  List.count_append

theorem freqVec_singleton {n : ℕ} (a i : Fin n) :
    freqVec [a] i = if i = a then 1 else 0 := by
  unfold freqVec
  by_cases h : i = a
  · subst h; simp
  · simp only [h, ↓reduceIte]
    exact List.count_eq_zero.mpr (by simpa using h)

/-- Canonical duplicate-free stream listing the elements of a subset `A ⊆ Fin n`. -/
def streamOfFinset {n : ℕ} (A : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (i ∈ A))

theorem streamOfFinset_nodup {n : ℕ} (A : Finset (Fin n)) :
    (streamOfFinset A).Nodup :=
  (List.nodup_finRange n).filter _

theorem mem_streamOfFinset {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    i ∈ streamOfFinset A ↔ i ∈ A := by
  simp [streamOfFinset]

theorem freqVec_streamOfFinset {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    freqVec (streamOfFinset A) i = if i ∈ A then 1 else 0 := by
  unfold freqVec
  simp only [List.Nodup.count (streamOfFinset_nodup A), mem_streamOfFinset]

theorem F0_streamOfFinset {n : ℕ} (A : Finset (Fin n)) :
    F0 (streamOfFinset A) = A.card := by
  unfold F0
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, freqVec_streamOfFinset]
  by_cases hi : i ∈ A <;> simp [hi]

theorem F0_streamOfFinset_append_singleton {n : ℕ} (A : Finset (Fin n)) (j : Fin n) :
    F0 (streamOfFinset A ++ [j]) = if j ∈ A then A.card else A.card + 1 := by
  unfold F0
  have hfilt : (Finset.univ.filter fun i : Fin n => 0 < freqVec (streamOfFinset A ++ [j]) i) =
      insert j A := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      freqVec_append, freqVec_streamOfFinset, freqVec_singleton]
    by_cases hij : i = j <;> by_cases hiA : i ∈ A <;> simp [hij, hiA]
  rw [hfilt]
  by_cases hj : j ∈ A
  · simp [hj, Finset.insert_eq_of_mem hj]
  · simp [hj, Finset.card_insert_of_notMem hj]

theorem streamOfFinset_length_le {n : ℕ} (A : Finset (Fin n)) :
    (streamOfFinset A).length ≤ n := by
  unfold streamOfFinset
  calc ((List.finRange n).filter (fun i => decide (i ∈ A))).length
      ≤ (List.finRange n).length := List.length_filter_le _ _
    _ = n := List.length_finRange

/-- Constructive 1-pass deterministic streaming algorithm computing exact `F_0` over `Fin n` in
`2 ^ n` states (`spaceBits = n`), witnessing tightness and non-vacuity of
`exact_F0_space_lower_bound`. -/
def exactF0Alg (n : ℕ) : DetStreamAlg (Fin n) (Finset (Fin n)) ℕ where
  init := ∅
  step s x := insert x s
  out s := s.card

theorem exactF0Alg_runFrom {n : ℕ} (s : Finset (Fin n)) (w : List (Fin n)) :
    (exactF0Alg n).runFrom s w = s ∪ w.toFinset := by
  induction w generalizing s with
  | nil => simp [DetStreamAlg.runFrom]
  | cons a t ih =>
    change (exactF0Alg n).runFrom (insert a s) t = s ∪ (a :: t).toFinset
    rw [ih]
    ext i
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
    tauto

theorem exactF0Alg_correct (n : ℕ) :
    (∀ w : List (Fin n), (exactF0Alg n).out ((exactF0Alg n).runPass w) = F0 w) ∧
    (exactF0Alg n).spaceBits = n := by
  constructor
  · intro w
    have hrun : (exactF0Alg n).runPass w = w.toFinset := by
      unfold DetStreamAlg.runPass
      rw [exactF0Alg_runFrom]
      simp [exactF0Alg]
    rw [hrun]
    have hset : w.toFinset = Finset.univ.filter (fun i : Fin n => 0 < freqVec w i) := by
      ext i
      simp [freqVec, List.count_pos_iff]
    change w.toFinset.card = (Finset.univ.filter (fun i : Fin n => 0 < freqVec w i)).card
    rw [hset]
  · unfold DetStreamAlg.spaceBits
    rw [Fintype.card_finset, Fintype.card_fin, Nat.clog_pow _ _ (by decide)]

/-- Constructive 1-pass finite-state frequency-table algorithm for streams over `Fin n` of length
at most `m`, saturating counts at `m` (`|S| = (m + 1) ^ n`). Witnesses non-vacuity of the
bounded-length exact `F_∞` and `F_2` space lower bounds. -/
def exactBoundedFreqAlg (n m : ℕ) (f : (Fin n → ℕ) → ℕ) :
    DetStreamAlg (Fin n) (Fin n → Fin (m + 1)) ℕ where
  init _ := ⟨0, Nat.succ_pos m⟩
  step s x := Function.update s x ⟨min m ((s x).val + 1), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  out s := f (fun i => (s i).val)

theorem exactBoundedFreqAlg_runFrom {n m : ℕ} (f : (Fin n → ℕ) → ℕ)
    (s : Fin n → Fin (m + 1)) (w : List (Fin n)) (i : Fin n) :
    ((exactBoundedFreqAlg n m f).runFrom s w i).val = min m ((s i).val + w.count i) := by
  induction w generalizing s with
  | nil =>
    simp only [DetStreamAlg.runFrom, List.foldl_nil, List.count_nil, add_zero]
    exact (Nat.min_eq_right (Nat.le_of_lt_succ (s i).isLt)).symm
  | cons a t ih =>
    change ((exactBoundedFreqAlg n m f).runFrom ((exactBoundedFreqAlg n m f).step s a) t i).val = _
    rw [ih]
    by_cases hia : i = a
    · subst hia
      simp only [exactBoundedFreqAlg, Function.update_self, List.count_cons_self]
      omega
    · simp only [exactBoundedFreqAlg, Function.update_of_ne hia, List.count_cons_of_ne (Ne.symm hia)]

theorem exactBoundedFreqAlg_runPass {n m : ℕ} (f : (Fin n → ℕ) → ℕ)
    (w : List (Fin n)) (hw : w.length ≤ m) (i : Fin n) :
    ((exactBoundedFreqAlg n m f).runPass w i).val = freqVec w i := by
  unfold DetStreamAlg.runPass
  rw [exactBoundedFreqAlg_runFrom]
  simp only [exactBoundedFreqAlg, zero_add]
  have hle : w.count i ≤ m := (List.count_le_length).trans hw
  exact Nat.min_eq_right hle

/-- **Exact `F_0` 1-Pass Space Lower Bound**:
Any 1-pass deterministic streaming algorithm computing the exact distinct count `F_0` on streams
over `Fin n` requires at least `2 ^ n` states (`spaceBits ≥ n`). -/
theorem exact_F0_space_lower_bound {n : ℕ} {S : Type*} [Fintype S]
    (alg : DetStreamAlg (Fin n) S ℕ)
    (hcomp : ∀ w : List (Fin n), alg.out (alg.runPass w) = F0 w) :
    2 ^ n ≤ Fintype.card S ∧ n ≤ alg.spaceBits := by
  have hinj : Function.Injective (fun A : Finset (Fin n) => alg.runPass (streamOfFinset A)) := by
    intro A B hAB
    dsimp only at hAB
    have hcard : A.card = B.card := by
      rw [← F0_streamOfFinset A, ← F0_streamOfFinset B, ← hcomp, ← hcomp, hAB]
    ext j
    have hstep : F0 (streamOfFinset A ++ [j]) = F0 (streamOfFinset B ++ [j]) := by
      rw [← hcomp, ← hcomp, DetStreamAlg.runPass_append, DetStreamAlg.runPass_append, hAB]
    rw [F0_streamOfFinset_append_singleton, F0_streamOfFinset_append_singleton, hcard] at hstep
    by_cases hjA : j ∈ A <;> by_cases hjB : j ∈ B <;> simp_all
  have hcardS : 2 ^ n ≤ Fintype.card S := by
    have h := Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_finset] using h
  refine ⟨hcardS, ?_⟩
  unfold DetStreamAlg.spaceBits
  have hmono := Nat.clog_mono_right 2 hcardS
  rwa [Nat.clog_pow _ _ (by decide)] at hmono

theorem Finfty_streamOfFinset_append_singleton {n : ℕ} (A : Finset (Fin n)) (j : Fin n) :
    Finfty (streamOfFinset A ++ [j]) = if j ∈ A then 2 else 1 := by
  unfold Finfty
  by_cases hj : j ∈ A
  · simp only [hj, ↓reduceIte]
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      rw [freqVec_append, freqVec_streamOfFinset, freqVec_singleton]
      split_ifs <;> omega
    · calc 2 = freqVec (streamOfFinset A ++ [j]) j := by
              rw [freqVec_append, freqVec_streamOfFinset, freqVec_singleton]
              simp [hj]
        _ ≤ Finset.univ.sup (freqVec (streamOfFinset A ++ [j])) :=
              Finset.le_sup (f := freqVec (streamOfFinset A ++ [j])) (Finset.mem_univ j)
  · simp only [hj, ↓reduceIte]
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      rw [freqVec_append, freqVec_streamOfFinset, freqVec_singleton]
      by_cases hij : i = j
      · subst hij; simp [hj]
      · split_ifs <;> omega
    · calc 1 = freqVec (streamOfFinset A ++ [j]) j := by
              rw [freqVec_append, freqVec_streamOfFinset, freqVec_singleton]
              simp [hj]
        _ ≤ Finset.univ.sup (freqVec (streamOfFinset A ++ [j])) :=
              Finset.le_sup (f := freqVec (streamOfFinset A ++ [j])) (Finset.mem_univ j)

/-- **Exact `F_∞` 1-Pass Space Lower Bound**:
Any 1-pass finite-state deterministic streaming algorithm computing the exact maximum frequency
`F_∞` on all streams over `Fin n` of length at most `m` (with `n + 1 ≤ m`) requires at least
`2 ^ n` states (`spaceBits ≥ n`). Non-vacuously satisfied by `exactBoundedFreqAlg`. -/
theorem exact_Finfty_space_lower_bound {n m : ℕ} (hm : n + 1 ≤ m) {S : Type*} [Fintype S]
    (alg : DetStreamAlg (Fin n) S ℕ)
    (hcomp : ∀ w : List (Fin n), w.length ≤ m → alg.out (alg.runPass w) = Finfty w) :
    2 ^ n ≤ Fintype.card S ∧ n ≤ alg.spaceBits := by
  have hinj : Function.Injective (fun A : Finset (Fin n) => alg.runPass (streamOfFinset A)) := by
    intro A B hAB
    dsimp only at hAB
    ext j
    have hlenA : (streamOfFinset A ++ [j]).length ≤ m := by
      have := streamOfFinset_length_le A
      simp only [List.length_append, List.length_singleton]
      omega
    have hlenB : (streamOfFinset B ++ [j]).length ≤ m := by
      have := streamOfFinset_length_le B
      simp only [List.length_append, List.length_singleton]
      omega
    have hstep : Finfty (streamOfFinset A ++ [j]) = Finfty (streamOfFinset B ++ [j]) := by
      rw [← hcomp _ hlenA, ← hcomp _ hlenB, DetStreamAlg.runPass_append,
        DetStreamAlg.runPass_append, hAB]
    rw [Finfty_streamOfFinset_append_singleton, Finfty_streamOfFinset_append_singleton] at hstep
    by_cases hjA : j ∈ A <;> by_cases hjB : j ∈ B <;> simp_all
  have hcardS : 2 ^ n ≤ Fintype.card S := by
    have h := Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_finset] using h
  refine ⟨hcardS, ?_⟩
  unfold DetStreamAlg.spaceBits
  have hmono := Nat.clog_mono_right 2 hcardS
  rwa [Nat.clog_pow _ _ (by decide)] at hmono

theorem F2_streamOfFinset {n : ℕ} (A : Finset (Fin n)) :
    F2 (streamOfFinset A) = A.card := by
  unfold F2
  have h : ∀ i : Fin n, (freqVec (streamOfFinset A) i) ^ 2 = if i ∈ A then 1 else 0 := by
    intro i
    rw [freqVec_streamOfFinset]
    split_ifs <;> norm_num
  simp_rw [h]
  simp

theorem F2_streamOfFinset_append_singleton {n : ℕ} (A : Finset (Fin n)) (j : Fin n) :
    F2 (streamOfFinset A ++ [j]) = if j ∈ A then A.card + 3 else A.card + 1 := by
  unfold F2
  have h : ∀ i : Fin n, (freqVec (streamOfFinset A ++ [j]) i) ^ 2 =
      (if i ∈ A then 1 else 0) + (if i = j then (if j ∈ A then 3 else 1) else 0) := by
    intro i
    rw [freqVec_append, freqVec_streamOfFinset, freqVec_singleton]
    by_cases hij : i = j
    · subst hij
      by_cases hjA : i ∈ A <;> simp [hjA]
    · by_cases hiA : i ∈ A <;> simp [hij, hiA]
  simp_rw [h, Finset.sum_add_distrib]
  simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs <;> rfl

/-- **Exact `F_2` 1-Pass Space Lower Bound**:
Any 1-pass finite-state deterministic streaming algorithm computing the exact second frequency
moment `F_2` on all streams over `Fin n` of length at most `m` (with `n + 1 ≤ m`) requires at least
`2 ^ n` states (`spaceBits ≥ n`), motivating the randomized Alon–Matias–Szegedy sketch in Section 3.
Non-vacuously satisfied by `exactBoundedFreqAlg`. -/
theorem exact_F2_space_lower_bound {n m : ℕ} (hm : n + 1 ≤ m) {S : Type*} [Fintype S]
    (alg : DetStreamAlg (Fin n) S ℕ)
    (hcomp : ∀ w : List (Fin n), w.length ≤ m → alg.out (alg.runPass w) = F2 w) :
    2 ^ n ≤ Fintype.card S ∧ n ≤ alg.spaceBits := by
  have hinj : Function.Injective (fun A : Finset (Fin n) => alg.runPass (streamOfFinset A)) := by
    intro A B hAB
    dsimp only at hAB
    have hlenA0 : (streamOfFinset A).length ≤ m := (streamOfFinset_length_le A).trans (by omega)
    have hlenB0 : (streamOfFinset B).length ≤ m := (streamOfFinset_length_le B).trans (by omega)
    have hcard : A.card = B.card := by
      rw [← F2_streamOfFinset A, ← F2_streamOfFinset B, ← hcomp _ hlenA0, ← hcomp _ hlenB0, hAB]
    ext j
    have hlenA : (streamOfFinset A ++ [j]).length ≤ m := by
      have := streamOfFinset_length_le A
      simp only [List.length_append, List.length_singleton]
      omega
    have hlenB : (streamOfFinset B ++ [j]).length ≤ m := by
      have := streamOfFinset_length_le B
      simp only [List.length_append, List.length_singleton]
      omega
    have hstep : F2 (streamOfFinset A ++ [j]) = F2 (streamOfFinset B ++ [j]) := by
      rw [← hcomp _ hlenA, ← hcomp _ hlenB, DetStreamAlg.runPass_append,
        DetStreamAlg.runPass_append, hAB]
    rw [F2_streamOfFinset_append_singleton, F2_streamOfFinset_append_singleton, hcard] at hstep
    by_cases hjA : j ∈ A <;> by_cases hjB : j ∈ B <;> simp_all
  have hcardS : 2 ^ n ≤ Fintype.card S := by
    have h := Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_finset] using h
  refine ⟨hcardS, ?_⟩
  unfold DetStreamAlg.spaceBits
  have hmono := Nat.clog_mono_right 2 hcardS
  rwa [Nat.clog_pow _ _ (by decide)] at hmono

/-! ## Section 3: Alon–Matias–Szegedy (1999) Tug-of-War `F_2` Sketch -/

/-- Exact rational expectation of a function `X : Ω → ℚ` under the uniform distribution on a
finite type `Ω`. -/
def finExpect {Ω : Type*} [Fintype Ω] (X : Ω → ℚ) : ℚ :=
  (∑ ω : Ω, X ω) / (Fintype.card Ω : ℚ)

/-- Exact rational variance of `X : Ω → ℚ` under the uniform distribution on `Ω`. -/
def finVar {Ω : Type*} [Fintype Ω] (X : Ω → ℚ) : ℚ :=
  finExpect (fun ω => (X ω - finExpect X) ^ 2)

/-- Exact rational probability of a decidable event `P` under the uniform distribution on `Ω`. -/
def finProb {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] : ℚ :=
  ((Finset.univ.filter P).card : ℚ) / (Fintype.card Ω : ℚ)

theorem finExpect_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℚ) :
    finExpect (fun _ : Ω => c) = c := by
  unfold finExpect
  have hpos : (Fintype.card Ω : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ c hpos]

theorem finVar_eq_second_moment_sub_sq {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ℚ) :
    finVar X = finExpect (fun ω => (X ω) ^ 2) - (finExpect X) ^ 2 := by
  unfold finVar finExpect
  set μ : ℚ := (∑ ω : Ω, X ω) / (Fintype.card Ω : ℚ)
  have hN : (Fintype.card Ω : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsumX : ∑ ω : Ω, X ω = (Fintype.card Ω : ℚ) * μ := by
    simp only [μ]
    field_simp [hN]
  have hexp : ∑ ω : Ω, (X ω - μ) ^ 2 =
      (∑ ω : Ω, (X ω) ^ 2) - 2 * μ * (∑ ω : Ω, X ω) + (Fintype.card Ω : ℚ) * μ ^ 2 := by
    calc ∑ ω : Ω, (X ω - μ) ^ 2
        = ∑ ω : Ω, ((X ω) ^ 2 - 2 * μ * X ω + μ ^ 2) := by
          apply Finset.sum_congr rfl; intro ω _; ring
      _ = (∑ ω : Ω, (X ω) ^ 2) - (∑ ω : Ω, 2 * μ * X ω) + ∑ _ω : Ω, μ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ ω : Ω, (X ω) ^ 2) - 2 * μ * (∑ ω : Ω, X ω) + (Fintype.card Ω : ℚ) * μ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hexp, hsumX]
  field_simp [hN]
  ring

/-- **Finite Rational Chebyshev Inequality**:
For any `Z : Ω → ℚ` on a finite nonempty probability space and any `a > 0`,
`Pr[|Z - 𝔼[Z]| ≥ a] ≤ Var[Z] / a ^ 2`. -/
theorem finChebyshev {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Z : Ω → ℚ) {a : ℚ} (ha : 0 < a) :
    finProb (fun ω => a ≤ |Z ω - finExpect Z|) ≤ finVar Z / a ^ 2 := by
  unfold finProb finVar finExpect
  set μ : ℚ := (∑ ω : Ω, Z ω) / (Fintype.card Ω : ℚ)
  set S := Finset.univ.filter (fun ω : Ω => a ≤ |Z ω - μ|)
  have hN : (0 : ℚ) < (Fintype.card Ω : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hstep1 : (S.card : ℚ) * a ^ 2 ≤ ∑ ω ∈ S, (Z ω - μ) ^ 2 := by
    calc (S.card : ℚ) * a ^ 2
        = ∑ _ω ∈ S, a ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ S, (Z ω - μ) ^ 2 := by
          apply Finset.sum_le_sum
          intro ω hω
          have hle : a ≤ |Z ω - μ| := (Finset.mem_filter.mp hω).2
          have hsq : a ^ 2 ≤ |Z ω - μ| ^ 2 := by nlinarith
          rwa [sq_abs] at hsq
  have hstep2 : ∑ ω ∈ S, (Z ω - μ) ^ 2 ≤ ∑ ω : Ω, (Z ω - μ) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun ω => sq_nonneg _)
  have hcomb : (S.card : ℚ) * a ^ 2 ≤ ∑ ω : Ω, (Z ω - μ) ^ 2 := hstep1.trans hstep2
  rw [div_div]
  rw [div_le_div_iff₀ hN (mul_pos hN ha2)]
  nlinarith

/-- Strict-inequality variant of finite Chebyshev inequality. -/
theorem finChebyshev_strict {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Z : Ω → ℚ) {a : ℚ}
    (ha : 0 < a) :
    finProb (fun ω => a < |Z ω - finExpect Z|) ≤ finVar Z / a ^ 2 := by
  refine le_trans ?_ (finChebyshev Z ha)
  unfold finProb
  have hN : (0 : ℚ) < (Fintype.card Ω : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  gcongr
  exact le_of_lt

/-! ### 4-Wise Independent Uniform `{-1, +1}` Sign Families -/

/-- A 4-wise independent family of uniform `{-1, +1}` sign vectors `h : Ω → Fin n → ℤ` over a
finite nonempty sample space `Ω`. -/
structure FourWiseIndepSignFamily (Ω : Type*) [Fintype Ω] [Nonempty Ω] (n : ℕ) where
  h : Ω → Fin n → ℤ
  is_sign : ∀ ω i, h ω i = 1 ∨ h ω i = -1
  sum_one : ∀ i, ∑ ω : Ω, h ω i = 0
  sum_two : ∀ i j, i ≠ j → ∑ ω : Ω, h ω i * h ω j = 0
  sum_three : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∑ ω : Ω, h ω i * h ω j * h ω k = 0
  sum_four : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ∑ ω : Ω, h ω i * h ω j * h ω k * h ω l = 0

namespace FourWiseIndepSignFamily

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}

theorem h_mul_self (F : FourWiseIndepSignFamily Ω n) (ω : Ω) (i : Fin n) :
    F.h ω i * F.h ω i = 1 := by
  rcases F.is_sign ω i with h1 | h2
  · simp [h1]
  · simp [h2]

theorem h_sq (F : FourWiseIndepSignFamily Ω n) (ω : Ω) (i : Fin n) :
    (F.h ω i) ^ 2 = 1 := by
  rw [sq]
  exact F.h_mul_self ω i

theorem sum_two_eq (F : FourWiseIndepSignFamily Ω n) (i j : Fin n) :
    ∑ ω : Ω, F.h ω i * F.h ω j = if i = j then (Fintype.card Ω : ℤ) else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    simp_rw [F.h_mul_self]
    simp
  · simp only [hij, ↓reduceIte]
    exact F.sum_two i j hij

/-- Every 3-fold product of a 4-wise independent uniform sign family sums to `0` (even when
indices coincide, because 3 is odd). -/
theorem sum_three_eq_zero (F : FourWiseIndepSignFamily Ω n) (i j k : Fin n) :
    ∑ ω : Ω, F.h ω i * F.h ω j * F.h ω k = 0 := by
  by_cases hij : i = j
  · subst hij
    have : ∀ ω : Ω, F.h ω i * F.h ω i * F.h ω k = F.h ω k := fun ω => by
      rw [F.h_mul_self, one_mul]
    simp_rw [this]
    exact F.sum_one k
  · by_cases hjk : j = k
    · subst hjk
      have : ∀ ω : Ω, F.h ω i * F.h ω j * F.h ω j = F.h ω i := fun ω => by
        rw [mul_assoc, F.h_mul_self, mul_one]
      simp_rw [this]
      exact F.sum_one i
    · by_cases hik : i = k
      · subst hik
        have : ∀ ω : Ω, F.h ω i * F.h ω j * F.h ω i = F.h ω j := fun ω => by
          rw [mul_right_comm, F.h_mul_self, one_mul]
        simp_rw [this]
        exact F.sum_one j
      · exact F.sum_three i j k hij hjk hik

/-- Exact 4-fold product sum: equals `|Ω|` when the four indices pair up and `0` otherwise. -/
theorem sum_four_eq (F : FourWiseIndepSignFamily Ω n) (i j k l : Fin n) :
    ∑ ω : Ω, F.h ω i * F.h ω j * F.h ω k * F.h ω l =
      if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)
      then (Fintype.card Ω : ℤ) else 0 := by
  by_cases hij : i = j
  · subst hij
    have hsimp : ∀ ω : Ω, F.h ω i * F.h ω i * F.h ω k * F.h ω l = F.h ω k * F.h ω l := fun ω => by
      rw [F.h_mul_self, one_mul]
    simp_rw [hsimp]
    rw [F.sum_two_eq k l]
    by_cases hkl : k = l
    · simp [hkl]
    · simp only [hkl, ↓reduceIte, true_and, false_or]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hkl
      · rfl
  · by_cases hik : i = k
    · subst hik
      have hsimp : ∀ ω : Ω, F.h ω i * F.h ω j * F.h ω i * F.h ω l = F.h ω j * F.h ω l := fun ω => by
        calc F.h ω i * F.h ω j * F.h ω i * F.h ω l
            = (F.h ω i * F.h ω i) * (F.h ω j * F.h ω l) := by ring
          _ = F.h ω j * F.h ω l := by rw [F.h_mul_self, one_mul]
      simp_rw [hsimp]
      rw [F.sum_two_eq j l]
      by_cases hjl : j = l
      · simp [hjl]
      · simp only [hjl, ↓reduceIte, hij, false_and, true_and, false_or]
        split_ifs with h
        · exact absurd h.2 (Ne.symm hij)
        · rfl
    · by_cases hil : i = l
      · subst hil
        have hsimp : ∀ ω : Ω, F.h ω i * F.h ω j * F.h ω k * F.h ω i = F.h ω j * F.h ω k :=
          fun ω => by
            calc F.h ω i * F.h ω j * F.h ω k * F.h ω i
                = (F.h ω i * F.h ω i) * (F.h ω j * F.h ω k) := by ring
              _ = F.h ω j * F.h ω k := by rw [F.h_mul_self, one_mul]
        simp_rw [hsimp]
        rw [F.sum_two_eq j k]
        by_cases hjk : j = k
        · simp [hjk]
        · simp [hij, hik, hjk]
      · simp only [hij, hik, hil, false_and, or_self, ↓reduceIte]
        by_cases hjk : j = k
        · subst hjk
          have hsimp : ∀ ω : Ω, F.h ω i * F.h ω j * F.h ω j * F.h ω l = F.h ω i * F.h ω l :=
            fun ω => by
              calc F.h ω i * F.h ω j * F.h ω j * F.h ω l
                  = (F.h ω j * F.h ω j) * (F.h ω i * F.h ω l) := by ring
                _ = F.h ω i * F.h ω l := by rw [F.h_mul_self, one_mul]
          simp_rw [hsimp]
          exact F.sum_two i l hil
        · by_cases hjl : j = l
          · subst hjl
            have hsimp : ∀ ω : Ω, F.h ω i * F.h ω j * F.h ω k * F.h ω j = F.h ω i * F.h ω k :=
              fun ω => by
                calc F.h ω i * F.h ω j * F.h ω k * F.h ω j
                    = (F.h ω j * F.h ω j) * (F.h ω i * F.h ω k) := by ring
                  _ = F.h ω i * F.h ω k := by rw [F.h_mul_self, one_mul]
            simp_rw [hsimp]
            exact F.sum_two i k hik
          · by_cases hkl : k = l
            · subst hkl
              have hsimp : ∀ ω : Ω, F.h ω i * F.h ω j * F.h ω k * F.h ω k = F.h ω i * F.h ω j :=
                fun ω => by
                  calc F.h ω i * F.h ω j * F.h ω k * F.h ω k
                      = (F.h ω k * F.h ω k) * (F.h ω i * F.h ω j) := by ring
                    _ = F.h ω i * F.h ω j := by rw [F.h_mul_self, one_mul]
              simp_rw [hsimp]
              exact F.sum_two i j hij
            · exact F.sum_four i j k l hij hik hil hjk hjl hkl

end FourWiseIndepSignFamily

/-! ### Constructive Existence of 4-Wise Independent Sign Families for All `n` -/

/-- Coordinate-flipping involution on `Fin n → Bool`. -/
def flipCoord {n : ℕ} (i₀ : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun ω := Function.update ω i₀ (!ω i₀)
  invFun ω := Function.update ω i₀ (!ω i₀)
  left_inv ω := by
    funext j
    by_cases h : j = i₀
    · subst h; simp
    · simp [Function.update_of_ne h]
  right_inv ω := by
    funext j
    by_cases h : j = i₀
    · subst h; simp
    · simp [Function.update_of_ne h]

/-- Sign function `ω ↦ (±1)` on the full hypercube `Fin n → Bool`. -/
def boolSign {n : ℕ} (ω : Fin n → Bool) (i : Fin n) : ℤ :=
  if ω i then 1 else -1

theorem boolSign_flipCoord_self {n : ℕ} (i₀ : Fin n) (ω : Fin n → Bool) :
    boolSign (flipCoord i₀ ω) i₀ = -boolSign ω i₀ := by
  simp only [boolSign, flipCoord, Equiv.coe_fn_mk, Function.update_self]
  cases ω i₀ <;> rfl

theorem boolSign_flipCoord_ne {n : ℕ} {i₀ j : Fin n} (h : j ≠ i₀) (ω : Fin n → Bool) :
    boolSign (flipCoord i₀ ω) j = boolSign ω j := by
  simp only [boolSign, flipCoord, Equiv.coe_fn_mk, Function.update_of_ne h]

theorem sum_eq_zero_of_neg_flip {n : ℕ} (i₀ : Fin n) (g : (Fin n → Bool) → ℤ)
    (hneg : ∀ ω, g (flipCoord i₀ ω) = -g ω) :
    ∑ ω : Fin n → Bool, g ω = 0 := by
  have h1 : ∑ ω : Fin n → Bool, g (flipCoord i₀ ω) = ∑ ω : Fin n → Bool, g ω :=
    Fintype.sum_equiv (flipCoord i₀) _ _ (fun _ => rfl)
  have h2 : ∑ ω : Fin n → Bool, g (flipCoord i₀ ω) = -(∑ ω : Fin n → Bool, g ω) := by
    simp_rw [hneg, Finset.sum_neg_distrib]
  omega

/-- Explicit constructive 4-wise independent sign family over the full hypercube `Fin n → Bool`. -/
def canonicalFourWiseIndep (n : ℕ) : FourWiseIndepSignFamily (Fin n → Bool) n where
  h := boolSign
  is_sign ω i := by
    unfold boolSign
    cases ω i <;> simp
  sum_one i :=
    sum_eq_zero_of_neg_flip i _ (fun ω => boolSign_flipCoord_self i ω)
  sum_two i j hij :=
    sum_eq_zero_of_neg_flip i _ (fun ω => by
      rw [boolSign_flipCoord_self, boolSign_flipCoord_ne (Ne.symm hij), neg_mul])
  sum_three i j k hij _ hik :=
    sum_eq_zero_of_neg_flip i _ (fun ω => by
      rw [boolSign_flipCoord_self, boolSign_flipCoord_ne (Ne.symm hij),
        boolSign_flipCoord_ne (Ne.symm hik)]
      ring)
  sum_four i j k l hij hik hil _ _ _ :=
    sum_eq_zero_of_neg_flip i _ (fun ω => by
      rw [boolSign_flipCoord_self, boolSign_flipCoord_ne (Ne.symm hij),
        boolSign_flipCoord_ne (Ne.symm hik), boolSign_flipCoord_ne (Ne.symm hil)]
      ring)

/-- **Constructive Existence**: A non-vacuous 4-wise independent uniform `{-1, +1}` sign family
exists for every dimension `n : ℕ`. -/
theorem fourWiseIndep_exists (n : ℕ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω),
      Nonempty (FourWiseIndepSignFamily Ω n) :=
  ⟨Fin n → Bool, inferInstance, inferInstance, ⟨canonicalFourWiseIndep n⟩⟩

/-! ### AMS Tug-of-War Sketch, Streaming Linearity, Exact Moments & Chebyshev Bound -/

/-- The Alon–Matias–Szegedy (1999) Tug-of-War linear sketch `Z(ω, w) = ∑ i, f_i * h(ω, i)`. -/
def amsSketch {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (F : FourWiseIndepSignFamily Ω n) (ω : Ω) (w : List (Fin n)) : ℤ :=
  ∑ i : Fin n, (freqVec w i : ℤ) * F.h ω i

/-- The AMS Tug-of-War `F_2` estimator `Z(ω, w)^2`. -/
def amsEst {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (F : FourWiseIndepSignFamily Ω n) (ω : Ω) (w : List (Fin n)) : ℤ :=
  (amsSketch F ω w) ^ 2

/-- Single-pass streaming algorithm maintaining a single Tug-of-War counter `Z`. -/
def amsDetAlg {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (F : FourWiseIndepSignFamily Ω n) (ω : Ω) : DetStreamAlg (Fin n) ℤ ℤ where
  init := 0
  step s x := s + F.h ω x
  out s := s ^ 2

theorem amsSketch_nil {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (F : FourWiseIndepSignFamily Ω n) (ω : Ω) :
    amsSketch F ω [] = 0 := by
  simp [amsSketch, freqVec_nil]

theorem amsSketch_append {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (F : FourWiseIndepSignFamily Ω n) (ω : Ω) (w₁ w₂ : List (Fin n)) :
    amsSketch F ω (w₁ ++ w₂) = amsSketch F ω w₁ + amsSketch F ω w₂ := by
  unfold amsSketch
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [freqVec_append, Nat.cast_add, add_mul]

theorem amsSketch_singleton {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (F : FourWiseIndepSignFamily Ω n) (ω : Ω) (x : Fin n) :
    amsSketch F ω [x] = F.h ω x := by
  unfold amsSketch
  rw [Finset.sum_eq_single x]
  · simp [freqVec_singleton]
  · intro i _ hix
    simp [freqVec_singleton, hix]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- **Linear 1-Pass Streaming Realization of the AMS Sketch**:
Adding `h(ω, x)` on each incoming item `x` computes `amsSketch F ω w` in 1 pass, and squaring the
final accumulator outputs `amsEst F ω w`. -/
theorem ams_sketch_streaming {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (F : FourWiseIndepSignFamily Ω n) (ω : Ω) (w : List (Fin n)) :
    (amsDetAlg F ω).runPass w = amsSketch F ω w ∧
      (amsDetAlg F ω).runMultiPass 1 w = amsEst F ω w := by
  have hpass : (amsDetAlg F ω).runPass w = amsSketch F ω w := by
    induction w using List.reverseRecOn with
    | nil =>
      simp [DetStreamAlg.runPass, DetStreamAlg.runFrom, amsDetAlg, amsSketch_nil]
    | append_singleton w x ih =>
      rw [DetStreamAlg.runPass_append, ih, amsSketch_append, amsSketch_singleton]
      rfl
  exact ⟨hpass, by rw [DetStreamAlg.runMultiPass_one, hpass]; rfl⟩

theorem ams_sum_est_eq {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (F : FourWiseIndepSignFamily Ω n) (w : List (Fin n)) :
    ∑ ω : Ω, amsEst F ω w = (Fintype.card Ω : ℤ) * (F2 w : ℤ) := by
  have hexp : ∀ ω : Ω, amsEst F ω w =
      ∑ i : Fin n, ∑ j : Fin n,
        (freqVec w i : ℤ) * (freqVec w j : ℤ) * (F.h ω i * F.h ω j) := by
    intro ω
    unfold amsEst amsSketch
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap :
      (∑ i : Fin n, ∑ ω : Ω, ∑ j : Fin n,
        (freqVec w i : ℤ) * (freqVec w j : ℤ) * (F.h ω i * F.h ω j)) =
      ∑ i : Fin n, ∑ j : Fin n,
        (freqVec w i : ℤ) * (freqVec w j : ℤ) * (∑ ω : Ω, F.h ω i * F.h ω j) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
  rw [hswap]
  simp_rw [F.sum_two_eq]
  have hdiag : ∀ i : Fin n,
      (∑ j : Fin n, (freqVec w i : ℤ) * (freqVec w j : ℤ) *
        (if i = j then (Fintype.card Ω : ℤ) else 0)) =
      (Fintype.card Ω : ℤ) * ((freqVec w i : ℤ) ^ 2) := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp_rw [hdiag, ← Finset.mul_sum]
  unfold F2
  push_cast
  rfl

/-- **Exact Unbiasedness of the AMS Tug-of-War Estimator** (Alon–Matias–Szegedy 1999):
`𝔼[Z^2] = F_2(w)`. -/
theorem ams_expectation_eq_F2 {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (F : FourWiseIndepSignFamily Ω n) (w : List (Fin n)) :
    finExpect (fun ω => (amsEst F ω w : ℚ)) = (F2 w : ℚ) := by
  unfold finExpect
  have hsum : (∑ ω : Ω, (amsEst F ω w : ℚ)) = (Fintype.card Ω : ℚ) * (F2 w : ℚ) := by
    have h := congrArg (Int.cast (R := ℚ)) (ams_sum_est_eq F w)
    push_cast at h
    exact h
  rw [hsum]
  have hN : (Fintype.card Ω : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_div_cancel_left₀ (F2 w : ℚ) hN

/-- Pointwise inclusion-exclusion identity for pairing indicators on 4 indices. -/
private theorem pairing_indicator_eq {n : ℕ} (i j k l : Fin n) :
    (if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (1 : ℤ) else 0) =
      (if i = j ∧ k = l then (1 : ℤ) else 0) +
      (if i = k ∧ j = l then (1 : ℤ) else 0) +
      (if i = l ∧ j = k then (1 : ℤ) else 0) -
      2 * (if i = j ∧ j = k ∧ k = l then (1 : ℤ) else 0) := by
  by_cases hij : i = j <;> by_cases hkl : k = l <;>
    by_cases hik : i = k <;> by_cases hjl : j = l <;>
    by_cases hil : i = l <;> by_cases hjk : j = k <;>
    simp_all

theorem ams_sum_est_sq_eq {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (F : FourWiseIndepSignFamily Ω n) (w : List (Fin n)) :
    ∑ ω : Ω, (amsEst F ω w) ^ 2 =
      (Fintype.card Ω : ℤ) * (3 * (F2 w : ℤ) ^ 2 - 2 * (F4 w : ℤ)) := by
  set f : Fin n → ℤ := fun i => (freqVec w i : ℤ)
  have hexp : ∀ ω : Ω, (amsEst F ω w) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (f i * f j * f k * f l) * (F.h ω i * F.h ω j * F.h ω k * F.h ω l) := by
    intro ω
    have hsq : (amsEst F ω w) ^ 2 =
        (∑ i : Fin n, f i * F.h ω i) * (∑ j : Fin n, f j * F.h ω j) *
        (∑ k : Fin n, f k * F.h ω k) * (∑ l : Fin n, f l * F.h ω l) := by
      unfold amsEst amsSketch; ring
    rw [hsq]
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    ring
  simp_rw [hexp]
  have hswap :
      (∑ ω : Ω, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (f i * f j * f k * f l) * (F.h ω i * F.h ω j * F.h ω k * F.h ω l)) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (f i * f j * f k * f l) * (∑ ω : Ω, F.h ω i * F.h ω j * F.h ω k * F.h ω l) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    rw [Finset.mul_sum]
  rw [hswap]
  simp_rw [F.sum_four_eq]
  have hpull : ∀ i j k l : Fin n,
      (f i * f j * f k * f l) *
        (if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)
          then (Fintype.card Ω : ℤ) else 0) =
      (Fintype.card Ω : ℤ) *
        ((f i * f j * f k * f l) *
          (if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (1 : ℤ) else 0)) := by
    intro i j k l; split_ifs <;> ring
  simp_rw [hpull, ← Finset.mul_sum]
  congr 1
  simp_rw [pairing_indicator_eq, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hF2 : ∑ i : Fin n, f i ^ 2 = (F2 w : ℤ) := by
    unfold F2; push_cast; rfl
  have hF4 : ∑ i : Fin n, f i ^ 4 = (F4 w : ℤ) := by
    unfold F4; push_cast; rfl
  have hA : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      f i * f j * f k * f l * if i = j ∧ k = l then (1 : ℤ) else 0) = (F2 w : ℤ) ^ 2 := by
    calc _ = ∑ i : Fin n, ∑ k : Fin n, f i ^ 2 * f k ^ 2 := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_eq_single i]
            · apply Finset.sum_congr rfl; intro k _
              rw [Finset.sum_eq_single k]
              · simp; ring
              · intro l _ hlk; simp [Ne.symm hlk]
              · intro hk; exact absurd (Finset.mem_univ k) hk
            · intro j _ hji
              apply Finset.sum_eq_zero; intro k _
              apply Finset.sum_eq_zero; intro l _
              simp [Ne.symm hji]
            · intro hi; exact absurd (Finset.mem_univ i) hi
      _ = (∑ i : Fin n, f i ^ 2) * (∑ k : Fin n, f k ^ 2) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (F2 w : ℤ) ^ 2 := by rw [hF2, sq]
  have hB : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      f i * f j * f k * f l * if i = k ∧ j = l then (1 : ℤ) else 0) = (F2 w : ℤ) ^ 2 := by
    calc _ = ∑ i : Fin n, ∑ j : Fin n, f i ^ 2 * f j ^ 2 := by
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single j]
              · simp; ring
              · intro l _ hlj; simp [Ne.symm hlj]
              · intro hj; exact absurd (Finset.mem_univ j) hj
            · intro k _ hki
              apply Finset.sum_eq_zero; intro l _
              simp [Ne.symm hki]
            · intro hi; exact absurd (Finset.mem_univ i) hi
      _ = (∑ i : Fin n, f i ^ 2) * (∑ j : Fin n, f j ^ 2) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (F2 w : ℤ) ^ 2 := by rw [hF2, sq]
  have hC : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      f i * f j * f k * f l * if i = l ∧ j = k then (1 : ℤ) else 0) = (F2 w : ℤ) ^ 2 := by
    calc _ = ∑ i : Fin n, ∑ j : Fin n, f i ^ 2 * f j ^ 2 := by
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.sum_eq_single j]
            · rw [Finset.sum_eq_single i]
              · simp; ring
              · intro l _ hli; simp [Ne.symm hli]
              · intro hi; exact absurd (Finset.mem_univ i) hi
            · intro k _ hkj
              apply Finset.sum_eq_zero; intro l _
              simp [Ne.symm hkj]
            · intro hj; exact absurd (Finset.mem_univ j) hj
      _ = (∑ i : Fin n, f i ^ 2) * (∑ j : Fin n, f j ^ 2) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (F2 w : ℤ) ^ 2 := by rw [hF2, sq]
  have hD : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      f i * f j * f k * f l * (2 * if i = j ∧ j = k ∧ k = l then (1 : ℤ) else 0)) =
      2 * (F4 w : ℤ) := by
    calc _ = ∑ i : Fin n, 2 * f i ^ 4 := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single i]
              · rw [Finset.sum_eq_single i]
                · simp; ring
                · intro l _ hli; simp [Ne.symm hli]
                · intro hi; exact absurd (Finset.mem_univ i) hi
              · intro k _ hki
                apply Finset.sum_eq_zero; intro l _
                simp [Ne.symm hki]
              · intro hi; exact absurd (Finset.mem_univ i) hi
            · intro j _ hji
              apply Finset.sum_eq_zero; intro k _
              apply Finset.sum_eq_zero; intro l _
              simp [Ne.symm hji]
            · intro hi; exact absurd (Finset.mem_univ i) hi
      _ = 2 * ∑ i : Fin n, f i ^ 4 := by rw [← Finset.mul_sum]
      _ = 2 * (F4 w : ℤ) := by rw [hF4]
  rw [hA, hB, hC, hD]
  ring

/-- **Exact Second Moment of the AMS Estimator** (fourth moment of `Z`):
`𝔼[Z^4] = 3 F_2(w)^2 - 2 F_4(w)`. -/
theorem ams_second_moment_eq {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (F : FourWiseIndepSignFamily Ω n) (w : List (Fin n)) :
    finExpect (fun ω => (amsEst F ω w : ℚ) ^ 2) =
      3 * (F2 w : ℚ) ^ 2 - 2 * (F4 w : ℚ) := by
  unfold finExpect
  have hsum : (∑ ω : Ω, (amsEst F ω w : ℚ) ^ 2) =
      (Fintype.card Ω : ℚ) * (3 * (F2 w : ℚ) ^ 2 - 2 * (F4 w : ℚ)) := by
    have h := congrArg (Int.cast (R := ℚ)) (ams_sum_est_sq_eq F w)
    push_cast at h
    exact h
  rw [hsum]
  have hN : (Fintype.card Ω : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_div_cancel_left₀ _ hN

/-- **Exact Variance of the AMS Estimator**:
`Var[Z^2] = 2 (F_2(w)^2 - F_4(w))`. -/
theorem ams_variance_eq {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (F : FourWiseIndepSignFamily Ω n) (w : List (Fin n)) :
    finVar (fun ω => (amsEst F ω w : ℚ)) = 2 * ((F2 w : ℚ) ^ 2 - (F4 w : ℚ)) := by
  rw [finVar_eq_second_moment_sub_sq, ams_second_moment_eq, ams_expectation_eq_F2]
  ring

/-- **AMS Variance Upper Bound** (Alon–Matias–Szegedy 1999):
`Var[Z^2] ≤ 2 F_2(w)^2`. -/
theorem ams_variance_le_two_F2_sq {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (F : FourWiseIndepSignFamily Ω n) (w : List (Fin n)) :
    finVar (fun ω => (amsEst F ω w : ℚ)) ≤ 2 * (F2 w : ℚ) ^ 2 := by
  rw [ams_variance_eq]
  have hF4 : (0 : ℚ) ≤ (F4 w : ℚ) := Nat.cast_nonneg _
  linarith

/-! ### Independent Averaging and Chebyshev Concentration for AMS -/

/-- Sample average of `t` independent copies of `X : Ω → ℚ` on `Fin t → Ω`. -/
def iidMean {Ω : Type*} (X : Ω → ℚ) (t : ℕ) (ωs : Fin t → Ω) : ℚ :=
  (∑ r : Fin t, X (ωs r)) / (t : ℚ)

/-- Average of `t` independent copies of the AMS Tug-of-War estimator. -/
def amsMeanEst {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (F : FourWiseIndepSignFamily Ω n) (t : ℕ) (ωs : Fin t → Ω) (w : List (Fin n)) : ℚ :=
  iidMean (fun ω => (amsEst F ω w : ℚ)) t ωs

private theorem sum_pi_eval_single {Ω : Type*} [Fintype Ω] {t : ℕ}
    (g : Ω → ℚ) (r : Fin t) :
    ∑ ωs : Fin t → Ω, g (ωs r) =
      (Fintype.card Ω : ℚ) ^ (t - 1) * (∑ a : Ω, g a) := by
  let e : (Fin t → Ω) ≃ Ω × (∀ j : {j : Fin t // j ≠ r}, Ω) := Equiv.piSplitAt r (fun _ => Ω)
  rw [Fintype.sum_equiv e (fun ωs => g (ωs r)) (fun p => g p.1) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  congr 1
  have hsub : Fintype.card { j : Fin t // j ≠ r } = t - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hcard : Fintype.card (∀ j : {j : Fin t // j ≠ r}, Ω) = Fintype.card Ω ^ (t - 1) := by
    rw [Fintype.card_fun, hsub]
  rw [hcard, Nat.cast_pow]

private theorem sum_pi_eval_pair_zero {Ω : Type*} [Fintype Ω] {t : ℕ}
    (g : Ω → ℚ) (hzero : ∑ a : Ω, g a = 0) {r s : Fin t} (hrs : r ≠ s) :
    ∑ ωs : Fin t → Ω, g (ωs r) * g (ωs s) = 0 := by
  let e : (Fin t → Ω) ≃ Ω × (∀ j : {j : Fin t // j ≠ r}, Ω) := Equiv.piSplitAt r (fun _ => Ω)
  have hfun : ∀ ωs : Fin t → Ω,
      g (ωs r) * g (ωs s) = g (e ωs).1 * g ((e ωs).2 ⟨s, hrs.symm⟩) := fun _ => rfl
  rw [Fintype.sum_equiv e _ (fun p => g p.1 * g (p.2 ⟨s, hrs.symm⟩)) hfun]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hzero, zero_mul]

theorem finExpect_iidMean {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℚ) {t : ℕ} (ht : 1 ≤ t) :
    finExpect (iidMean X t) = finExpect X := by
  unfold finExpect iidMean
  have htq : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN : (Fintype.card Ω : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [sum_pi_eval_single]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fintype.card_pi_const, Nat.cast_pow]
  have hpow : (Fintype.card Ω : ℚ) ^ t = (Fintype.card Ω : ℚ) ^ (t - 1) * (Fintype.card Ω : ℚ) := by
    rw [← pow_succ, Nat.sub_add_cancel ht]
  rw [hpow]
  field_simp [htq, hN]

theorem finVar_iidMean {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℚ) {t : ℕ} (ht : 1 ≤ t) :
    finVar (iidMean X t) = finVar X / (t : ℚ) := by
  unfold finVar
  rw [finExpect_iidMean X ht]
  set μ : ℚ := finExpect X
  set D : Ω → ℚ := fun a => X a - μ
  have hN : (Fintype.card Ω : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htq : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDzero : ∑ a : Ω, D a = 0 := by
    simp only [D, μ, finExpect, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp [hN]
    ring
  have hdiff : ∀ ωs : Fin t → Ω,
      (iidMean X t ωs - μ) ^ 2 =
        (∑ r : Fin t, ∑ s : Fin t, D (ωs r) * D (ωs s)) / (t : ℚ) ^ 2 := by
    intro ωs
    have h1 : iidMean X t ωs - μ = (∑ r : Fin t, D (ωs r)) / (t : ℚ) := by
      unfold iidMean
      simp only [D, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [htq]
    rw [h1, div_pow, sq, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.mul_sum]
  unfold finExpect
  simp_rw [hdiff]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hswap :
      (∑ r : Fin t, ∑ ωs : Fin t → Ω, ∑ s : Fin t, D (ωs r) * D (ωs s)) =
      ∑ r : Fin t, ∑ s : Fin t, ∑ ωs : Fin t → Ω, D (ωs r) * D (ωs s) := by
    apply Finset.sum_congr rfl; intro r _
    exact Finset.sum_comm
  rw [hswap]
  have hdiag : ∀ r : Fin t,
      (∑ s : Fin t, ∑ ωs : Fin t → Ω, D (ωs r) * D (ωs s)) =
      (Fintype.card Ω : ℚ) ^ (t - 1) * ∑ a : Ω, (D a) ^ 2 := by
    intro r
    rw [Finset.sum_eq_single r]
    · simp_rw [← sq]
      exact sum_pi_eval_single (fun a => (D a) ^ 2) r
    · intro s _ hsr
      exact sum_pi_eval_pair_zero D hDzero (Ne.symm hsr)
    · intro hr
      exact absurd (Finset.mem_univ r) hr
  simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fintype.card_pi_const, Nat.cast_pow]
  have hpow : (Fintype.card Ω : ℚ) ^ t = (Fintype.card Ω : ℚ) ^ (t - 1) * (Fintype.card Ω : ℚ) := by
    rw [← pow_succ, Nat.sub_add_cancel ht]
  rw [hpow]
  have hDsq : ∀ a : Ω, (D a) ^ 2 = (X a - μ) ^ 2 := fun _ => rfl
  simp_rw [hDsq]
  field_simp [htq, hN]

/-- **AMS Chebyshev Concentration Bound** (Alon–Matias–Szegedy 1999):
For the average `Y_t` of `t ≥ 1` independent copies of the AMS Tug-of-War estimator on any
non-empty stream `w` (so `F_2(w) > 0`) and any relative error `ε > 0`,
`Pr[|Y_t - F_2(w)| ≥ ε * F_2(w)] ≤ 2 / (t * ε ^ 2)`. -/
theorem ams_chebyshev_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n t : ℕ}
    (F : FourWiseIndepSignFamily Ω n) (ht : 1 ≤ t) (w : List (Fin n))
    (hw : 0 < F2 w) {ε : ℚ} (hε : 0 < ε) :
    finProb (fun ωs : Fin t → Ω => ε * (F2 w : ℚ) ≤ |amsMeanEst F t ωs w - (F2 w : ℚ)|) ≤
      2 / ((t : ℚ) * ε ^ 2) := by
  have hF2 : (0 : ℚ) < (F2 w : ℚ) := Nat.cast_pos.mpr hw
  have ha : 0 < ε * (F2 w : ℚ) := mul_pos hε hF2
  have hexp : finExpect (fun ωs => amsMeanEst F t ωs w) = (F2 w : ℚ) := by
    unfold amsMeanEst
    rw [finExpect_iidMean _ ht, ams_expectation_eq_F2]
  have hcheb := finChebyshev (fun ωs => amsMeanEst F t ωs w) ha
  rw [hexp] at hcheb
  refine hcheb.trans ?_
  unfold amsMeanEst
  rw [finVar_iidMean _ ht]
  have hvar := ams_variance_le_two_F2_sq F w
  have htq : (0 : ℚ) < (t : ℚ) := Nat.cast_pos.mpr (by omega)
  have hdiv : finVar (fun ω => (amsEst F ω w : ℚ)) / (t : ℚ) ≤
      (2 * (F2 w : ℚ) ^ 2) / (t : ℚ) := div_le_div_of_nonneg_right hvar (le_of_lt htq)
  have hdiv2 : (finVar (fun ω => (amsEst F ω w : ℚ)) / (t : ℚ)) / (ε * (F2 w : ℚ)) ^ 2 ≤
      ((2 * (F2 w : ℚ) ^ 2) / (t : ℚ)) / (ε * (F2 w : ℚ)) ^ 2 :=
    div_le_div_of_nonneg_right hdiv (sq_nonneg _)
  refine hdiv2.trans_eq ?_
  field_simp [ne_of_gt htq, ne_of_gt hε, ne_of_gt hF2]

/-- Strict-inequality AMS Chebyshev concentration bound, valid for every stream `w` (including the
empty stream). -/
theorem ams_chebyshev_bound_strict {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n t : ℕ}
    (F : FourWiseIndepSignFamily Ω n) (ht : 1 ≤ t) (w : List (Fin n))
    {ε : ℚ} (hε : 0 < ε) :
    finProb (fun ωs : Fin t → Ω => ε * (F2 w : ℚ) < |amsMeanEst F t ωs w - (F2 w : ℚ)|) ≤
      2 / ((t : ℚ) * ε ^ 2) := by
  by_cases hw : F2 w = 0
  · have hzero_freq : ∀ i : Fin n, freqVec w i = 0 := by
      intro i
      have hle : (freqVec w i) ^ 2 ≤ F2 w :=
        Finset.single_le_sum (f := fun j => (freqVec w j) ^ 2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [hw] at hle
      nlinarith
    have hzero_est : ∀ ω : Ω, amsEst F ω w = 0 := by
      intro ω
      unfold amsEst amsSketch
      simp [hzero_freq]
    have hzero_mean : ∀ ωs : Fin t → Ω, amsMeanEst F t ωs w = 0 := by
      intro ωs
      unfold amsMeanEst iidMean
      simp [hzero_est]
    have hprob : finProb (fun ωs : Fin t → Ω =>
        ε * (F2 w : ℚ) < |amsMeanEst F t ωs w - (F2 w : ℚ)|) = 0 := by
      unfold finProb
      simp [hw, hzero_mean]
    rw [hprob]
    positivity
  · have hlt : 0 < F2 w := Nat.pos_of_ne_zero hw
    refine le_trans ?_ (ams_chebyshev_bound F ht w hlt hε)
    unfold finProb
    have hN : (0 : ℚ) < (Fintype.card (Fin t → Ω) : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    gcongr
    exact le_of_lt

/-! ## Section 4: Boyer–Moore Majority & Misra–Gries Heavy Hitters -/

/-! ### Boyer–Moore Majority Algorithm (1981 / 1991) -/

/-- Single transition step of the Boyer–Moore majority algorithm maintaining `(cand, count)`. -/
def boyerMooreStep {α : Type*} [DecidableEq α] : Option α × ℕ → α → Option α × ℕ
  | (_, 0), x => (some x, 1)
  | (some c, k + 1), x => if x = c then (some c, k + 2) else (some c, k)
  | (none, _ + 1), x => (some x, 1)

/-- The Boyer–Moore majority algorithm packaged as a 1-pass `DetStreamAlg`. -/
def boyerMooreAlg (α : Type*) [DecidableEq α] : DetStreamAlg α (Option α × ℕ) (Option α) where
  init := (none, 0)
  step := boyerMooreStep
  out p := p.1

/-- Execute the 1-pass Boyer–Moore majority algorithm on stream `w`, returning the candidate. -/
def boyerMoore {α : Type*} [DecidableEq α] (w : List α) : Option α :=
  (boyerMooreAlg α).runMultiPass 1 w

/-- **Boyer–Moore Exact Loop Invariant**:
After scanning `w` into state `(cand, k)`:
- if `cand = some x`, then `2 * w.count x ≤ w.length + k`;
- if `cand ≠ some x`, then `2 * w.count x + k ≤ w.length`;
- and whenever `k > 0`, `cand.isSome`. -/
theorem boyerMoore_invariant {α : Type*} [DecidableEq α] (w : List α) :
    let st := (boyerMooreAlg α).runPass w
    (0 < st.2 → st.1.isSome = true) ∧
    ∀ x : α,
      (st.1 = some x → 2 * w.count x ≤ w.length + st.2) ∧
      (st.1 ≠ some x → 2 * w.count x + st.2 ≤ w.length) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [DetStreamAlg.runPass, DetStreamAlg.runFrom, boyerMooreAlg], ?_⟩
    intro x
    simp [DetStreamAlg.runPass, DetStreamAlg.runFrom, boyerMooreAlg]
  | append_singleton w y ih =>
    rcases ih with ⟨hsome, hinv⟩
    set st := (boyerMooreAlg α).runPass w with hst_def
    have hnext : (boyerMooreAlg α).runPass (w ++ [y]) = boyerMooreStep st y := by
      rw [DetStreamAlg.runPass_append, ← hst_def]
      rfl
    rw [hnext]
    rcases st with ⟨cand, k⟩
    cases k with
    | zero =>
      simp only [boyerMooreStep, Option.isSome_some, implies_true, true_and]
      intro x
      have hwx : 2 * w.count x ≤ w.length := by
        rcases hinv x with ⟨h1, h2⟩
        by_cases hcx : cand = some x
        · simpa using h1 hcx
        · simpa using h2 hcx
      rw [List.length_append, List.length_singleton, List.count_append]
      by_cases hxy : x = y
      · subst hxy
        simp only [List.count_singleton_self, true_implies, ne_eq, not_true_eq_false,
          IsEmpty.forall_iff, and_true]
        omega
      · have hcnt : [y].count x = 0 := List.count_eq_zero.mpr (by simpa using hxy)
        simp only [Option.some.injEq, hcnt, add_zero]
        refine ⟨fun h => absurd h.symm hxy, fun _ => by omega⟩
    | succ m =>
      cases cand with
      | none =>
        have : (none : Option α).isSome = true := hsome (Nat.succ_pos m)
        simp at this
      | some c =>
        simp only [boyerMooreStep]
        by_cases hyc : y = c
        · subst hyc
          simp only [↓reduceIte, Option.isSome_some, implies_true, true_and]
          intro x
          rw [List.length_append, List.length_singleton, List.count_append]
          rcases hinv x with ⟨h1, h2⟩
          by_cases hxy : x = y
          · subst hxy
            simp only [List.count_singleton_self, true_implies, ne_eq, not_true_eq_false,
              IsEmpty.forall_iff, and_true]
            have := h1 rfl
            omega
          · have hcnt : [y].count x = 0 := List.count_eq_zero.mpr (by simpa using hxy)
            simp only [Option.some.injEq, hcnt, add_zero]
            refine ⟨fun h => absurd h.symm hxy, fun _ => ?_⟩
            have := h2 (by simp [Ne.symm hxy])
            omega
        · simp only [hyc, ↓reduceIte, Option.isSome_some, implies_true, true_and]
          intro x
          rw [List.length_append, List.length_singleton, List.count_append]
          rcases hinv x with ⟨h1, h2⟩
          by_cases hxc : x = c
          · subst hxc
            have hcnt : [y].count x = 0 := List.count_eq_zero.mpr (by simpa [eq_comm] using hyc)
            simp only [hcnt, add_zero, true_implies, ne_eq, not_true_eq_false,
              IsEmpty.forall_iff, and_true]
            have := h1 rfl
            omega
          · simp only [Option.some.injEq]
            refine ⟨fun h => absurd h.symm hxc, fun _ => ?_⟩
            have := h2 (by simp [Ne.symm hxc])
            by_cases hxy : x = y
            · subst hxy
              simp only [List.count_singleton_self]
              omega
            · have hcnt : [y].count x = 0 := List.count_eq_zero.mpr (by simpa using hxy)
              rw [hcnt]
              omega

/-- **Boyer–Moore Majority Correctness**:
If `x` occurs strictly more than `w.length / 2` times in `w` (`2 * w.count x > w.length`), then
`boyerMoore w = some x`. -/
theorem boyerMoore_majority_correct {α : Type*} [DecidableEq α] (w : List α) (x : α)
    (hmaj : w.length < 2 * w.count x) :
    boyerMoore w = some x := by
  unfold boyerMoore
  rw [DetStreamAlg.runMultiPass_one]
  change ((boyerMooreAlg α).runPass w).1 = some x
  by_contra hne
  have hle := ((boyerMoore_invariant w).2 x).2 hne
  omega

/-! ### Misra–Gries Heavy Hitters Algorithm (1982) -/

/-- Estimated frequency of `x` in a Misra–Gries counter table `T : List (α × ℕ)`. -/
def mgLookup {α : Type*} [DecidableEq α] (T : List (α × ℕ)) (x : α) : ℕ :=
  match T.find? (fun p => decide (p.1 = x)) with
  | some p => p.2
  | none => 0

/-- Total count stored across all entries of a Misra–Gries table `T`. -/
def mgSumCounts {α : Type*} (T : List (α × ℕ)) : ℕ :=
  (T.map Prod.snd).sum

/-- Single 1-pass update step of the Misra–Gries `k`-counter algorithm. -/
def misraGriesStep {α : Type*} [DecidableEq α] (k : ℕ) (T : List (α × ℕ)) (x : α) :
    List (α × ℕ) :=
  if T.any (fun p => decide (p.1 = x)) then
    T.map (fun p => if p.1 = x then (p.1, p.2 + 1) else p)
  else if T.length < k then
    (x, 1) :: T
  else
    T.filterMap (fun p => if p.2 ≤ 1 then none else some (p.1, p.2 - 1))

/-- The Misra–Gries `k`-counter algorithm packaged as a 1-pass `DetStreamAlg`. -/
def misraGriesAlg (α : Type*) [DecidableEq α] (k : ℕ) :
    DetStreamAlg α (List (α × ℕ)) (List (α × ℕ)) where
  init := []
  step := misraGriesStep k
  out := id

/-- Execute the 1-pass Misra–Gries `k`-counter algorithm on stream `w`. -/
def misraGries {α : Type*} [DecidableEq α] (k : ℕ) (w : List α) : List (α × ℕ) :=
  (misraGriesAlg α k).runMultiPass 1 w

private theorem mgLookup_eq_zero_of_not_mem {α : Type*} [DecidableEq α]
    {T : List (α × ℕ)} {x : α} (hx : x ∉ T.map Prod.fst) :
    mgLookup T x = 0 := by
  unfold mgLookup
  cases h : T.find? (fun p => decide (p.1 = x)) with
  | none => rfl
  | some p =>
    have hp := List.mem_of_find?_eq_some h
    have hpeq : p.1 = x := by
      have := List.find?_some h
      simpa using this
    exact absurd (List.mem_map.mpr ⟨p, hp, hpeq⟩) hx

private theorem mgLookup_pos_iff_mem {α : Type*} [DecidableEq α]
    {T : List (α × ℕ)} (hpos : ∀ p ∈ T, 0 < p.2) (x : α) :
    0 < mgLookup T x ↔ x ∈ T.map Prod.fst := by
  unfold mgLookup
  constructor
  · intro hgt
    cases h : T.find? (fun p => decide (p.1 = x)) with
    | none => simp [h] at hgt
    | some p =>
      have hp := List.mem_of_find?_eq_some h
      have hpeq : p.1 = x := by
        have := List.find?_some h
        simpa using this
      exact List.mem_map.mpr ⟨p, hp, hpeq⟩
  · intro hx
    rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
    cases h : T.find? (fun p => decide (p.1 = q.1)) with
    | none =>
      have := List.find?_eq_none.mp h q hq
      simp at this
    | some p =>
      exact hpos p (List.mem_of_find?_eq_some h)

private theorem mgLookup_inc {α : Type*} [DecidableEq α] :
    ∀ (T : List (α × ℕ)) (_hnodup : (T.map Prod.fst).Nodup) (y x : α),
      mgLookup (T.map fun p => if p.1 = y then (p.1, p.2 + 1) else p) x =
        if x = y ∧ y ∈ T.map Prod.fst then mgLookup T x + 1 else mgLookup T x
  | [], _, _, _ => by simp [mgLookup]
  | (a, c) :: T, hnodup, y, x => by
    rw [List.map_cons, List.nodup_cons] at hnodup
    by_cases hay : a = y
    · subst hay
      by_cases hxa : x = a
      · subst hxa
        simp [mgLookup]
      · simp only [List.map_cons, ↓reduceIte, mgLookup, List.find?_cons,
          decide_eq_false (Ne.symm hxa), hxa, false_and]
        have hrec := mgLookup_inc T hnodup.2 a x
        simpa [mgLookup, hxa] using hrec
    · by_cases hxa : x = a
      · subst hxa
        simp [mgLookup, hay]
      · simp only [List.map_cons, hay, ↓reduceIte, mgLookup, List.find?_cons,
          decide_eq_false (Ne.symm hxa)]
        have hmem : y ∈ a :: T.map Prod.fst ↔ y ∈ T.map Prod.fst := by
          simp [Ne.symm hay]
        simp only [hmem]
        exact mgLookup_inc T hnodup.2 y x

private theorem mgSumCounts_inc {α : Type*} [DecidableEq α] :
    ∀ (T : List (α × ℕ)) (_hnodup : (T.map Prod.fst).Nodup) {y : α},
      y ∈ T.map Prod.fst →
      mgSumCounts (T.map fun p => if p.1 = y then (p.1, p.2 + 1) else p) = mgSumCounts T + 1
  | [], _, _, hmem => by simp at hmem
  | (a, c) :: T, hnodup, y, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnodup
    by_cases hay : a = y
    · subst hay
      have hmap : T.map (fun p => if p.1 = a then (p.1, p.2 + 1) else p) = T := by
        rw [List.map_congr_left (g := id)]
        · exact List.map_id T
        · intro p hp
          have hpa : p.1 ≠ a := fun h => hnodup.1 (List.mem_map.mpr ⟨p, hp, h⟩)
          simp [hpa]
      simp only [mgSumCounts, List.map_cons, ↓reduceIte, hmap, List.sum_cons]
      omega
    · simp only [List.map_cons, List.mem_cons, Ne.symm hay, false_or] at hmem
      have ih := mgSumCounts_inc T hnodup.2 hmem
      simp only [mgSumCounts, List.map_cons, hay, ↓reduceIte, List.sum_cons] at ih ⊢
      omega

private theorem mgLookup_cons {α : Type*} [DecidableEq α]
    (T : List (α × ℕ)) (y x : α) :
    mgLookup ((y, 1) :: T) x = if x = y then 1 else mgLookup T x := by
  by_cases hxy : x = y
  · subst hxy; simp [mgLookup]
  · simp only [mgLookup, List.find?_cons, decide_eq_false (Ne.symm hxy), hxy, ↓reduceIte]

private theorem mgLookup_dec {α : Type*} [DecidableEq α] :
    ∀ (T : List (α × ℕ)) (_hnodup : (T.map Prod.fst).Nodup) (x : α),
      mgLookup (T.filterMap fun p => if p.2 ≤ 1 then none else some (p.1, p.2 - 1)) x =
        mgLookup T x - 1
  | [], _, _ => by simp [mgLookup]
  | (a, c) :: T, hnodup, x => by
    rw [List.map_cons, List.nodup_cons] at hnodup
    by_cases hax : a = x
    · subst hax
      by_cases hc : c ≤ 1
      · simp only [List.filterMap_cons, hc, ↓reduceIte]
        have hnotmem : a ∉ (T.filterMap fun p =>
            if p.2 ≤ 1 then none else some (p.1, p.2 - 1)).map Prod.fst := by
          intro hmem
          rcases List.mem_map.mp hmem with ⟨q, hq, rfl⟩
          rcases List.mem_filterMap.mp hq with ⟨p, hp, hpq⟩
          split_ifs at hpq with hpc
          cases hpq
          exact hnodup.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
        rw [mgLookup_eq_zero_of_not_mem hnotmem]
        simp only [mgLookup, List.find?_cons, decide_true]
        omega
      · simp only [List.filterMap_cons, hc, ↓reduceIte, mgLookup, List.find?_cons, decide_true]
    · by_cases hc : c ≤ 1
      · simp only [List.filterMap_cons, hc, ↓reduceIte]
        rw [mgLookup_dec T hnodup.2 x]
        simp [mgLookup, hax]
      · simp only [List.filterMap_cons, hc, ↓reduceIte, mgLookup, List.find?_cons,
          decide_eq_false hax]
        exact mgLookup_dec T hnodup.2 x

private theorem mgSumCounts_dec {α : Type*} :
    ∀ (T : List (α × ℕ)), (∀ p ∈ T, 0 < p.2) →
      mgSumCounts (T.filterMap fun p => if p.2 ≤ 1 then none else some (p.1, p.2 - 1)) + T.length =
        mgSumCounts T
  | [], _ => rfl
  | (a, c) :: T, hpos => by
    have hcpos : 0 < c := hpos (a, c) (List.mem_cons_self ..)
    have hTpos : ∀ p ∈ T, 0 < p.2 := fun p hp => hpos p (List.mem_cons_of_mem _ hp)
    have ih := mgSumCounts_dec T hTpos
    by_cases hc : c ≤ 1
    · have hc1 : c = 1 := by omega
      simp only [List.filterMap_cons, hc, ↓reduceIte, List.length_cons,
        mgSumCounts, List.map_cons, List.sum_cons] at ih ⊢
      omega
    · simp only [List.filterMap_cons, hc, ↓reduceIte, List.length_cons,
        mgSumCounts, List.map_cons, List.sum_cons] at ih ⊢
      omega

private theorem nodup_dec {α : Type*} :
    ∀ (T : List (α × ℕ)), (T.map Prod.fst).Nodup →
      ((T.filterMap fun p => if p.2 ≤ 1 then none else some (p.1, p.2 - 1)).map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | (a, c) :: T, hnodup => by
    rw [List.map_cons, List.nodup_cons] at hnodup
    by_cases hc : c ≤ 1
    · simp only [List.filterMap_cons, hc, ↓reduceIte]
      exact nodup_dec T hnodup.2
    · simp only [List.filterMap_cons, hc, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, nodup_dec T hnodup.2⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨q, hq, rfl⟩
      rcases List.mem_filterMap.mp hq with ⟨p, hp, hpq⟩
      split_ifs at hpq with hpc
      cases hpq
      exact hnodup.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)

/-- **Misra–Gries Exact Loop Invariant**:
After scanning stream `w` with `k` counters into table `T = misraGries k w`, there exists a
decrement count `d : ℕ` such that:
1. `(T.map Prod.fst).Nodup`,
2. every entry in `T` has positive count,
3. `T.length ≤ k`,
4. `mgSumCounts T + (k + 1) * d = w.length`,
5. for every `x : α`, `mgLookup T x ≤ w.count x ∧ w.count x ≤ mgLookup T x + d`. -/
theorem misraGries_invariant {α : Type*} [DecidableEq α] (k : ℕ) (w : List α) :
    let T := misraGries k w
    ∃ d : ℕ,
      (T.map Prod.fst).Nodup ∧
      (∀ p ∈ T, 0 < p.2) ∧
      T.length ≤ k ∧
      mgSumCounts T + (k + 1) * d = w.length ∧
      (∀ x : α, mgLookup T x ≤ w.count x ∧ w.count x ≤ mgLookup T x + d) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨0, List.nodup_nil, ?_, Nat.zero_le k, rfl, ?_⟩
    · simp [misraGries, DetStreamAlg.runMultiPass_one, DetStreamAlg.runPass, DetStreamAlg.runFrom,
        misraGriesAlg]
    · intro x
      simp [misraGries, DetStreamAlg.runMultiPass_one, DetStreamAlg.runPass, DetStreamAlg.runFrom,
        misraGriesAlg, mgLookup]
  | append_singleton w y ih =>
    rcases ih with ⟨d, hnodup, hpos, hlen, hsum, hest⟩
    set T := misraGries k w with hT_def
    have hnext : misraGries k (w ++ [y]) = misraGriesStep k T y := by
      unfold misraGries
      rw [DetStreamAlg.runMultiPass_one, DetStreamAlg.runPass_append]
      rfl
    rw [hnext]
    unfold misraGriesStep
    by_cases hany : T.any (fun p => decide (p.1 = y)) = true
    · simp only [hany, ↓reduceIte]
      have hy_mem : y ∈ T.map Prod.fst := by
        rcases List.any_eq_true.mp hany with ⟨p, hp, hpy⟩
        exact List.mem_map.mpr ⟨p, hp, by simpa using hpy⟩
      have hkeys : (T.map fun p => if p.1 = y then (p.1, p.2 + 1) else p).map Prod.fst =
          T.map Prod.fst := by
        rw [List.map_map]
        apply List.map_congr_left
        intro p _
        dsimp only [Function.comp_apply]
        split_ifs <;> rfl
      refine ⟨d, ?_, ?_, ?_, ?_, ?_⟩
      · rwa [hkeys]
      · intro p hp
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        split_ifs
        · exact Nat.succ_pos _
        · exact hpos q hq
      · simpa using hlen
      · rw [mgSumCounts_inc T hnodup hy_mem, List.length_append, List.length_singleton]
        omega
      · intro x
        rw [mgLookup_inc T hnodup y x, List.count_append]
        rcases hest x with ⟨hlo, hhi⟩
        by_cases hxy : x = y
        · subst hxy
          simp only [hy_mem, and_self, ↓reduceIte, List.count_singleton_self]
          omega
        · have hcnt : [y].count x = 0 := List.count_eq_zero.mpr (by simpa using hxy)
          simp only [hxy, false_and, ↓reduceIte, hcnt, add_zero]
          exact ⟨hlo, hhi⟩
    · simp only [hany, Bool.false_eq_true, ↓reduceIte]
      have hy_not_mem : y ∉ T.map Prod.fst := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩
        have : T.any (fun q => decide (q.1 = p.1)) = true :=
          List.any_eq_true.mpr ⟨p, hp, by simp⟩
        exact hany this
      by_cases hlt : T.length < k
      · simp only [hlt, ↓reduceIte]
        refine ⟨d, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.map_cons, List.nodup_cons]
          exact ⟨hy_not_mem, hnodup⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hpT
          · exact Nat.zero_lt_one
          · exact hpos p hpT
        · simp only [List.length_cons]; omega
        · simp only [mgSumCounts, List.map_cons, List.sum_cons, List.length_append,
            List.length_singleton]
          unfold mgSumCounts at hsum
          omega
        · intro x
          rw [mgLookup_cons, List.count_append]
          rcases hest x with ⟨hlo, hhi⟩
          by_cases hxy : x = y
          · subst hxy
            have h0 : mgLookup T x = 0 := mgLookup_eq_zero_of_not_mem hy_not_mem
            simp only [↓reduceIte, List.count_singleton_self]
            omega
          · have hcnt : [y].count x = 0 := List.count_eq_zero.mpr (by simpa using hxy)
            simp only [hxy, ↓reduceIte, hcnt, add_zero]
            exact ⟨hlo, hhi⟩
      · simp only [hlt, ↓reduceIte]
        have hlen_eq : T.length = k := by omega
        refine ⟨d + 1, nodup_dec T hnodup, ?_, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_filterMap.mp hp with ⟨q, _, hqp⟩
          split_ifs at hqp with hq1
          cases hqp
          dsimp only
          omega
        · exact (List.length_filterMap_le _ _).trans hlen
        · have hdec := mgSumCounts_dec T hpos
          rw [List.length_append, List.length_singleton]
          have : (k + 1) * (d + 1) = (k + 1) * d + k + 1 := by ring
          omega
        · intro x
          rw [mgLookup_dec T hnodup x, List.count_append]
          rcases hest x with ⟨hlo, hhi⟩
          by_cases hxy : x = y
          · subst hxy
            have h0 : mgLookup T x = 0 := mgLookup_eq_zero_of_not_mem hy_not_mem
            simp only [h0, Nat.zero_sub, List.count_singleton_self]
            omega
          · have hcnt : [y].count x = 0 := List.count_eq_zero.mpr (by simpa using hxy)
            rw [hcnt, add_zero]
            omega

/-- **Misra–Gries Space & Error Bound** (Misra–Gries 1982):
The final table has at most `k` entries, never overestimates any frequency, and underestimates
every frequency by at most `w.length / (k + 1)`. -/
theorem misraGries_error_bound {α : Type*} [DecidableEq α] (k : ℕ) (w : List α) :
    (misraGries k w).length ≤ k ∧
    ∀ x : α,
      mgLookup (misraGries k w) x ≤ w.count x ∧
      w.count x - mgLookup (misraGries k w) x ≤ w.length / (k + 1) := by
  rcases misraGries_invariant k w with ⟨d, _, _, hlen, hsum, hest⟩
  have hd : d ≤ w.length / (k + 1) := by
    have hmul : (k + 1) * d ≤ w.length := by omega
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr (by rw [mul_comm]; exact hmul)
  refine ⟨hlen, fun x => ?_⟩
  rcases hest x with ⟨hlo, hhi⟩
  exact ⟨hlo, by omega⟩

/-- **Misra–Gries Heavy Hitter Guarantee**:
Every element `x` with frequency strictly greater than `w.length / (k + 1)` is guaranteed to be
present in the final `k`-counter table `misraGries k w`. -/
theorem misraGries_heavy_hitter_mem {α : Type*} [DecidableEq α] (k : ℕ) (w : List α) (x : α)
    (hheavy : w.length / (k + 1) < w.count x) :
    x ∈ (misraGries k w).map Prod.fst := by
  rcases misraGries_invariant k w with ⟨d, _, hpos, _, hsum, hest⟩
  have hd : d ≤ w.length / (k + 1) := by
    have hmul : (k + 1) * d ≤ w.length := by omega
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr (by rw [mul_comm]; exact hmul)
  have hhi := (hest x).2
  have hgt : 0 < mgLookup (misraGries k w) x := by omega
  exact (mgLookup_pos_iff_mem hpos x).mp hgt

/-! ## Section 5: Vitter (1985) Reservoir Sampling -/

/-- Exact rational marginal probability `reservoirProb m i` that 1-item reservoir sampling over a
stream of length `m` holds the `i`-th element at the end of the stream (replacing with probability
`1 / t` upon arrival of the `t`-th element, `t = 1, ..., m`). -/
def reservoirProb : (m : ℕ) → Fin m → ℚ
  | 0, i => Fin.elim0 i
  | 1, _ => 1
  | m + 2, i =>
      if h : i.val < m + 1 then
        reservoirProb (m + 1) ⟨i.val, h⟩ * (1 - 1 / ((m + 2 : ℕ) : ℚ))
      else
        1 / ((m + 2 : ℕ) : ℚ)

/-- **Vitter (1985) Reservoir Sampling Uniformity**:
For every stream length `m ≥ 1` and every index `i : Fin m`, the final marginal probability of
holding position `i` in the reservoir is exactly `1 / m`. -/
theorem reservoirSample_uniform :
    ∀ (m : ℕ) (i : Fin m), reservoirProb m i = 1 / (m : ℚ)
  | 0, i => Fin.elim0 i
  | 1, _ => by simp [reservoirProb]
  | m + 2, i => by
    unfold reservoirProb
    split_ifs with h
    · rw [reservoirSample_uniform (m + 1) ⟨i.val, h⟩]
      have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm2 : ((m + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hm1, hm2]
      ring
    · rfl

/-- The reservoir marginal probabilities sum to `1` for every non-empty stream (`m ≥ 1`). -/
theorem reservoirProb_sum_eq_one {m : ℕ} (hm : 1 ≤ m) :
    ∑ i : Fin m, reservoirProb m i = 1 := by
  simp_rw [reservoirSample_uniform]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hmq]

/-- Probability that 1-item reservoir sampling outputs value `a` on stream `w`. -/
def reservoirElemProb {α : Type*} [DecidableEq α] (w : List α) (a : α) : ℚ :=
  ∑ i : Fin w.length, if w[i] = a then reservoirProb w.length i else 0

private theorem list_count_eq_card_filter {α : Type*} [DecidableEq α] (w : List α) (a : α) :
    w.count a = (Finset.univ.filter fun i : Fin w.length => w[i] = a).card := by
  induction w with
  | nil => simp
  | cons b t ih =>
    rw [List.count_cons, ih, Finset.card_filter, Finset.card_filter]
    have hsum :
        (∑ i : Fin (b :: t).length, if (b :: t)[i] = a then 1 else 0) =
        (if b = a then 1 else 0) + ∑ i : Fin t.length, if t[i] = a then 1 else 0 :=
      Fin.sum_univ_succ (fun i : Fin (t.length + 1) => if (b :: t)[i] = a then 1 else 0)
    rw [hsum]
    by_cases hba : b = a
    · subst hba; simp; omega
    · simp [hba, beq_false_of_ne hba]

/-- On any stream `w`, 1-item reservoir sampling returns each element `a` with exact
probability `(w.count a : ℚ) / (w.length : ℚ)`. -/
theorem reservoirSample_prob_elem {α : Type*} [DecidableEq α] (w : List α) (a : α) :
    reservoirElemProb w a = (w.count a : ℚ) / (w.length : ℚ) := by
  unfold reservoirElemProb
  simp_rw [reservoirSample_uniform]
  have hsum :
      (∑ i : Fin w.length, if w[i] = a then (1 : ℚ) / (w.length : ℚ) else 0) =
      ((Finset.univ.filter fun i : Fin w.length => w[i] = a).card : ℚ) / (w.length : ℚ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [hsum, list_count_eq_card_filter w a]

/-! ## Section 6: Non-trivial Expressivity Witnesses -/

/-- Witness 1: Exact 1-pass `F_0` on `Fin 4` is achieved tightly in `16` states (`4` bits) by
`exactF0Alg 4`, and every exact 1-pass algorithm requires at least `16` states (`4` bits). -/
theorem witness_exact_F0_space_lower_bound :
    (∀ w : List (Fin 4), (exactF0Alg 4).out ((exactF0Alg 4).runPass w) = F0 w) ∧
    (exactF0Alg 4).spaceBits = 4 ∧
    (∀ {S : Type} [Fintype S] (alg : DetStreamAlg (Fin 4) S ℕ),
      (∀ w : List (Fin 4), alg.out (alg.runPass w) = F0 w) →
      16 ≤ Fintype.card S ∧ 4 ≤ alg.spaceBits) :=
  ⟨(exactF0Alg_correct 4).1, (exactF0Alg_correct 4).2,
    fun alg hcomp => exact_F0_space_lower_bound alg hcomp⟩

/-- Witness 2: Exact 1-pass `F_∞` on `Fin 3` for streams of length `≤ 4` is achieved by the
finite-state algorithm `exactBoundedFreqAlg 3 4 (fun c => Finset.univ.sup c)`, and every exact
1-pass finite-state algorithm on length `≤ 4` requires at least `8` states (`3` bits). -/
theorem witness_exact_Finfty_space_lower_bound :
    (∀ w : List (Fin 3), w.length ≤ 4 →
      (exactBoundedFreqAlg 3 4 (fun c => Finset.univ.sup c)).out
        ((exactBoundedFreqAlg 3 4 (fun c => Finset.univ.sup c)).runPass w) = Finfty w) ∧
    (∀ {S : Type} [Fintype S] (alg : DetStreamAlg (Fin 3) S ℕ),
      (∀ w : List (Fin 3), w.length ≤ 4 → alg.out (alg.runPass w) = Finfty w) →
      8 ≤ Fintype.card S ∧ 3 ≤ alg.spaceBits) := by
  refine ⟨fun w hw => ?_, fun alg hcomp => exact_Finfty_space_lower_bound (m := 4) (by omega) alg hcomp⟩
  unfold exactBoundedFreqAlg Finfty
  dsimp only
  congr 1
  funext i
  exact exactBoundedFreqAlg_runPass _ w hw i

/-- Witness 3: Any 2-pass deterministic streaming algorithm for `DISJ_10` needs at least `4` bits
of space (`(2 * 2 - 1) * spaceBits ≥ 10 ⟹ spaceBits ≥ 4`). -/
theorem witness_multiPass_disj_space_lower_bound {σ S : Type*} [Fintype S]
    (alg : DetStreamAlg σ S Bool) {encA encB : (Fin 10 → Bool) → List σ}
    (hcomp : alg.ComputesTwoParty 2 encA encB (disjFunc 10)) :
    4 ≤ alg.spaceBits := by
  have h := (multiPass_disj_space_lower_bound (p := 2) (by omega) alg hcomp).2
  simpa using h

/-- Witness 4: Tight 2-state (`1`-bit) 1-pass streaming algorithm for `EQ_1` over `Fin 1 × Bool`. -/
theorem witness_eq1_tight :
    (eqOnePassAlg 1).ComputesTwoParty 1
      (fun x => (List.finRange 1).map fun i => (i, x i))
      (fun y => (List.finRange 1).map fun i => (i, y i))
      (eqFunc 1) ∧
    (eqOnePassAlg 1).spaceBits = 1 :=
  eq_onePass_upper_bound 1

/-- Witness 5: AMS expectation and variance on concrete stream `[0, 1, 0, 2, 0]` over `Fin 3`
(`F_2 = 11`, `F_4 = 83`, `Var = 76 ≤ 242`). -/
theorem witness_ams_expectation_and_variance :
    let w : List (Fin 3) := [0, 1, 0, 2, 0]
    let F := canonicalFourWiseIndep 3
    finExpect (fun ω => (amsEst F ω w : ℚ)) = 11 ∧
    finVar (fun ω => (amsEst F ω w : ℚ)) = 76 := by
  dsimp only
  have hF2 : F2 ([0, 1, 0, 2, 0] : List (Fin 3)) = 11 := by decide
  have hF4 : F4 ([0, 1, 0, 2, 0] : List (Fin 3)) = 83 := by decide
  constructor
  · rw [ams_expectation_eq_F2, hF2]; norm_num
  · rw [ams_variance_eq, hF2, hF4]; norm_num

/-- Witness 6: Boyer–Moore finds the strict majority element `1` in `[1, 2, 1, 3, 1, 1, 2]`. -/
theorem witness_boyerMoore_majority_correct :
    boyerMoore ([1, 2, 1, 3, 1, 1, 2] : List ℕ) = some 1 :=
  boyerMoore_majority_correct [1, 2, 1, 3, 1, 1, 2] 1 (by decide)

/-- Witness 7: Misra–Gries with `k = 2` counters retains heavy hitter `1` (count `4 > 9 / 3`) on
`[1, 2, 1, 3, 1, 4, 2, 1, 2]` with table length `≤ 2`. -/
theorem witness_misraGries_heavy_hitter_mem :
    (misraGries 2 ([1, 2, 1, 3, 1, 4, 2, 1, 2] : List ℕ)).length ≤ 2 ∧
    1 ∈ (misraGries 2 ([1, 2, 1, 3, 1, 4, 2, 1, 2] : List ℕ)).map Prod.fst :=
  ⟨(misraGries_error_bound 2 [1, 2, 1, 3, 1, 4, 2, 1, 2]).1,
    misraGries_heavy_hitter_mem 2 [1, 2, 1, 3, 1, 4, 2, 1, 2] 1 (by decide)⟩

/-- Witness 8: Reservoir sampling on length `5` assigns exact probability `1 / 5` to index `2` and
sums to `1`. -/
theorem witness_reservoirSample_uniform :
    reservoirProb 5 ⟨2, by omega⟩ = 1 / 5 ∧
    ∑ i : Fin 5, reservoirProb 5 i = 1 :=
  ⟨by rw [reservoirSample_uniform]; norm_num, reservoirProb_sum_eq_one (by omega)⟩

end ComplexityTheory.StreamingComplexity
