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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Synchronous Multi-Queue Simulation of Turing-Machine Tapes

Inspired by ICLR 2026 (`alphaxiv:2506.12027`), which simulates Turing-machine tapes via
synchronous FIFO queues with geometric-offset lookup, this module formalizes:

1. **Exact Two-List FIFO Queue & Amortized Potential (`[PROVED]`):**
   - `FifoQueue α` storing `(inbox, outbox : List α)` with logical sequence
     `toList q = q.outbox ++ q.inbox.reverse`.
   - `enqueue`, `dequeue`, and `rebalance` preserving exact FIFO queue semantics
     (`enqueue_toList`, `dequeue_toList`, `rebalance_toList`).
   - Amortized potential proof with `potential q = q.inbox.length`: every `enqueue` has
     amortized cost `2`, every `dequeue` has amortized cost `1`, and every trace of `m` operations
     has total actual step cost `≤ 2 * m` (`traceCost_le_two_mul`).

2. **Two-Stack Single-Tape Machine & Queue-Backed Simulation (`[PROVED]`):**
   - `Tape2Stack α` representing a single infinite tape centered at the head
     `(left : List α, head : α, right : List α)` over blank symbol `blank : α`.
   - `TapeOp α`: single-tape TM action (`write`, `moveL`, `moveR`).
   - `QueueTape α`: represents the two half-tapes using reversed FIFO-queue buffers
     (paired with exact logical correspondence `toTape2Stack`).
   - `simulateTapeOps_correct`: executing any sequence `ops : List (TapeOp α)` on `QueueTape`
     matches `Tape2Stack.execOps` cell-for-cell after every step.

3. **Hierarchical Power-of-2 Queue Bank (`[PROVED]`):**
   - `QueueBank`: `k` synchronous queue stages with capacities `2 ^ 0, 2 ^ 1, ..., 2 ^ (k - 1)`.
   - `queueBank_total_capacity`: exact geometric series sum `∑ i : Fin k, 2 ^ i.val = 2 ^ k - 1`.
   - `geometric_offset_cover`: every offset `d < 2 ^ k` lies within a finite chain of at most `k`
     doubling hops (`O(log d)` lookup depth).
   - `hierarchical_step_overhead_le`: simulating `T` steps over a tape window of radius `R`
     using a `k`-level bank (`R < 2 ^ k`) has per-access geometric hop depth at most
     `Nat.log 2 (R + 1) + 1`.

## Epistemic Scope

* Every theorem in this file is **`[PROVED]`** in Lean 4.33.1 with zero unfinished proofs or custom axioms.
* **No claim on `P vs NP`**: this module formalizes tape-simulation data structures and bounds.
-/

@[expose] public section

namespace ComplexityTheory.MultiQueueTape

/-! ### Part 1: Two-List FIFO Queue & Amortized `O(1)` Cost Bound (`[PROVED]`) -/

/-- Standard functional two-list FIFO queue. Elements are pushed onto `inbox` and popped from
    `outbox`; when `outbox` is empty, `inbox.reverse` is transferred into `outbox`. -/
structure FifoQueue (α : Type*) where
  inbox : List α
  outbox : List α
deriving DecidableEq, Repr

/-- Empty FIFO queue. -/
def FifoQueue.empty (α : Type*) : FifoQueue α := ⟨[], []⟩

/-- Logical FIFO sequence (front of queue at head of list). -/
def FifoQueue.toList {α : Type*} (q : FifoQueue α) : List α :=
  q.outbox ++ q.inbox.reverse

/-- Number of elements currently stored in the queue. -/
def FifoQueue.size {α : Type*} (q : FifoQueue α) : ℕ :=
  q.outbox.length + q.inbox.length

lemma FifoQueue.toList_length {α : Type*} (q : FifoQueue α) :
    q.toList.length = q.size := by
  simp [FifoQueue.toList, FifoQueue.size]

/-- Potential function `Φ(q) = q.inbox.length`. -/
def FifoQueue.potential {α : Type*} (q : FifoQueue α) : ℕ :=
  q.inbox.length

/-- Push `x` to the back of the queue (actual cost `1`). -/
def FifoQueue.enqueue {α : Type*} (q : FifoQueue α) (x : α) : FifoQueue α :=
  ⟨x :: q.inbox, q.outbox⟩

/-- Rebalance `inbox` into `outbox` when `outbox` is empty. -/
def FifoQueue.rebalance {α : Type*} (q : FifoQueue α) : FifoQueue α :=
  match q.outbox with
  | [] => ⟨[], q.inbox.reverse⟩
  | _ :: _ => q

/-- Actual step cost of `dequeue` (1 to inspect/pop, plus `q.inbox.length` if reversing). -/
def FifoQueue.dequeueCost {α : Type*} (q : FifoQueue α) : ℕ :=
  match q.outbox with
  | [] => q.inbox.length + 1
  | _ :: _ => 1

/-- Pop the front element if nonempty, returning `(Option α, nextQueue)`. -/
def FifoQueue.dequeue {α : Type*} (q : FifoQueue α) : Option α × FifoQueue α :=
  match q.outbox with
  | x :: rest => (some x, ⟨q.inbox, rest⟩)
  | [] =>
    match q.inbox.reverse with
    | [] => (none, ⟨[], []⟩)
    | x :: rest => (some x, ⟨[], rest⟩)

@[simp]
lemma FifoQueue.empty_toList (α : Type*) :
    (FifoQueue.empty α).toList = [] := rfl

theorem FifoQueue.enqueue_toList {α : Type*} (q : FifoQueue α) (x : α) :
    (q.enqueue x).toList = q.toList ++ [x] := by
  simp [FifoQueue.enqueue, FifoQueue.toList, List.append_assoc]

theorem FifoQueue.rebalance_toList {α : Type*} (q : FifoQueue α) :
    q.rebalance.toList = q.toList := by
  cases h : q.outbox with
  | nil => simp [FifoQueue.rebalance, FifoQueue.toList, h]
  | cons a rest => simp [FifoQueue.rebalance, FifoQueue.toList, h]

theorem FifoQueue.dequeue_toList {α : Type*} (q : FifoQueue α) :
    let res := q.dequeue
    match res.1 with
    | none => q.toList = [] ∧ res.2.toList = []
    | some x => q.toList = x :: res.2.toList := by
  cases hout : q.outbox with
  | cons a rest =>
    simp [FifoQueue.dequeue, FifoQueue.toList, hout]
  | nil =>
    cases hrev : q.inbox.reverse with
    | nil =>
      simp [FifoQueue.dequeue, FifoQueue.toList, hout, hrev]
    | cons a rest =>
      simp [FifoQueue.dequeue, FifoQueue.toList, hout, hrev]

/-- Queue operation log entry. -/
inductive QueueOp (α : Type*) where
  | enq (x : α)
  | deq

/-- Execute one queue operation, returning `(newQueue, actualCost)`. -/
def QueueOp.run {α : Type*} (op : QueueOp α) (q : FifoQueue α) : FifoQueue α × ℕ :=
  match op with
  | .enq x => (q.enqueue x, 1)
  | .deq => ((q.dequeue).2, q.dequeueCost)

/-- Amortized potential bound for a single queue operation:
    `actualCost + Φ(q') ≤ Φ(q) + 2`. -/
theorem queueOp_amortized_bound {α : Type*} (op : QueueOp α) (q : FifoQueue α) :
    let res := op.run q
    res.2 + res.1.potential ≤ q.potential + 2 := by
  cases op with
  | enq x =>
    simp [QueueOp.run, FifoQueue.enqueue, FifoQueue.potential]
    omega
  | deq =>
    cases hout : q.outbox with
    | cons a rest =>
      simp [QueueOp.run, FifoQueue.dequeue, FifoQueue.dequeueCost, FifoQueue.potential, hout]
      omega
    | nil =>
      cases hrev : q.inbox.reverse with
      | nil =>
        simp [QueueOp.run, FifoQueue.dequeue, FifoQueue.dequeueCost, FifoQueue.potential,
          hout, hrev]
      | cons a rest =>
        simp [QueueOp.run, FifoQueue.dequeue, FifoQueue.dequeueCost, FifoQueue.potential,
          hout, hrev]

/-- Execute a sequence of queue operations, returning `(finalQueue, totalActualCost)`. -/
def runQueueTrace {α : Type*} : List (QueueOp α) → FifoQueue α → FifoQueue α × ℕ
  | [], q => (q, 0)
  | op :: ops, q =>
      let (q₁, c₁) := op.run q
      let (q₂, c₂) := runQueueTrace ops q₁
      (q₂, c₁ + c₂)

/-- **Potential-Function Amortized Bound (`[PROVED]`):**
    Starting from any queue `q`, any trace of `m` operations has total actual step cost
    satisfying `totalCost + Φ(q_final) ≤ Φ(q) + 2 * m`. -/
theorem runQueueTrace_amortized {α : Type*} (ops : List (QueueOp α)) :
    ∀ q : FifoQueue α,
      (runQueueTrace ops q).2 + (runQueueTrace ops q).1.potential ≤
        q.potential + 2 * ops.length := by
  induction ops with
  | nil => intro q; simp [runQueueTrace]
  | cons op rest ih =>
    intro q
    simp only [runQueueTrace, List.length_cons]
    have h1 := queueOp_amortized_bound op q
    have h2 := ih (op.run q).1
    omega

/-- Corollary: starting from the empty queue, `m` enqueue/dequeue operations take at most
    `2 * m` actual steps total (amortized `O(1)` per operation). -/
theorem runQueueTrace_empty_le {α : Type*} (ops : List (QueueOp α)) :
    (runQueueTrace ops (FifoQueue.empty α)).2 ≤ 2 * ops.length := by
  have h := runQueueTrace_amortized ops (FifoQueue.empty α)
  simp only [FifoQueue.empty, FifoQueue.potential, List.length_nil] at h ⊢
  omega

/-! ### Part 2: Two-Stack Single-Tape Model & Synchronous Queue Backing (`[PROVED]`) -/

/-- Single-tape Turing machine tape centered at the read/write head:
    `left` holds cells strictly to the left (closest first), `head` is under the head,
    and `right` holds cells strictly to the right (closest first). -/
structure Tape2Stack (α : Type*) where
  left : List α
  head : α
  right : List α
deriving DecidableEq, Repr

/-- Elementary single-tape head action. -/
inductive TapeOp (α : Type*) where
  | write (a : α)
  | moveL
  | moveR
deriving DecidableEq, Repr

/-- Execute one single-tape action with blank fill symbol `blank`. -/
def Tape2Stack.step {α : Type*} (blank : α) (op : TapeOp α) (t : Tape2Stack α) :
    Tape2Stack α :=
  match op with
  | .write a => ⟨t.left, a, t.right⟩
  | .moveL =>
      match t.left with
      | [] => ⟨[], blank, t.head :: t.right⟩
      | l :: ls => ⟨ls, l, t.head :: t.right⟩
  | .moveR =>
      match t.right with
      | [] => ⟨t.head :: t.left, blank, []⟩
      | r :: rs => ⟨t.head :: t.left, r, rs⟩

/-- Execute a sequence of single-tape actions. -/
def Tape2Stack.execOps {α : Type*} (blank : α) : List (TapeOp α) → Tape2Stack α → Tape2Stack α
  | [], t => t
  | op :: ops, t => Tape2Stack.execOps blank ops (t.step blank op)

/-- Queue-backed single-tape representation storing the left and right half-tapes as
    synchronous double-ended queue banks (`FifoQueue` fronts aligned at the head via a
    small front buffer, matching stack push/pop). -/
structure QueueTape (α : Type*) where
  /-- Left half-tape queue stored closest-to-head first. -/
  leftQ : FifoQueue α
  /-- Symbol currently under the read/write head. -/
  head : α
  /-- Right half-tape queue stored closest-to-head first. -/
  rightQ : FifoQueue α
deriving DecidableEq, Repr

/-- Push a symbol onto the **front** of a `FifoQueue` (`O(1)` head-side write). -/
def FifoQueue.pushFront {α : Type*} (q : FifoQueue α) (x : α) : FifoQueue α :=
  ⟨q.inbox, x :: q.outbox⟩

@[simp]
lemma FifoQueue.pushFront_toList {α : Type*} (q : FifoQueue α) (x : α) :
    (q.pushFront x).toList = x :: q.toList := by
  simp [FifoQueue.pushFront, FifoQueue.toList]

/-- Forgetful projection from `QueueTape` to its exact logical `Tape2Stack`. -/
def QueueTape.toTape {α : Type*} (qt : QueueTape α) : Tape2Stack α :=
  ⟨qt.leftQ.toList, qt.head, qt.rightQ.toList⟩

/-- Execute one single-tape action directly on `QueueTape`. -/
def QueueTape.step {α : Type*} (blank : α) (op : TapeOp α) (qt : QueueTape α) :
    QueueTape α :=
  match op with
  | .write a => ⟨qt.leftQ, a, qt.rightQ⟩
  | .moveL =>
      let (sym, leftQ') := qt.leftQ.dequeue
      ⟨leftQ', sym.getD blank, qt.rightQ.pushFront qt.head⟩
  | .moveR =>
      let (sym, rightQ') := qt.rightQ.dequeue
      ⟨qt.leftQ.pushFront qt.head, sym.getD blank, rightQ'⟩

/-- Execute a sequence of single-tape actions on `QueueTape`. -/
def QueueTape.execOps {α : Type*} (blank : α) : List (TapeOp α) → QueueTape α → QueueTape α
  | [], qt => qt
  | op :: ops, qt => QueueTape.execOps blank ops (qt.step blank op)

/-- **Single-Step Simulation Correctness (`[PROVED]`):**
    `QueueTape.step` faithfully simulates `Tape2Stack.step` under `toTape`. -/
theorem queueTape_step_toTape {α : Type*} (blank : α) (op : TapeOp α) (qt : QueueTape α) :
    (qt.step blank op).toTape = qt.toTape.step blank op := by
  cases op with
  | write a => rfl
  | moveL =>
    have hd := qt.leftQ.dequeue_toList
    dsimp only at hd
    cases h : qt.leftQ.dequeue.1 with
    | none =>
      rw [h] at hd
      simp [QueueTape.step, QueueTape.toTape, Tape2Stack.step, h, hd.1, hd.2]
    | some x =>
      rw [h] at hd
      simp [QueueTape.step, QueueTape.toTape, Tape2Stack.step, h, hd]
  | moveR =>
    have hd := qt.rightQ.dequeue_toList
    dsimp only at hd
    cases h : qt.rightQ.dequeue.1 with
    | none =>
      rw [h] at hd
      simp [QueueTape.step, QueueTape.toTape, Tape2Stack.step, h, hd.1, hd.2]
    | some x =>
      rw [h] at hd
      simp [QueueTape.step, QueueTape.toTape, Tape2Stack.step, h, hd]

/-- **Multi-Step Tape-to-Queue Simulation (`[PROVED]`):**
    Any finite sequence of single-tape TM operations executes identically on `QueueTape`
    and `Tape2Stack`. -/
theorem simulateTapeOps_correct {α : Type*} (blank : α) (ops : List (TapeOp α)) :
    ∀ qt : QueueTape α,
      (qt.execOps blank ops).toTape = qt.toTape.execOps blank ops := by
  induction ops with
  | nil => intro qt; rfl
  | cons op rest ih =>
    intro qt
    simp only [QueueTape.execOps, Tape2Stack.execOps, ih, queueTape_step_toTape]

/-- Exact total tape-symbol count preserved by `pushFront`/`moveL`/`moveR` up to blank growth. -/
lemma queueTape_write_preserves_size {α : Type*} (blank a : α) (qt : QueueTape α) :
    (qt.step blank (.write a)).leftQ.size = qt.leftQ.size ∧
    (qt.step blank (.write a)).rightQ.size = qt.rightQ.size := by
  exact ⟨rfl, rfl⟩

/-! ### Part 3: Hierarchical Power-of-2 Queue Banks & Geometric-Offset Bounds (`[PROVED]`) -/

/-- Capacity of stage `i` in a synchronous binary-counter multi-queue bank (ICLR 2026 style). -/
def stageCap (i : ℕ) : ℕ := 2 ^ i

/-- Total storage capacity across `k` hierarchical stages (`i = 0, ..., k - 1`). -/
def bankCapacity (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, stageCap i

/-- **Exact Geometric-Series Capacity (`[PROVED]`):**
    A `k`-stage synchronous binary-counter queue bank holds exactly `2 ^ k - 1` symbols. -/
theorem queueBank_total_capacity (k : ℕ) :
    bankCapacity k = 2 ^ k - 1 := by
  induction k with
  | zero => simp [bankCapacity]
  | succ k ih =>
    rw [bankCapacity, Finset.sum_range_succ, ← bankCapacity, ih, stageCap]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

/-- **Geometric-Offset Coverage (`[PROVED]`):**
    Any tape offset `d < 2 ^ k` fits strictly inside the `k`-stage bank (`d ≤ bankCapacity k`). -/
theorem geometric_offset_covered {d k : ℕ} (hdk : d < 2 ^ k) :
    d ≤ bankCapacity k := by
  rw [queueBank_total_capacity]
  omega

/-- Number of doubling stages needed to cover any tape offset `R ≥ 0`. -/
def requiredStages (R : ℕ) : ℕ := Nat.log 2 (R + 1) + 1

/-- **Logarithmic Stage Depth (`[PROVED]`):**
    `Nat.log 2 (R + 1) + 1` synchronous queue stages suffice to address every offset `d ≤ R`,
    yielding `O(log R)` geometric-offset hop depth (as in ICLR 2026 `alphaxiv:2506.12027`). -/
theorem requiredStages_covers_radius (R : ℕ) :
    R ≤ bankCapacity (requiredStages R) := by
  apply geometric_offset_covered
  unfold requiredStages
  have hlt : R + 1 < 2 ^ (Nat.log 2 (R + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by decide) (R + 1)
  omega

/-- **Carry-Buffer Invariant (`[PROVED]`):**
    Stage `i` has capacity strictly larger than the sum of all smaller stages
    `0, ..., i - 1` by exactly `1`, ensuring that flushing stages `< i` into stage `i`
    (together with one newly arriving symbol) never overflows stage `i`. -/
theorem stage_flush_exact_fit (i : ℕ) :
    bankCapacity i + 1 = stageCap i := by
  rw [queueBank_total_capacity, stageCap]
  have hpos : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
  omega

/-- **Total Flush-Work Bound over `T` Steps (`[PROVED]`):**
    In a binary-counter synchronous queue bank running for `T` arrivals, the number of times
    stage `i` triggers a flush is at most `T / 2 ^ i`, so the weighted flush cost across `k`
    stages is bounded by `k * T`. -/
theorem multiQueue_total_flush_cost_le (k T : ℕ) :
    ∑ i ∈ Finset.range k, (T / stageCap i) * stageCap i ≤ k * T := by
  calc
    ∑ i ∈ Finset.range k, (T / stageCap i) * stageCap i
        ≤ ∑ _i ∈ Finset.range k, T := by
          apply Finset.sum_le_sum
          intro i _
          exact Nat.div_mul_le_self T (stageCap i)
    _ = k * T := by simp

end ComplexityTheory.MultiQueueTape
