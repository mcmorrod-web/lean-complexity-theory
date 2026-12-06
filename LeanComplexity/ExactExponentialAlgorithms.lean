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
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Exponential Algorithms and the Pseudo-Polynomial Trap

`[PROVED → BARRIER]` Classical algorithmic theorems refuting two recurring fallacies catalogued
on Gerhard Woeginger's *P-versus-NP page*. Every theorem proved in this module is classical and
published; **nothing in this file makes any claim regarding `P` vs `NP`**.

1. **Fallacy 1 — "Exhaustive search (`n!` / `2^n`) is unavoidable for NP-complete problems"**
   (cf. Woeginger archive entries #22/#30/#79, #45, #96):
   * **Held–Karp (1962)** solves exact asymmetric TSP on `n + 1` cities via subset dynamic
     programming in `O(n² · 2^n)` DP transitions rather than `n!` exhaustive tour enumeration.
     We prove exact optimality (`heldKarpTSP_eq_optTSPCost`), bound the DP transition count by
     `heldKarpWork n = n * n * 2 ^ n`, and prove `heldKarp_beats_factorial` for all `n ≥ 8`.
   * **Horowitz–Sahni (1974)** solves exact Subset-Sum on `n` items via meet-in-the-middle:
     incremental sorted merging (`mergeAsc`) generates two sorted half-tables of exact sizes
     `2 ^ (n / 2)` and `2 ^ (n - n / 2)` in `O(2^(n/2))` list operations, followed by a linear
     two-pointer scan (`twoPointerSum`). We prove exact soundness and completeness
     (`mitmDecide_eq_true_iff`), exact table sizes (`mitm_table_size`), strict improvement over
     `2 ^ n` for `n ≥ 4` (`mitm_beats_exhaustive`), and the quadratic-root bound
     `(2^(n/2) + 2^(n - n/2))² ≤ 9 · 2^n` (`mitm_sqrt_savings`).

2. **Fallacy 2 — "Pseudo-polynomial time equals polynomial time"**
   (cf. Woeginger archive entries #16, #50, #54):
   * **Bellman (1957)** solves exact Subset-Sum via an `(n + 1) × (W + 1)` dynamic programming
     table (`bellmanTable`, `bellmanReachable_iff`). Although the table size `(n + 1) * (W + 1)`
     is polynomial in the numeric target `W`, we prove on the explicit binary-encoded trap family
     `trapWeights k = [2 ^ k]`, `trapTarget k = 2 ^ k + 1` that the input bit-length is linear
     in `k` (`trap_bitLen_linear`) while the Bellman table size exceeds `2 ^ k`
     (`trap_bellman_exp_in_bitLen`) and therefore outgrows every polynomial in the binary input
     length (`trap_beats_every_poly`).

## Model Scope and Epistemic Hygiene

* **Combinatorial work counts vs. Turing-machine step counts**: The work metrics analyzed here
  (`heldKarpTransitions`, `heldKarpWork`, half-table lengths `leftSums.length` / `rightSums.length`,
  two-pointer comparison counts `twoPointerSteps`, and DP cell counts `bellmanTableCells`) count
  abstract DP states/transitions, table entries, and list comparisons — **not** formal multi-tape
  Turing-machine time steps (which incur additional polynomial overhead in bit-length for
  arithmetic and table indexing).
* All results are classical (`[PROVED]`, `[BARRIER]` against the two informal proof strategies
  above) and carry zero implications for `P` vs `NP`.

## References

* M. Held and R. M. Karp, *A dynamic programming approach to sequencing problems*,
  J. SIAM 10(1):196–210, 1962.
* E. Horowitz and S. Sahni, *Computing partitions with applications to the knapsack problem*,
  J. ACM 21(2):277–292, 1974.
* R. Bellman, *Dynamic Programming*, Princeton University Press, 1957.
* G. J. Woeginger, *The P-versus-NP page*.
-/

@[expose] public section

namespace ComplexityTheory.ExactExponentialAlgorithms

/-! ## Part 1: Held–Karp (1962) Dynamic Programming for Asymmetric TSP -/

section HeldKarp

/-- Cost of an open walk starting at vertex `start : Fin (n + 1)` and visiting the non-start
vertices in `vs : List (Fin n)` (embedded via `Fin.succ`) in order. -/
def walkCostFrom {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℕ) (start : Fin (n + 1)) :
    List (Fin n) → ℕ
  | [] => 0
  | v :: vs => d start v.succ + walkCostFrom d v.succ vs

/-- Cost of a closed walk starting at `start`, visiting the vertices in `vs` in order, and
returning to `0`. -/
def cycleCostFrom {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℕ) (start : Fin (n + 1)) :
    List (Fin n) → ℕ
  | [] => d start 0
  | v :: vs => d start v.succ + cycleCostFrom d v.succ vs

/-- Tour cost of the Hamiltonian cycle `0 → (perm 0).succ → … → (perm (n-1)).succ → 0`. -/
def tourCost {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℕ) (perm : Equiv.Perm (Fin n)) : ℕ :=
  cycleCostFrom d 0 (List.ofFn perm)

/-- Exact optimal TSP tour cost over all `n!` Hamiltonian cycles rooted at vertex `0`. -/
def optTSPCost {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℕ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (fun perm : Equiv.Perm (Fin n) => tourCost d perm)

/-- Structurally recursive Held–Karp helper indexed by subset cardinality `k = S.card` (allowing
direct kernel reduction under `decide`). -/
def hkPathAux {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℕ) :
    ℕ → Finset (Fin n) → Fin n → ℕ
  | 0, _, _ => 0
  | k + 1, S, v =>
    let prev := S.erase v
    if hprev : prev.Nonempty then
      prev.inf' hprev (fun u => hkPathAux d k prev u + d u.succ v.succ)
    else
      d 0 v.succ

/-- Held–Karp dynamic programming table entry `hkPath d S v`: minimum cost of a simple path
starting at `0`, visiting every vertex in `S : Finset (Fin n)` exactly once, and ending at `v`.
Returns `0` outside the valid domain `v ∈ S`. -/
def hkPath {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℕ) (S : Finset (Fin n)) (v : Fin n) : ℕ :=
  if v ∈ S then hkPathAux d S.card S v else 0

/-- Held–Karp (1962) exact TSP algorithm: closes the optimal open path through all non-start
vertices back to vertex `0` (and returns `d 0 0` when `n = 0`). -/
def heldKarpTSP {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℕ) : ℕ :=
  match n with
  | 0 => d 0 0
  | _ + 1 =>
    Finset.univ.inf' Finset.univ_nonempty (fun v => hkPath d Finset.univ v + d v.succ 0)

private theorem walkCostFrom_append_pair {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℕ)
    (start : Fin (n + 1)) (ys : List (Fin n)) (u v : Fin n) :
    walkCostFrom d start (ys ++ [u, v]) =
      walkCostFrom d start (ys ++ [u]) + d u.succ v.succ := by
  induction ys generalizing start with
  | nil =>
    simp [walkCostFrom]
  | cons y ys ih =>
    simp [walkCostFrom, ih y.succ, Nat.add_assoc]

private theorem cycleCostFrom_append_singleton {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℕ)
    (start : Fin (n + 1)) (ys : List (Fin n)) (v : Fin n) :
    cycleCostFrom d start (ys ++ [v]) =
      walkCostFrom d start (ys ++ [v]) + d v.succ 0 := by
  induction ys generalizing start with
  | nil =>
    simp [cycleCostFrom, walkCostFrom]
  | cons y ys ih =>
    simp [cycleCostFrom, walkCostFrom, ih y.succ, Nat.add_assoc]

private theorem hkPath_singleton {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℕ) (v : Fin n) :
    hkPath d {v} v = d 0 v.succ := by
  simp [hkPath, hkPathAux]

private theorem hkPath_rec {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℕ)
    {S : Finset (Fin n)} {v : Fin n} (hv : v ∈ S) (hprev : (S.erase v).Nonempty) :
    hkPath d S v = (S.erase v).inf' hprev (fun u => hkPath d (S.erase v) u + d u.succ v.succ) := by
  have hcard : S.card = (S.erase v).card + 1 := (Finset.card_erase_add_one hv).symm
  rw [hkPath, if_pos hv, hcard, hkPathAux, dif_pos hprev]
  refine Finset.inf'_congr hprev rfl fun u hu => ?_
  rw [hkPath, if_pos hu]

private theorem toFinset_erase_of_nodup_append {α : Type*} [DecidableEq α]
    {init : List α} {v : α} (hnd : (init ++ [v]).Nodup) :
    (init ++ [v]).toFinset.erase v = init.toFinset := by
  have hv_not : v ∉ init := by
    rw [List.nodup_append] at hnd
    intro hv
    exact hnd.2.2 v hv v (List.mem_singleton_self v) rfl
  ext x
  simp only [Finset.mem_erase, List.mem_toFinset, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨hne, hx | rfl⟩
    · exact hx
    · exact absurd rfl hne
  · intro hx
    exact ⟨fun h => hv_not (h ▸ hx), Or.inl hx⟩

/-- Lower-bound half of Held–Karp optimality: every simple path through `S` ending at `v` has
cost at least `hkPath d S v`. -/
theorem hkPath_le_walkCost {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℕ) :
    ∀ (init : List (Fin n)) (v : Fin n),
      (init ++ [v]).Nodup →
      hkPath d (init ++ [v]).toFinset v ≤ walkCostFrom d 0 (init ++ [v]) := by
  intro init
  induction hlen : init.length using Nat.strong_induction_on generalizing init with
  | _ m ih =>
    intro v hnd
    rcases List.eq_nil_or_concat init with rfl | ⟨ys, u, rfl⟩
    · simp only [List.nil_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
      rw [hkPath_singleton]
      simp [walkCostFrom]
    · have hnd' : (ys ++ [u] ++ [v]).Nodup := by
        simpa [List.concat_eq_append] using hnd
      have hS_eq : (ys ++ [u] ++ [v]).toFinset.erase v = (ys ++ [u]).toFinset :=
        toFinset_erase_of_nodup_append (init := ys ++ [u]) hnd'
      have hv_mem : v ∈ (ys ++ [u] ++ [v]).toFinset := by simp
      have hu_mem : u ∈ (ys ++ [u] ++ [v]).toFinset.erase v := by
        rw [hS_eq]
        simp
      have hprev : ((ys ++ [u] ++ [v]).toFinset.erase v).Nonempty := ⟨u, hu_mem⟩
      have hnd_init : (ys ++ [u]).Nodup := (List.nodup_append.mp hnd').1
      have hlen_ys : ys.length < m := by
        have : (ys ++ [u]).length = m := by simpa [List.concat_eq_append] using hlen
        simp at this
        omega
      have hih := ih ys.length hlen_ys ys rfl u hnd_init
      have hstep :
          hkPath d (ys ++ [u] ++ [v]).toFinset v ≤
            hkPath d ((ys ++ [u] ++ [v]).toFinset.erase v) u + d u.succ v.succ := by
        rw [hkPath_rec d hv_mem hprev]
        exact Finset.inf'_le (fun w => hkPath d _ w + d w.succ v.succ) hu_mem
      rw [hS_eq] at hstep
      have hwalk :
          walkCostFrom d 0 (ys ++ [u] ++ [v]) =
            walkCostFrom d 0 (ys ++ [u]) + d u.succ v.succ := by
        simpa [List.append_assoc] using walkCostFrom_append_pair d 0 ys u v
      have hcost : walkCostFrom d 0 (List.concat ys u ++ [v]) =
          walkCostFrom d 0 (ys ++ [u]) + d u.succ v.succ := by
        simpa [List.concat_eq_append] using hwalk
      have hfin : (List.concat ys u ++ [v]).toFinset = (ys ++ [u] ++ [v]).toFinset := by
        simp [List.concat_eq_append]
      rw [hfin, hcost]
      omega

/-- Achievability half of Held–Karp optimality: for every `S` and `v ∈ S`, there exists a simple
path through `S` ending at `v` whose walk cost equals `hkPath d S v`. -/
theorem exists_path_eq_hkPath {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℕ) :
    ∀ (S : Finset (Fin n)) (v : Fin n), v ∈ S →
      ∃ init : List (Fin n),
        (init ++ [v]).Nodup ∧
        (init ++ [v]).toFinset = S ∧
        walkCostFrom d 0 (init ++ [v]) = hkPath d S v := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    intro v hv
    by_cases hprev : (S.erase v).Nonempty
    · rw [hkPath_rec d hv hprev]
      obtain ⟨u, hu_mem, hu_eq⟩ :=
        Finset.exists_mem_eq_inf' hprev (fun u => hkPath d (S.erase v) u + d u.succ v.succ)
      have hlt : (S.erase v).card < k := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hv
      obtain ⟨ys, hnd_ys, hfin_ys, hwalk_ys⟩ := ih (S.erase v).card hlt (S.erase v) rfl u hu_mem
      refine ⟨ys ++ [u], ?_, ?_, ?_⟩
      · have hv_not : v ∉ ys ++ [u] := by
          intro hmem
          have : v ∈ (ys ++ [u]).toFinset := List.mem_toFinset.mpr hmem
          rw [hfin_ys] at this
          exact (Finset.mem_erase.mp this).1 rfl
        rw [List.nodup_append]
        refine ⟨hnd_ys, List.nodup_singleton v, ?_⟩
        intro a ha b hb hab
        rw [List.mem_singleton.mp hb] at hab
        exact hv_not (hab ▸ ha)
      · ext x
        simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.mem_union, Finset.mem_singleton, hfin_ys, Finset.mem_erase]
        constructor
        · rintro (⟨_, hx⟩ | rfl)
          · exact hx
          · exact hv
        · intro hx
          by_cases hxv : x = v
          · exact Or.inr hxv
          · exact Or.inl ⟨hxv, hx⟩
      · have hwalk :
            walkCostFrom d 0 (ys ++ [u] ++ [v]) =
              walkCostFrom d 0 (ys ++ [u]) + d u.succ v.succ := by
          simpa [List.append_assoc] using walkCostFrom_append_pair d 0 ys u v
        rw [hwalk, hwalk_ys, hu_eq]
    · have hS_eq : S = {v} := by
        rw [Finset.not_nonempty_iff_eq_empty] at hprev
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          by_contra hne
          have : x ∈ S.erase v := Finset.mem_erase.mpr ⟨hne, hx⟩
          rw [hprev] at this
          exact Finset.notMem_empty x this
        · rintro rfl
          exact hv
      subst hS_eq
      refine ⟨[], by simp, by simp, ?_⟩
      rw [hkPath_singleton]
      simp [walkCostFrom]

private theorem perm_of_nodup_toFinset_univ {n : ℕ} (p : List (Fin n))
    (hnd : p.Nodup) (huniv : p.toFinset = Finset.univ) :
    ∃ perm : Equiv.Perm (Fin n), List.ofFn perm = p := by
  have hlen : p.length = n := by
    have h1 := List.toFinset_card_of_nodup hnd
    rw [huniv, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.symm
  let f : Fin n → Fin n := fun i => p[i.val]'(by rw [hlen]; exact i.isLt)
  have hfinj : Function.Injective f := by
    intro i j hij
    have hget : p[i.val]'(by rw [hlen]; exact i.isLt) = p[j.val]'(by rw [hlen]; exact j.isLt) := hij
    have heq := (List.Nodup.getElem_inj_iff hnd).mp hget
    exact Fin.ext heq
  let perm : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨perm, ?_⟩
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    simp [perm, f]

/-- `[PROVED]` **Held–Karp (1962) exact correctness**: for every `n` and every asymmetric cost
matrix `d : Fin (n + 1) → Fin (n + 1) → ℕ`, the Held–Karp DP computes the exact optimal TSP tour
cost over all `Equiv.Perm (Fin n)`. -/
theorem heldKarpTSP_eq_optTSPCost {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℕ) :
    heldKarpTSP d = optTSPCost d := by
  cases n with
  | zero =>
    simp [heldKarpTSP, optTSPCost, tourCost, cycleCostFrom]
  | succ m =>
    apply le_antisymm
    · -- `heldKarpTSP d ≤ optTSPCost d`
      unfold optTSPCost
      refine Finset.le_inf' Finset.univ_nonempty _ ?_
      intro perm _
      let p : List (Fin (m + 1)) := List.ofFn perm
      have hp_ne : p ≠ [] := by
        intro h
        have hlen : p.length = m + 1 := List.length_ofFn
        rw [h] at hlen
        simp at hlen
      rcases List.eq_nil_or_concat p with hp_nil | ⟨init, v, hp_eq⟩
      · exact absurd hp_nil hp_ne
      · have hp_eq' : p = init ++ [v] := by simpa [List.concat_eq_append] using hp_eq
        have hnd : (init ++ [v]).Nodup := by
          rw [← hp_eq']
          exact List.nodup_ofFn.mpr perm.injective
        have huniv : (init ++ [v]).toFinset = Finset.univ := by
          rw [← hp_eq']
          ext x
          simp only [List.mem_toFinset, Finset.mem_univ, iff_true, p, List.mem_ofFn]
          exact ⟨perm.symm x, perm.apply_symm_apply x⟩
        have hhk : hkPath d Finset.univ v ≤ walkCostFrom d 0 (init ++ [v]) := by
          rw [← huniv]
          exact hkPath_le_walkCost d init v hnd
        have hinf : heldKarpTSP d ≤ hkPath d Finset.univ v + d v.succ 0 := by
          change Finset.univ.inf' Finset.univ_nonempty
            (fun u : Fin (m + 1) => hkPath d Finset.univ u + d u.succ 0) ≤ _
          exact Finset.inf'_le (fun u => hkPath d Finset.univ u + d u.succ 0) (Finset.mem_univ v)
        have htour : tourCost d perm = walkCostFrom d 0 (init ++ [v]) + d v.succ 0 := by
          unfold tourCost
          change cycleCostFrom d 0 p = _
          rw [hp_eq', cycleCostFrom_append_singleton]
        rw [htour]
        omega
    · -- `optTSPCost d ≤ heldKarpTSP d`
      change optTSPCost d ≤
        Finset.univ.inf' Finset.univ_nonempty
          (fun v : Fin (m + 1) => hkPath d Finset.univ v + d v.succ 0)
      obtain ⟨v, _, hv_eq⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun v : Fin (m + 1) => hkPath d Finset.univ v + d v.succ 0)
      rw [hv_eq]
      obtain ⟨init, hnd, huniv, hwalk⟩ :=
        exists_path_eq_hkPath d Finset.univ v (Finset.mem_univ v)
      obtain ⟨perm, hperm⟩ := perm_of_nodup_toFinset_univ (init ++ [v]) hnd huniv
      have hle : optTSPCost d ≤ tourCost d perm :=
        Finset.inf'_le (fun q : Equiv.Perm (Fin (m + 1)) => tourCost d q) (Finset.mem_univ perm)
      have htour : tourCost d perm = hkPath d Finset.univ v + d v.succ 0 := by
        unfold tourCost
        rw [hperm, cycleCostFrom_append_singleton, hwalk]
      omega

/-- Exact count of Held–Karp DP transition evaluations `(S, v, u)` with `v ∈ S`, `u ∈ S \ {v}`. -/
def heldKarpTransitions (n : ℕ) : ℕ :=
  ∑ S : Finset (Fin n), S.card * (S.card - 1)

/-- Standard upper bound `n² · 2^n` on the Held–Karp DP state/transition work. -/
def heldKarpWork (n : ℕ) : ℕ :=
  n * n * 2 ^ n

/-- The exact number of Held–Karp DP transitions is bounded above by `heldKarpWork n = n² · 2^n`. -/
theorem heldKarpTransitions_le_heldKarpWork (n : ℕ) :
    heldKarpTransitions n ≤ heldKarpWork n := by
  unfold heldKarpTransitions heldKarpWork
  calc
    ∑ S : Finset (Fin n), S.card * (S.card - 1)
        ≤ ∑ _S : Finset (Fin n), n * n := by
          refine Finset.sum_le_sum fun S _ => ?_
          have hcard : S.card ≤ n := by
            simpa using Finset.card_le_univ S
          exact Nat.mul_le_mul hcard (Nat.le_trans (Nat.sub_le _ 1) hcard)
    _ = Fintype.card (Finset (Fin n)) * (n * n) := by
          simp [Finset.sum_const]
    _ = 2 ^ n * (n * n) := by
          simp
    _ = n * n * 2 ^ n := Nat.mul_comm _ _

/-- `[PROVED → BARRIER]` For all `n ≥ 8`, Held–Karp's `n² · 2^n` DP transition bound strictly
beats `n!` exhaustive Hamiltonian-tour enumeration (refuting claims that `Ω(n!)` tour
enumeration is necessary for exact TSP). -/
theorem heldKarp_beats_factorial : ∀ n ≥ 8, n * n * 2 ^ n < Nat.factorial n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    decide
  | succ k hk ih =>
    have hquad : 2 * (k + 1) ≤ k * k := by nlinarith
    have hmul : (k + 1) * (2 * (k + 1)) * 2 ^ k ≤ (k + 1) * (k * k) * 2 ^ k :=
      Nat.mul_le_mul_right (2 ^ k) (Nat.mul_le_mul_left (k + 1) hquad)
    have hstep : (k + 1) * (k + 1) * 2 ^ (k + 1) = (k + 1) * (2 * (k + 1)) * 2 ^ k := by
      ring
    have hlt : (k + 1) * (k * k * 2 ^ k) < (k + 1) * Nat.factorial k :=
      Nat.mul_lt_mul_of_pos_left ih (Nat.succ_pos k)
    rw [Nat.factorial_succ]
    calc
      (k + 1) * (k + 1) * 2 ^ (k + 1)
          = (k + 1) * (2 * (k + 1)) * 2 ^ k := hstep
      _ ≤ (k + 1) * (k * k) * 2 ^ k := hmul
      _ = (k + 1) * (k * k * 2 ^ k) := by ring
      _ < (k + 1) * Nat.factorial k := hlt

/-- The threshold `n = 8` in `heldKarp_beats_factorial` is tight: at `n = 7`, `7² · 2⁷ = 6272 > 5040 = 7!`. -/
theorem heldKarp_beats_factorial_sharp : ¬ (7 * 7 * 2 ^ 7 < Nat.factorial 7) := by
  decide

/-- Concrete 4-city (`n = 3`) asymmetric TSP instance where greedy nearest-neighbor (`0→1→2→3→0`,
cost `55`) is strictly suboptimal compared to the unique optimal tour `0→2→1→3→0` (cost `10`). -/
def tspWitnessCost : Fin 4 → Fin 4 → ℕ
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨0, _⟩, ⟨2, _⟩ => 4
  | ⟨0, _⟩, ⟨3, _⟩ => 10
  | ⟨1, _⟩, ⟨0, _⟩ => 10
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨2, _⟩ => 2
  | ⟨1, _⟩, ⟨3, _⟩ => 3
  | ⟨2, _⟩, ⟨0, _⟩ => 10
  | ⟨2, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => 0
  | ⟨2, _⟩, ⟨3, _⟩ => 50
  | ⟨3, _⟩, ⟨0, _⟩ => 2
  | ⟨3, _⟩, ⟨1, _⟩ => 10
  | ⟨3, _⟩, ⟨2, _⟩ => 10
  | ⟨3, _⟩, ⟨3, _⟩ => 0

theorem tspWitness_asymmetric : tspWitnessCost 0 1 ≠ tspWitnessCost 1 0 := by
  decide

theorem tspWitness_heldKarp_eq_opt :
    heldKarpTSP tspWitnessCost = optTSPCost tspWitnessCost := by
  decide

theorem tspWitness_opt_eq_ten : heldKarpTSP tspWitnessCost = 10 := by
  decide

theorem tspWitness_greedy_eq_55 : tourCost tspWitnessCost (Equiv.refl (Fin 3)) = 55 := by
  decide

end HeldKarp

/-! ## Part 2: Horowitz–Sahni (1974) Meet-in-the-Middle for Subset-Sum -/

section HorowitzSahni

/-- Subset-Sum decision predicate over `n` weights `w : Fin n → ℕ`. -/
def SubsetSum {n : ℕ} (w : Fin n → ℕ) (target : ℕ) : Prop :=
  ∃ S : Finset (Fin n), (∑ i ∈ S, w i) = target

/-- Fuel-indexed structurally recursive linear merge of two ascending lists of natural numbers. -/
def mergeAscFuel : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | k + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeAscFuel k xs (y :: ys)
    else y :: mergeAscFuel k (x :: xs) ys

/-- Linear merge of two ascending lists (structurally recursive via `xs.length + ys.length`
fuel, so directly kernel-reducible under `decide`). -/
def mergeAsc (xs ys : List ℕ) : List ℕ :=
  mergeAscFuel (xs.length + ys.length) xs ys

/-- All `2^k` subset sums of a weight list `xs` of length `k`, maintained in non-decreasing order
via incremental linear merge (`O(2^k)` total list operations). -/
def allSubsetSums : List ℕ → List ℕ
  | [] => [0]
  | x :: xs =>
    let rest := allSubsetSums xs
    mergeAsc rest (rest.map (· + x))

/-- Left half of weights (`i < n / 2`). -/
def leftWeights {n : ℕ} (w : Fin n → ℕ) : List ℕ :=
  List.ofFn (fun i : Fin (n / 2) => w ⟨i.val, by omega⟩)

/-- Right half of weights (`n / 2 ≤ i < n`). -/
def rightWeights {n : ℕ} (w : Fin n → ℕ) : List ℕ :=
  List.ofFn (fun j : Fin (n - n / 2) => w ⟨n / 2 + j.val, by omega⟩)

/-- Sorted left half-table of all `2 ^ (n / 2)` subset sums. -/
def leftSums {n : ℕ} (w : Fin n → ℕ) : List ℕ :=
  allSubsetSums (leftWeights w)

/-- Sorted right half-table of all `2 ^ (n - n / 2)` subset sums. -/
def rightSums {n : ℕ} (w : Fin n → ℕ) : List ℕ :=
  allSubsetSums (rightWeights w)

/-- Fuel-indexed structurally recursive two-pointer scan on an ascending list `a` and a descending
list `b` searching for a pair `(x, y)` with `x + y = target`. -/
def twoPointerSumFuel (target : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => false
  | _ + 1, _, [] => false
  | k + 1, x :: xs, y :: ys =>
    if x + y == target then true
    else if x + y < target then twoPointerSumFuel target k xs (y :: ys)
    else twoPointerSumFuel target k (x :: xs) ys

/-- Linear-time two-pointer search on an ascending list `a` and a descending list `b`. -/
def twoPointerSum (target : ℕ) (a b : List ℕ) : Bool :=
  twoPointerSumFuel target (a.length + b.length) a b

/-- Exact number of comparison steps executed by `twoPointerSumFuel`. -/
def twoPointerStepsFuel (target : ℕ) : ℕ → List ℕ → List ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, [], _ => 0
  | _ + 1, _, [] => 0
  | k + 1, x :: xs, y :: ys =>
    if x + y == target then 1
    else if x + y < target then 1 + twoPointerStepsFuel target k xs (y :: ys)
    else 1 + twoPointerStepsFuel target k (x :: xs) ys

/-- Exact number of comparison steps executed by `twoPointerSum`. -/
def twoPointerSteps (target : ℕ) (a b : List ℕ) : ℕ :=
  twoPointerStepsFuel target (a.length + b.length) a b

/-- Horowitz–Sahni (1974) meet-in-the-middle Subset-Sum decider: builds the ascending half-tables
`leftSums w` and `rightSums w` via incremental merge, reverses the right half to descending order,
and runs the linear two-pointer scan `twoPointerSum`. -/
def mitmDecide {n : ℕ} (w : Fin n → ℕ) (target : ℕ) : Bool :=
  twoPointerSum target (leftSums w) (rightSums w).reverse

private theorem mergeAscFuel_length (k : ℕ) :
    ∀ xs ys : List ℕ, (mergeAscFuel k xs ys).length = xs.length + ys.length := by
  induction k with
  | zero =>
    intro xs ys
    simp [mergeAscFuel]
  | succ k ih =>
    intro xs ys
    cases xs with
    | nil => simp [mergeAscFuel]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeAscFuel]
      | cons y ys =>
        unfold mergeAscFuel
        split_ifs
        · simp [ih xs (y :: ys)]; omega
        · simp [ih (x :: xs) ys]; omega

private theorem mem_mergeAscFuel (k : ℕ) :
    ∀ (xs ys : List ℕ) (z : ℕ), z ∈ mergeAscFuel k xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  induction k with
  | zero =>
    intro xs ys z
    simp [mergeAscFuel]
  | succ k ih =>
    intro xs ys z
    cases xs with
    | nil => simp [mergeAscFuel]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeAscFuel]
      | cons y ys =>
        unfold mergeAscFuel
        split_ifs
        · simp only [List.mem_cons, ih xs (y :: ys)]
          tauto
        · simp only [List.mem_cons, ih (x :: xs) ys]
          tauto

private theorem pairwise_mergeAscFuel (k : ℕ) :
    ∀ (xs ys : List ℕ), xs.length + ys.length ≤ k →
      xs.Pairwise (· ≤ ·) → ys.Pairwise (· ≤ ·) →
      (mergeAscFuel k xs ys).Pairwise (· ≤ ·) := by
  induction k with
  | zero =>
    intro xs ys hlen hxs hys
    have hxs0 : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hys0 : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hxs0; subst hys0
    simp [mergeAscFuel]
  | succ k ih =>
    intro xs ys hlen hxs hys
    cases xs with
    | nil => simpa [mergeAscFuel] using hys
    | cons x xs =>
      cases ys with
      | nil => simpa [mergeAscFuel] using hxs
      | cons y ys =>
        have hxs' := List.pairwise_cons.mp hxs
        have hys' := List.pairwise_cons.mp hys
        unfold mergeAscFuel
        split_ifs with hxy
        · rw [List.pairwise_cons]
          refine ⟨?_, ih xs (y :: ys) (by simp at hlen ⊢; omega) hxs'.2 hys⟩
          intro z hz
          rw [mem_mergeAscFuel] at hz
          rcases hz with hzx | hzy
          · exact hxs'.1 z hzx
          · rcases List.mem_cons.mp hzy with rfl | hzy'
            · exact hxy
            · exact le_trans hxy (hys'.1 z hzy')
        · rw [List.pairwise_cons]
          refine ⟨?_, ih (x :: xs) ys (by simp at hlen ⊢; omega) hxs hys'.2⟩
          intro z hz
          rw [mem_mergeAscFuel] at hz
          rcases hz with hzx | hzy
          · rcases List.mem_cons.mp hzx with rfl | hzx'
            · omega
            · exact le_trans (by omega) (hxs'.1 z hzx')
          · exact hys'.1 z hzy

theorem allSubsetSums_length (xs : List ℕ) :
    (allSubsetSums xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => simp [allSubsetSums]
  | cons x xs ih =>
    simp [allSubsetSums, mergeAsc, mergeAscFuel_length, ih, Nat.pow_succ, Nat.mul_two]

private theorem allSubsetSums_pairwise (xs : List ℕ) :
    (allSubsetSums xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [allSubsetSums]
  | cons x xs ih =>
    simp only [allSubsetSums, mergeAsc]
    refine pairwise_mergeAscFuel _ _ _ (le_refl _) ih ?_
    rw [List.pairwise_map]
    exact ih.imp (fun h => Nat.add_le_add_right h x)

private theorem leftWeights_length {n : ℕ} (w : Fin n → ℕ) :
    (leftWeights w).length = n / 2 := by
  simp [leftWeights]

private theorem rightWeights_length {n : ℕ} (w : Fin n → ℕ) :
    (rightWeights w).length = n - n / 2 := by
  simp [rightWeights]

/-- Exact sizes of the two Horowitz–Sahni half-tables. -/
theorem mitm_table_size {n : ℕ} (w : Fin n → ℕ) :
    (leftSums w).length = 2 ^ (n / 2) ∧ (rightSums w).length = 2 ^ (n - n / 2) := by
  simp [leftSums, rightSums, leftWeights_length, rightWeights_length, allSubsetSums_length]

private theorem twoPointerStepsFuel_le (target : ℕ) (k : ℕ) :
    ∀ a b : List ℕ, twoPointerStepsFuel target k a b ≤ a.length + b.length := by
  induction k with
  | zero =>
    intro a b
    simp [twoPointerStepsFuel]
  | succ k ih =>
    intro a b
    cases a with
    | nil => simp [twoPointerStepsFuel]
    | cons x xs =>
      cases b with
      | nil => simp [twoPointerStepsFuel]
      | cons y ys =>
        unfold twoPointerStepsFuel
        split_ifs
        · simp; omega
        · have h := ih xs (y :: ys)
          simp only [List.length_cons] at h ⊢
          omega
        · have h := ih (x :: xs) ys
          simp only [List.length_cons] at h ⊢
          omega

/-- The two-pointer merge inspects at most `a.length + b.length` pairs. -/
theorem twoPointerSteps_le (target : ℕ) (a b : List ℕ) :
    twoPointerSteps target a b ≤ a.length + b.length :=
  twoPointerStepsFuel_le target (a.length + b.length) a b

private theorem mem_allSubsetSums_iff (xs : List ℕ) (s : ℕ) :
    s ∈ allSubsetSums xs ↔ ∃ S : Finset (Fin xs.length), (∑ i ∈ S, xs[i]) = s := by
  induction xs generalizing s with
  | nil =>
    simp only [allSubsetSums, List.mem_singleton, List.length_nil]
    constructor
    · rintro rfl
      exact ⟨∅, by simp⟩
    · rintro ⟨S, hS⟩
      have hS0 : S = ∅ := by
        ext i
        exact Fin.elim0 i
      subst hS0
      simpa using hS.symm
  | cons x xs ih =>
    simp only [allSubsetSums, mergeAsc, mem_mergeAscFuel, List.mem_map, ih]
    constructor
    · rintro (⟨S, hS⟩ | ⟨t, ⟨S, hS⟩, rfl⟩)
      · refine ⟨S.map (Fin.succEmb xs.length), ?_⟩
        rw [Finset.sum_map]
        exact hS
      · refine ⟨insert 0 (S.map (Fin.succEmb xs.length)), ?_⟩
        have h0 : (0 : Fin (xs.length + 1)) ∉ S.map (Fin.succEmb xs.length) := by
          simp [Fin.succEmb]
        have hins := Finset.sum_insert (f := fun j : Fin (xs.length + 1) => (x :: xs)[j.val]) h0
        change ∑ j ∈ insert 0 (S.map (Fin.succEmb xs.length)), (x :: xs)[j.val] = t + x
        rw [hins, Finset.sum_map]
        have htail : ∑ i ∈ S, (x :: xs)[(Fin.succEmb xs.length i).val] = t := by
          simpa [Fin.succEmb] using hS
        rw [htail]
        simp [Nat.add_comm]
    · rintro ⟨S, hS⟩
      let S' : Finset (Fin xs.length) :=
        Finset.univ.filter (fun i : Fin xs.length => i.succ ∈ S)
      have hmap : S'.map (Fin.succEmb xs.length) = S.erase 0 := by
        ext j
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.succEmb, Function.Embedding.coeFn_mk, Finset.mem_erase, S']
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨Fin.succ_ne_zero i, hi⟩
        · rintro ⟨hne, hj⟩
          refine ⟨j.pred hne, ?_, Fin.succ_pred j hne⟩
          simpa [Fin.succ_pred] using hj
      by_cases h0 : (0 : Fin (xs.length + 1)) ∈ S
      · right
        refine ⟨∑ i ∈ S', xs[i], ⟨S', rfl⟩, ?_⟩
        have hsum :
            ∑ j ∈ S, (x :: xs)[j] = x + ∑ j ∈ S.erase 0, (x :: xs)[j] := by
          have := Finset.add_sum_erase S (fun j : Fin (xs.length + 1) => (x :: xs)[j]) h0
          simpa using this.symm
        rw [← hmap, Finset.sum_map] at hsum
        have htail : ∑ i ∈ S', (x :: xs)[Fin.succEmb xs.length i] = ∑ i ∈ S', xs[i] := rfl
        rw [htail] at hsum
        omega
      · left
        refine ⟨S', ?_⟩
        have herase : S.erase 0 = S := Finset.erase_eq_of_notMem h0
        rw [herase] at hmap
        rw [← hmap, Finset.sum_map] at hS
        exact hS

private theorem twoPointerSumFuel_eq_true_iff (target : ℕ) (k : ℕ) :
    ∀ (a b : List ℕ), a.length + b.length ≤ k →
      a.Pairwise (· ≤ ·) → b.Pairwise (· ≥ ·) →
      (twoPointerSumFuel target k a b = true ↔ ∃ x ∈ a, ∃ y ∈ b, x + y = target) := by
  induction k with
  | zero =>
    intro a b hlen _ _
    have ha0 : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha0
    simp [twoPointerSumFuel]
  | succ k ih =>
    intro a b hlen ha hb
    cases a with
    | nil => simp [twoPointerSumFuel]
    | cons x xs =>
      cases b with
      | nil => simp [twoPointerSumFuel]
      | cons y ys =>
        have ha' : (∀ x' ∈ xs, x ≤ x') ∧ xs.Pairwise (· ≤ ·) := List.pairwise_cons.mp ha
        have hb' : (∀ y' ∈ ys, y ≥ y') ∧ ys.Pairwise (· ≥ ·) := List.pairwise_cons.mp hb
        unfold twoPointerSumFuel
        by_cases heq : x + y = target
        · simp only [heq, beq_self_eq_true, ↓reduceIte, true_iff]
          exact ⟨x, List.mem_cons_self, y, List.mem_cons_self, heq⟩
        · have hbeq : (x + y == target) = false := beq_false_of_ne heq
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : x + y < target
          · simp only [hlt, ↓reduceIte]
            rw [ih xs (y :: ys) (by simp at hlen ⊢; omega) ha'.2 hb]
            constructor
            · rintro ⟨u, hu, v, hv, huv⟩
              exact ⟨u, List.mem_cons_of_mem x hu, v, hv, huv⟩
            · rintro ⟨u, hu, v, hv, huv⟩
              rcases List.mem_cons.mp hu with rfl | hu'
              · rcases List.mem_cons.mp hv with rfl | hv'
                · omega
                · have := hb'.1 v hv'
                  omega
              · exact ⟨u, hu', v, hv, huv⟩
          · simp only [hlt, ↓reduceIte]
            rw [ih (x :: xs) ys (by simp at hlen ⊢; omega) ha hb'.2]
            constructor
            · rintro ⟨u, hu, v, hv, huv⟩
              exact ⟨u, hu, v, List.mem_cons_of_mem y hv, huv⟩
            · rintro ⟨u, hu, v, hv, huv⟩
              rcases List.mem_cons.mp hv with rfl | hv'
              · rcases List.mem_cons.mp hu with rfl | hu'
                · omega
                · have := ha'.1 u hu'
                  omega
              · exact ⟨u, hu, v, hv', huv⟩

private theorem subsetSum_iff_split {n : ℕ} (w : Fin n → ℕ) (target : ℕ) :
    (∃ S : Finset (Fin n), (∑ i ∈ S, w i) = target) ↔
      ∃ a ∈ leftSums w, ∃ b ∈ rightSums w, a + b = target := by
  let leftEmb : Fin (n / 2) ↪ Fin n :=
    ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let rightEmb : Fin (n - n / 2) ↪ Fin n :=
    ⟨fun j => ⟨n / 2 + j.val, by omega⟩, fun i j h => Fin.ext (by
      have hv : n / 2 + i.val = n / 2 + j.val := congrArg Fin.val h
      omega)⟩
  let castL : Fin (n / 2) ↪ Fin (leftWeights w).length :=
    (Fin.castOrderIso (leftWeights_length w).symm).toEmbedding
  let castR : Fin (n - n / 2) ↪ Fin (rightWeights w).length :=
    (Fin.castOrderIso (rightWeights_length w).symm).toEmbedding
  let uncastL : Fin (leftWeights w).length ↪ Fin (n / 2) :=
    (Fin.castOrderIso (leftWeights_length w)).toEmbedding
  let uncastR : Fin (rightWeights w).length ↪ Fin (n - n / 2) :=
    (Fin.castOrderIso (rightWeights_length w)).toEmbedding
  have hdisj : ∀ (SL : Finset (Fin (n / 2))) (SR : Finset (Fin (n - n / 2))),
      Disjoint (SL.map leftEmb) (SR.map rightEmb) := by
    intro SL SR
    rw [Finset.disjoint_left]
    intro x hxL hxR
    rcases Finset.mem_map.mp hxL with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hxR with ⟨j, _, hj⟩
    have hv : n / 2 + j.val = i.val := congrArg Fin.val hj
    omega
  constructor
  · rintro ⟨S, hS⟩
    let SL : Finset (Fin (n / 2)) := Finset.univ.filter (fun i => leftEmb i ∈ S)
    let SR : Finset (Fin (n - n / 2)) := Finset.univ.filter (fun j => rightEmb j ∈ S)
    have hunion : SL.map leftEmb ∪ SR.map rightEmb = S := by
      ext x
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        SL, SR]
      constructor
      · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> assumption
      · intro hx
        by_cases hlt : x.val < n / 2
        · left
          refine ⟨⟨x.val, hlt⟩, ?_, Fin.ext rfl⟩
          have hxe : leftEmb ⟨x.val, hlt⟩ = x := Fin.ext rfl
          rwa [hxe]
        · right
          have hxe : rightEmb ⟨x.val - n / 2, by omega⟩ = x := by
            apply Fin.ext
            show n / 2 + (x.val - n / 2) = x.val
            omega
          refine ⟨⟨x.val - n / 2, by omega⟩, ?_, hxe⟩
          rwa [hxe]
    have hsum : (∑ i ∈ SL, w (leftEmb i)) + (∑ j ∈ SR, w (rightEmb j)) = target := by
      have h1 : ∑ x ∈ S, w x = (∑ x ∈ SL.map leftEmb, w x) + ∑ x ∈ SR.map rightEmb, w x := by
        rw [← hunion, Finset.sum_union (hdisj SL SR)]
      rw [Finset.sum_map, Finset.sum_map] at h1
      omega
    refine ⟨∑ i ∈ SL, w (leftEmb i), ?_, ∑ j ∈ SR, w (rightEmb j), ?_, hsum⟩
    · rw [leftSums, mem_allSubsetSums_iff]
      refine ⟨SL.map castL, ?_⟩
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (leftWeights w)[(castL i).val] = w (leftEmb i)
      simp only [leftWeights, List.getElem_ofFn]
      exact congrArg w (Fin.ext rfl)
    · rw [rightSums, mem_allSubsetSums_iff]
      refine ⟨SR.map castR, ?_⟩
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (rightWeights w)[(castR j).val] = w (rightEmb j)
      simp only [rightWeights, List.getElem_ofFn]
      exact congrArg w (Fin.ext rfl)
  · rintro ⟨a, ha, b, hb, hab⟩
    rw [leftSums, mem_allSubsetSums_iff] at ha
    rw [rightSums, mem_allSubsetSums_iff] at hb
    rcases ha with ⟨SL', hSL'⟩
    rcases hb with ⟨SR', hSR'⟩
    let SL : Finset (Fin (n / 2)) := SL'.map uncastL
    let SR : Finset (Fin (n - n / 2)) := SR'.map uncastR
    have hL : ∑ x ∈ SL.map leftEmb, w x = a := by
      rw [Finset.sum_map, ← hSL']
      dsimp [SL]
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      change w (leftEmb (uncastL i)) = (leftWeights w)[i.val]
      simp only [leftWeights, List.getElem_ofFn]
      exact congrArg w (Fin.ext rfl)
    have hR : ∑ x ∈ SR.map rightEmb, w x = b := by
      rw [Finset.sum_map, ← hSR']
      dsimp [SR]
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ => ?_
      change w (rightEmb (uncastR j)) = (rightWeights w)[j.val]
      simp only [rightWeights, List.getElem_ofFn]
      exact congrArg w (Fin.ext rfl)
    refine ⟨SL.map leftEmb ∪ SR.map rightEmb, ?_⟩
    rw [Finset.sum_union (hdisj SL SR), hL, hR, hab]

/-- `[PROVED]` **Horowitz–Sahni (1974) exact correctness**: `mitmDecide w target = true` if and
only if there exists a subset `S : Finset (Fin n)` with sum `target`. -/
theorem mitmDecide_eq_true_iff {n : ℕ} (w : Fin n → ℕ) (target : ℕ) :
    mitmDecide w target = true ↔ ∃ S : Finset (Fin n), (∑ i ∈ S, w i) = target := by
  unfold mitmDecide twoPointerSum
  have hL_sorted : (leftSums w).Pairwise (· ≤ ·) := allSubsetSums_pairwise (leftWeights w)
  have hR_sorted : (rightSums w).reverse.Pairwise (· ≥ ·) := by
    rw [List.pairwise_reverse]
    exact (allSubsetSums_pairwise (rightWeights w)).imp (fun h => h)
  rw [twoPointerSumFuel_eq_true_iff target _ _ _ (le_refl _) hL_sorted hR_sorted,
    subsetSum_iff_split]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨a, ha, b, List.mem_reverse.mp hb, hab⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨a, ha, b, List.mem_reverse.mpr hb, hab⟩

/-- `[PROVED → BARRIER]` For all `n ≥ 4`, the combined Horowitz–Sahni table size
`2^(n/2) + 2^(n - n/2)` is strictly smaller than `2^n` exhaustive subset enumeration. -/
theorem mitm_beats_exhaustive : ∀ n ≥ 4, 2 ^ (n / 2) + 2 ^ (n - n / 2) < 2 ^ n := by
  intro n hn
  have h1 : n / 2 ≤ n - 2 := by omega
  have h2 : n - n / 2 ≤ n - 2 := by omega
  have hp1 : 2 ^ (n / 2) ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) h1
  have hp2 : 2 ^ (n - n / 2) ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) h2
  have hpow : 2 ^ (n - 2) + 2 ^ (n - 2) < 2 ^ n := by
    have heq : n = (n - 2) + 2 := by omega
    conv_rhs => rw [heq]
    have hpos : 0 < 2 ^ (n - 2) := Nat.pow_pos (by omega)
    rw [Nat.pow_add]
    omega
  omega

/-- `[PROVED]` Square-root savings bound: `(2^(n/2) + 2^(n - n/2))² ≤ 9 · 2^n` for all `n`. -/
theorem mitm_sqrt_savings (n : ℕ) : (2 ^ (n / 2) + 2 ^ (n - n / 2)) ^ 2 ≤ 9 * 2 ^ n := by
  have h1 : n - n / 2 ≤ n / 2 + 1 := by omega
  have hp1 : 2 ^ (n - n / 2) ≤ 2 ^ (n / 2 + 1) := Nat.pow_le_pow_right (by omega) h1
  have hsum : 2 ^ (n / 2) + 2 ^ (n - n / 2) ≤ 3 * 2 ^ (n / 2) := by
    rw [Nat.pow_succ] at hp1
    omega
  have hsq : (2 ^ (n / 2) + 2 ^ (n - n / 2)) ^ 2 ≤ (3 * 2 ^ (n / 2)) ^ 2 :=
    Nat.pow_le_pow_left hsum 2
  have hmul : (3 * 2 ^ (n / 2)) ^ 2 = 9 * 2 ^ (2 * (n / 2)) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm (n / 2) 2]
    norm_num
  have hle : 2 * (n / 2) ≤ n := by omega
  have hp2 : 2 ^ (2 * (n / 2)) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hle
  calc
    (2 ^ (n / 2) + 2 ^ (n - n / 2)) ^ 2
        ≤ (3 * 2 ^ (n / 2)) ^ 2 := hsq
    _ = 9 * 2 ^ (2 * (n / 2)) := hmul
    _ ≤ 9 * 2 ^ n := Nat.mul_le_mul_left 9 hp2

/-- Concrete `n = 6` Subset-Sum witness weights `{3, 7, 11, 17, 23, 31}`. -/
def mitmWitnessWeights : Fin 6 → ℕ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 7
  | ⟨2, _⟩ => 11
  | ⟨3, _⟩ => 17
  | ⟨4, _⟩ => 23
  | ⟨5, _⟩ => 31

theorem mitmWitness_sat_decide : mitmDecide mitmWitnessWeights 41 = true := by
  decide

theorem mitmWitness_sat : SubsetSum mitmWitnessWeights 41 :=
  (mitmDecide_eq_true_iff mitmWitnessWeights 41).mp mitmWitness_sat_decide

theorem mitmWitness_unsat_decide : mitmDecide mitmWitnessWeights 15 = false := by
  decide

theorem mitmWitness_unsat : ¬ SubsetSum mitmWitnessWeights 15 := by
  intro h
  have ht := (mitmDecide_eq_true_iff mitmWitnessWeights 15).mpr h
  rw [mitmWitness_unsat_decide] at ht
  exact Bool.false_ne_true ht

end HorowitzSahni

/-! ## Part 3: Bellman (1957) Pseudo-Polynomial DP and the Bit-Length Trap -/

section BellmanTrap

/-- Initial DP row of length `W + 1`: only sum `0` is reachable from the empty weight list. -/
def initRow (W : ℕ) : List Bool :=
  true :: List.replicate W false

/-- One Bellman DP transition row for weight `x`: sum `s ≤ W` is reachable iff `s` was already
reachable or `x ≤ s` and `s - x` was reachable. -/
def bellmanStep (W : ℕ) (dp : List Bool) (x : ℕ) : List Bool :=
  List.ofFn (fun s : Fin (W + 1) =>
    dp.getD s.val false || (decide (x ≤ s.val) && dp.getD (s.val - x) false))

/-- Bellman (1957) dynamic programming final row of length `W + 1`, computed across `w.length + 1`
rows of width `W + 1`. -/
def bellmanTable : List ℕ → ℕ → List Bool
  | [], W => initRow W
  | x :: xs, W => bellmanStep W (bellmanTable xs W) x

/-- Bellman Subset-Sum decision output: entry `W` of `bellmanTable w W`. -/
def bellmanReachable (w : List ℕ) (W : ℕ) : Bool :=
  (bellmanTable w W).getD W false

theorem bellmanTable_length (w : List ℕ) (W : ℕ) :
    (bellmanTable w W).length = W + 1 := by
  cases w with
  | nil => simp [bellmanTable, initRow]
  | cons x xs => simp [bellmanTable, bellmanStep]

private theorem getD_initRow (W s : ℕ) (hs : s ≤ W) :
    (initRow W).getD s false = true ↔ s = 0 := by
  cases s with
  | zero => simp [initRow]
  | succ k =>
    have hk : k < W := by omega
    simp [initRow, List.getD, hk]

private theorem getD_bellmanStep (W s x : ℕ) (dp : List Bool) (hs : s ≤ W) :
    (bellmanStep W dp x).getD s false = true ↔
      dp.getD s false = true ∨ (x ≤ s ∧ dp.getD (s - x) false = true) := by
  have hlt : s < (bellmanStep W dp x).length := by
    simp [bellmanStep]
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hget :
      (bellmanStep W dp x)[s]'hlt =
        (dp.getD s false || (decide (x ≤ s) && dp.getD (s - x) false)) := by
    simp only [bellmanStep, List.getElem_ofFn]
  rw [hget]
  simp [Bool.or_eq_true, Bool.and_eq_true]

theorem bellmanTable_getD_iff (w : List ℕ) (W : ℕ) :
    ∀ s ≤ W, (bellmanTable w W).getD s false = true ↔
      ∃ sub : Finset (Fin w.length), (∑ i ∈ sub, w[i]) = s := by
  induction w with
  | nil =>
    intro s hs
    rw [bellmanTable, getD_initRow W s hs]
    constructor
    · rintro rfl
      exact ⟨∅, by simp⟩
    · rintro ⟨sub, hsub⟩
      have h0 : sub = ∅ := by
        ext i
        exact Fin.elim0 i
      subst h0
      simpa using hsub.symm
  | cons x xs ih =>
    intro s hs
    rw [bellmanTable, getD_bellmanStep W s x (bellmanTable xs W) hs]
    rw [ih s hs, ih (s - x) (Nat.le_trans (Nat.sub_le s x) hs)]
    constructor
    · rintro (⟨sub, hsub⟩ | ⟨hx, sub, hsub⟩)
      · refine ⟨sub.map (Fin.succEmb xs.length), ?_⟩
        rw [Finset.sum_map]
        exact hsub
      · refine ⟨insert 0 (sub.map (Fin.succEmb xs.length)), ?_⟩
        have h0 : (0 : Fin (xs.length + 1)) ∉ sub.map (Fin.succEmb xs.length) := by
          simp [Fin.succEmb]
        have hins := Finset.sum_insert (f := fun j : Fin (xs.length + 1) => (x :: xs)[j.val]) h0
        change ∑ j ∈ insert 0 (sub.map (Fin.succEmb xs.length)), (x :: xs)[j.val] = s
        rw [hins, Finset.sum_map]
        have htail : ∑ i ∈ sub, (x :: xs)[(Fin.succEmb xs.length i).val] = s - x := by
          simpa [Fin.succEmb] using hsub
        rw [htail]
        simp only [Fin.val_zero, List.getElem_cons_zero]
        omega
    · rintro ⟨sub, hsub⟩
      let sub' : Finset (Fin xs.length) :=
        Finset.univ.filter (fun i : Fin xs.length => i.succ ∈ sub)
      have hmap : sub'.map (Fin.succEmb xs.length) = sub.erase 0 := by
        ext j
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.succEmb, Function.Embedding.coeFn_mk, Finset.mem_erase, sub']
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨Fin.succ_ne_zero i, hi⟩
        · rintro ⟨hne, hj⟩
          refine ⟨j.pred hne, ?_, Fin.succ_pred j hne⟩
          simpa [Fin.succ_pred] using hj
      by_cases h0 : (0 : Fin (xs.length + 1)) ∈ sub
      · right
        have hsum :
            ∑ j ∈ sub, (x :: xs)[j] = x + ∑ j ∈ sub.erase 0, (x :: xs)[j] := by
          have := Finset.add_sum_erase sub (fun j : Fin (xs.length + 1) => (x :: xs)[j]) h0
          simpa using this.symm
        rw [← hmap, Finset.sum_map] at hsum
        have htail : ∑ i ∈ sub', (x :: xs)[Fin.succEmb xs.length i] = ∑ i ∈ sub', xs[i] := rfl
        rw [htail] at hsum
        refine ⟨by omega, sub', by omega⟩
      · left
        refine ⟨sub', ?_⟩
        have herase : sub.erase 0 = sub := Finset.erase_eq_of_notMem h0
        rw [herase] at hmap
        rw [← hmap, Finset.sum_map] at hsub
        exact hsub

/-- `[PROVED]` **Bellman (1957) exact correctness**: `bellmanReachable w W = true` if and only if
some subset of `w` sums to `W`. -/
theorem bellmanReachable_iff (w : List ℕ) (W : ℕ) :
    bellmanReachable w W = true ↔
      ∃ sub : Finset (Fin w.length), (∑ i ∈ sub, w[i]) = W :=
  bellmanTable_getD_iff w W W (le_refl W)

theorem bellmanWitness_sat : bellmanReachable [3, 7, 11, 17, 23, 31] 41 = true := by
  decide

theorem bellmanWitness_unsat : bellmanReachable [3, 7, 11, 17, 23, 31] 15 = false := by
  decide

/-- Number of table cells `(n + 1) * (W + 1)` computed by Bellman's Subset-Sum DP. -/
def bellmanTableCells (n W : ℕ) : ℕ :=
  (n + 1) * (W + 1)

/-- Standard binary encoding length of a natural number: `⌊log₂ m⌋ + 1` bits (1 bit for `0`). -/
def binLen (m : ℕ) : ℕ :=
  Nat.log 2 m + 1

/-- Total binary encoding length of a Subset-Sum instance `(w, W)`. -/
def instanceBitLen (w : List ℕ) (W : ℕ) : ℕ :=
  binLen W + (w.map binLen).sum

/-- Explicit pseudo-polynomial trap family (refuting pseudo-polynomial-as-polynomial claims such
as Woeginger #16/#50/#54): single weight `[2 ^ k]` with unreachable target `2 ^ k + 1`. -/
def trapWeights (k : ℕ) : List ℕ :=
  [2 ^ k]

/-- Target weight `2 ^ k + 1` for the trap family. -/
def trapTarget (k : ℕ) : ℕ :=
  2 ^ k + 1

/-- Every instance in the trap family is unsatisfiable (no subset of `[2^k]` sums to `2^k + 1`). -/
theorem trap_unsat (k : ℕ) : bellmanReachable (trapWeights k) (trapTarget k) = false := by
  cases h : bellmanReachable (trapWeights k) (trapTarget k) with
  | false => rfl
  | true =>
    exfalso
    rw [bellmanReachable_iff] at h
    rcases h with ⟨sub, hsub⟩
    let z : Fin (trapWeights k).length := ⟨0, by simp [trapWeights]⟩
    have huniq : ∀ i : Fin (trapWeights k).length, i = z := by
      intro i
      apply Fin.ext
      have hi : i.val < 1 := by simpa [trapWeights] using i.isLt
      show i.val = 0
      omega
    by_cases h0 : z ∈ sub
    · have hsub_eq : sub = {z} := by
        ext i
        simp [huniq i, h0]
      rw [hsub_eq, Finset.sum_singleton] at hsub
      simp [z, trapWeights, trapTarget] at hsub
    · have hsub_eq : sub = ∅ := by
        ext i
        simp [huniq i, h0]
      rw [hsub_eq] at hsub
      simp [trapTarget] at hsub

/-- `[PROVED]` The binary input length of `(trapWeights k, trapTarget k)` grows linearly in `k`
(at most `4 * (k + 1)` bits). -/
theorem trap_bitLen_linear (k : ℕ) :
    instanceBitLen (trapWeights k) (trapTarget k) ≤ 4 * (k + 1) := by
  unfold instanceBitLen trapWeights trapTarget binLen
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have hlog1 : Nat.log 2 (2 ^ k) = k := Nat.log_pow (by omega) k
  have hlt : 2 ^ k + 1 < 2 ^ (k + 2) := by
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    rw [Nat.pow_add]
    have h22 : 2 ^ 2 = 4 := by norm_num
    rw [h22]
    omega
  have hlog2 : Nat.log 2 (2 ^ k + 1) < k + 2 :=
    Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) hlt
  omega

/-- `[PROVED]` Bellman's DP table size on the trap family strictly exceeds `2 ^ k` (exponential
in the binary input length `O(k)`). -/
theorem trap_bellman_exp_in_bitLen (k : ℕ) :
    2 ^ k < bellmanTableCells (trapWeights k).length (trapTarget k) := by
  unfold bellmanTableCells trapWeights trapTarget
  simp only [List.length_singleton]
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  omega

private theorem exp_beats_poly_nat (d : ℕ) :
    ∀ A : ℕ, ∃ k : ℕ, A * (k + 1) ^ d < 2 ^ k := by
  induction d with
  | zero =>
    intro A
    refine ⟨A, ?_⟩
    simpa using Nat.lt_two_pow_self (n := A)
  | succ d ih =>
    intro A
    obtain ⟨m, hm⟩ := ih (A * 2 ^ (d + 1))
    refine ⟨2 * m, ?_⟩
    have hbase : 2 * m + 1 ≤ 2 * (m + 1) := by omega
    have hpow : (2 * m + 1) ^ (d + 1) ≤ (2 * (m + 1)) ^ (d + 1) :=
      Nat.pow_le_pow_left hbase (d + 1)
    have hrew : A * (2 * (m + 1)) ^ (d + 1) = (A * 2 ^ (d + 1) * (m + 1) ^ d) * (m + 1) := by
      rw [mul_pow, pow_succ]
      ring
    have hlt1 : (A * 2 ^ (d + 1) * (m + 1) ^ d) * (m + 1) < 2 ^ m * (m + 1) :=
      Nat.mul_lt_mul_of_pos_right hm (Nat.succ_pos m)
    have hmle : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self (n := m)
    have hle2 : 2 ^ m * (m + 1) ≤ 2 ^ m * 2 ^ m :=
      Nat.mul_le_mul_left (2 ^ m) hmle
    have hpow2 : 2 ^ m * 2 ^ m = 2 ^ (2 * m) := by
      rw [← pow_add, two_mul]
    calc
      A * (2 * m + 1) ^ (d + 1)
          ≤ A * (2 * (m + 1)) ^ (d + 1) := Nat.mul_le_mul_left A hpow
      _ = (A * 2 ^ (d + 1) * (m + 1) ^ d) * (m + 1) := hrew
      _ < 2 ^ m * (m + 1) := hlt1
      _ ≤ 2 ^ m * 2 ^ m := hle2
      _ = 2 ^ (2 * m) := hpow2

/-- `[PROVED → BARRIER]` **Refutation of the pseudo-polynomial fallacy**: for every polynomial
bound `c * (bitLen + 1) ^ d`, there exists an explicit Subset-Sum instance `(trapWeights k,
trapTarget k)` whose Bellman DP table size strictly exceeds `c * (bitLen + 1) ^ d`. Thus
pseudo-polynomial `O(n · W)` dynamic programming is not polynomial in the binary encoding length
of the input. -/
theorem trap_beats_every_poly :
    ∀ c d : ℕ, ∃ k : ℕ,
      c * (instanceBitLen (trapWeights k) (trapTarget k) + 1) ^ d <
        bellmanTableCells (trapWeights k).length (trapTarget k) := by
  intro c d
  obtain ⟨k, hk⟩ := exp_beats_poly_nat d (c * 5 ^ d)
  refine ⟨k, ?_⟩
  have hbit : instanceBitLen (trapWeights k) (trapTarget k) + 1 ≤ 5 * (k + 1) := by
    have hlin := trap_bitLen_linear k
    omega
  have hpow : (instanceBitLen (trapWeights k) (trapTarget k) + 1) ^ d ≤ (5 * (k + 1)) ^ d :=
    Nat.pow_le_pow_left hbit d
  have hrew : c * (5 * (k + 1)) ^ d = c * 5 ^ d * (k + 1) ^ d := by
    rw [mul_pow, mul_assoc]
  have hexp := trap_bellman_exp_in_bitLen k
  calc
    c * (instanceBitLen (trapWeights k) (trapTarget k) + 1) ^ d
        ≤ c * (5 * (k + 1)) ^ d := Nat.mul_le_mul_left c hpow
    _ = c * 5 ^ d * (k + 1) ^ d := hrew
    _ < 2 ^ k := hk
    _ < bellmanTableCells (trapWeights k).length (trapTarget k) := hexp

end BellmanTrap

end ComplexityTheory.ExactExponentialAlgorithms
