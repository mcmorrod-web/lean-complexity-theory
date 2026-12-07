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

public import LeanComplexity.MonotoneCircuitClique
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tardos's Exponential Gap Between Monotone and General Circuits (`[PROVED]`, `[BARRIER]`)

This file formalizes the monotone-circuit lower bound and Lovász $\vartheta$-function
sandwich architecture behind **Éva Tardos's (1988) exponential separation between monotone
and general Boolean circuit complexity**:

1. **Clique-vs-Coloring Separation & Generalized Razborov–Alon–Boppana Bound** (`Section 1`):
   - `SeparatesCliqueColoring` and `SeparatesCliqueColoringCircuit`: the exact promise
     interface requiring value `true` on every `k`-clique graph `cliqueGraph K` and value
     `false` on every complete `(k - 1)`-partite graph `coloringGraph χ`.
   - `razborov_separates_lower_bound`, `monotone_circuit_lb_of_separates`,
     `monotone_circuit_superpolynomial_of_separates`, and
     `monotone_circuit_superpolynomial_of_separates_for_all_large_n`: reusing the
     sunflower-approximation engine from `LeanComplexity.MonotoneCircuitClique`, ANY
     monotone circuit separating `k`-cliques from `(k - 1)`-colorable graphs satisfies
     the same explicit `2 ^ Ω(n ^ (1 / 8))` exponential and super-polynomial monotone
     size lower bounds as `k`-CLIQUE.

2. **Lovász's $\vartheta$-Function via Orthonormal Representations** (`Section 2`):
   - `OrthonormalRep` and `LovaszRep`: finite-dimensional orthonormal representations
     `u : Fin n → Fin d → ℝ` with unit handle `c : Fin d → ℝ`.
   - `lovaszTheta` (`ϑ(G)`) and `thetaBar` (`θ̄(G) := ϑ(Gᶜ)`), defined via the
     division-free multiplicative formulation `∀ i, 1 ≤ t * ⟨c, u_i⟩²`.
   - Finite-dimensional Bessel's inequality (`bessel_ineq`), monotonicity
     (`lovaszTheta_antitone`, `thetaBar_mono`), the **Lovász Sandwich Theorem (1979)**
     (`indep_le_lovaszTheta`, `clique_le_thetaBar`, `thetaBar_le_coloring`,
     `lovasz_sandwich`), Lovász's product inequality (`card_le_lovaszTheta_mul_thetaBar`),
     and graph isomorphism invariance (`lovaszTheta_of_equiv`, `thetaBar_of_equiv`).

3. **Tardos's Monotone Function & Exponential Monotone Lower Bound** (`Section 3`):
   - `tardosFunc n k G := decide ((k : ℝ) ≤ thetaBar G)`.
   - `tardosFunc_monotone` and `tardosFunc_input_monotone`: monotonicity in the edge set.
   - `tardosFunc_separates`: `tardosFunc n k` separates `k`-cliques from
     `(k - 1)`-colorable graphs for all `1 ≤ k`.
   - `tardos_monotone_circuit_lb`, `tardos_monotone_circuit_superpolynomial`, and
     `tardos_monotone_circuit_superpolynomial_for_all_large_n`: every monotone circuit
     computing `tardosFunc n (2 * l ^ 2 + 1)` requires size at least `2 ^ l` (explicit
     `2 ^ Ω(n ^ (1 / 8))`) and super-polynomial monotone size for all large `n`.

4. **Concrete Expressivity Witnesses** (`Section 4`):
   - On the 5-cycle `C₅`: `ω(C₅) = 2` (`cycle5_omega_eq_two`), `χ(C₅) = 3`
     (`cycle5_three_colorable`, `cycle5_not_two_colorable`), Lovász's explicit 3D
     umbrella orthonormal representation (`lovaszUmbrellaC5`), exact evaluation
     `θ̄(C₅) = √5` (`thetaBar_cycle5_eq_sqrt5`), and strict sandwich separation
     `2 < θ̄(C₅) < 3` (`thetaBar_cycle5_strict_sandwich`).
   - On complete graphs `K_n`: `θ̄(K_n) = n` (`thetaBar_completeGraph`), in particular
     `θ̄(K₃) = 3` (`thetaBar_K3`), and an explicit separation witness where
     `tardosFunc 3 3` evaluates to `true` on `K₃` and `false` on a 2-colorable graph.

## Epistemic Status and Scope

- **`[PROVED]` / `[BARRIER]`**: Every theorem in this file is completely machine-checked
  with zero unproved steps and only Lean's standard axioms
  `[propext, Classical.choice, Quot.sound]`.
- **Literature citation (NOT formalized in Lean)**: Polynomial-time computability of
  a separating Lovász $\vartheta$-threshold function (placing Tardos's separating
  function in `P ⊆ P/poly` via semidefinite programming / the ellipsoid method,
  Grötschel–Lovász–Schrijver 1981 and Tardos 1988) is **cited from the literature and
  not formalized in this file**.
- **Why this is a barrier (`[BARRIER]`)**: Our general theorem
  `monotone_circuit_lb_of_separates` gives an exponential monotone circuit lower bound
  (`2 ^ Ω(n ^ (1 / 8))`) for *every* clique-vs-coloring separator — covering both the
  idealized exact threshold `tardosFunc` (`tardos_monotone_circuit_lb`) and Tardos's
  (1988) polynomial-time $\varepsilon$-approximate monotone variant (computed via SDP /
  the ellipsoid method, Grötschel–Lovász–Schrijver 1981). Combining the two yields
  Tardos's exponential gap between monotone and general Boolean circuits, directly
  blocking naive monotone-to-general lower-bound transfer strategies (including attempts
  such as Woeginger #19, #23, and #88) that seek to deduce `P ≠ NP` or general circuit
  lower bounds purely from monotone circuit lower bounds or clique/coloring separation.

## References

- L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979),
  1–7.
- M. Grötschel, L. Lovász, and A. Schrijver, *The ellipsoid method and its consequences
  in combinatorial optimization*, Combinatorica 1 (1981), 169–197.
- A. A. Razborov, *Lower bounds on the monotone complexity of some Boolean functions*,
  Dokl. Akad. Nauk SSSR 281 (1985), 798–801.
- N. Alon and R. B. Boppana, *The monotone circuit complexity of Boolean functions*,
  Combinatorica 7 (1987), 1–22.
- É. Tardos, *The gap between monotone and non-monotone circuit complexity is
  exponential*, Combinatorica 8 (1988), 141–142.
- G. J. Woeginger, *The P-versus-NP page* (entries #19, #23, #88).
-/

@[expose] public section

namespace ComplexityTheory.TardosMonotoneGap

open scoped BigOperators
open ComplexityTheory.MonotoneCircuitClique

/-! ## Section 1: Clique-vs-Coloring Separation & Generalized Razborov–Alon–Boppana Bound -/

/-- A Boolean graph function `f` on `Fin n` *separates `k`-cliques from `(k - 1)`-colorings*
if it accepts every `k`-clique test graph `cliqueGraph K` (`K.card = k`) and rejects every
complete `(k - 1)`-partite test graph `coloringGraph χ`. -/
def SeparatesCliqueColoring (n k : ℕ) (f : (Fin n → Fin n → Bool) → Bool) : Prop :=
  (∀ K : Finset (Fin n), K.card = k → f (cliqueGraph K) = true) ∧
  (∀ χ : Fin n → Fin (k - 1), f (coloringGraph χ) = false)

/-- A monotone circuit `C` over `numEdges n` edge variables separates `k`-cliques from
`(k - 1)`-colorings. -/
def SeparatesCliqueColoringCircuit (n k : ℕ) (C : MonotoneCircuit (numEdges n)) : Prop :=
  SeparatesCliqueColoring n k (fun G => C.eval (graphToInput n G))

/-- A monotone circuit `C` computes a Boolean graph property `f` on simple graphs over `Fin n`. -/
def ComputesGraphFunc (n : ℕ) (f : (Fin n → Fin n → Bool) → Bool)
    (C : MonotoneCircuit (numEdges n)) : Prop :=
  ∀ x : Fin (numEdges n) → Bool, C.eval x = f (inputToGraph n x)

lemma inputToGraph_graphToInput_eq {n : ℕ} (G : Fin n → Fin n → Bool)
    (hsym : ∀ u v, G u v = G v u) (hirrefl : ∀ u, G u u = false) :
    inputToGraph n (graphToInput n G) = G := by
  funext u v
  by_cases huv : u = v
  · subst huv
    unfold inputToGraph
    simp [hirrefl u]
  · exact inputToGraph_graphToInput G hsym huv

lemma cliqueGraph_irrefl {n : ℕ} (K : Finset (Fin n)) (u : Fin n) :
    cliqueGraph K u u = false := by
  simp [cliqueGraph]

lemma coloringGraph_irrefl {n m : ℕ} (χ : Fin n → Fin m) (u : Fin n) :
    coloringGraph χ u u = false := by
  simp [coloringGraph]

/-- Any monotone circuit computing a graph function `f` that separates `k`-cliques from
`(k - 1)`-colorings itself satisfies `SeparatesCliqueColoringCircuit`. -/
theorem computesGraphFunc_separates {n k : ℕ} {f : (Fin n → Fin n → Bool) → Bool}
    {C : MonotoneCircuit (numEdges n)}
    (hC : ComputesGraphFunc n f C) (hf : SeparatesCliqueColoring n k f) :
    SeparatesCliqueColoringCircuit n k C := by
  refine ⟨?_, ?_⟩
  · intro K hK
    dsimp only
    rw [hC (graphToInput n (cliqueGraph K)),
      inputToGraph_graphToInput_eq (cliqueGraph K) (cliqueGraph_symm K) (cliqueGraph_irrefl K)]
    exact hf.1 K hK
  · intro χ
    dsimp only
    rw [hC (graphToInput n (coloringGraph χ)),
      inputToGraph_graphToInput_eq (coloringGraph χ) (coloringGraph_symm χ)
        (coloringGraph_irrefl χ)]
    exact hf.2 χ

/-- Any monotone circuit computing `k`-CLIQUE (for `2 ≤ k`) satisfies
`SeparatesCliqueColoringCircuit`. -/
theorem computesClique_separates {n k : ℕ} (hk : 2 ≤ k)
    {C : MonotoneCircuit (numEdges n)} (hC : ComputesClique n k C) :
    SeparatesCliqueColoringCircuit n k C := by
  refine ⟨?_, ?_⟩
  · intro K hK
    dsimp only
    rw [hC, cliqueFunc_cliqueGraph hK]
  · intro χ
    dsimp only
    rw [hC, cliqueFunc_coloringGraph hk χ]

/-- **Generalized Razborov–Alon–Boppana Lower Bound (`[PROVED]`, `[BARRIER]`).**
The Razborov–Alon–Boppana sunflower approximation bound depends *only* on the circuit
accepting all `k`-clique graphs `cliqueGraph K` and rejecting all `(k - 1)`-coloring graphs
`coloringGraph χ`. Thus ANY monotone circuit satisfying `SeparatesCliqueColoringCircuit n k C`
obeys the exact same quantitative lower-bound disjunction as `k`-CLIQUE. -/
theorem razborov_separates_lower_bound
    (n k l p : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (hl : 2 ≤ l) (hlk : l + 1 ≤ k) (hp : 2 ≤ p)
    (hkl : 2 * Nat.choose l 2 ≤ k - 1)
    (C : MonotoneCircuit (numEdges n))
    (hC : SeparatesCliqueColoringCircuit n k C) :
    n ^ (l + 1) ≤ C.size * (sunflowerBound l p) ^ 2 * k ^ (l + 1) ∨
    (k - 1) ^ p ≤ 2 * C.size * (sunflowerBound l p) ^ 2 * (Nat.choose l 2) ^ p := by
  let Fout := approxWire hl hp C.gates C.output
  by_cases hne : Fout.family.Nonempty
  · right
    obtain ⟨A, hAF⟩ := hne
    have hgood_sub :
        (Finset.univ.filter fun χ : Fin n → Fin (k - 1) => (A : Set (Fin n)).InjOn χ) ⊆
        fpSet k hl hp C.gates := by
      intro χ hχ
      by_contra hnot
      have hinj : (A : Set (Fin n)).InjOn χ := (Finset.mem_filter.mp hχ).2
      have hcl : isClique (coloringGraph χ) A := (isClique_coloringGraph_iff χ A).mpr hinj
      have happrox_true : evalApprox Fout.family (coloringGraph χ) = true :=
        (evalApprox_eq_true_iff _ _).mpr ⟨A, hAF, hcl⟩
      have hle := fpSet_sound k hl hp C.gates hnot C.output
      have hC_false : C.eval (graphToInput n (coloringGraph χ)) = false := hC.2 χ
      change evalApprox Fout.family (coloringGraph χ) ≤
        C.eval (graphToInput n (coloringGraph χ)) at hle
      rw [happrox_true, hC_false] at hle
      exact absurd hle (by decide)
    have hcard_ge : (k - 1) ^ n ≤ 2 * (fpSet k hl hp C.gates).card := by
      calc (k - 1) ^ n
          ≤ 2 * (Finset.univ.filter fun χ : Fin n → Fin (k - 1) =>
              (A : Set (Fin n)).InjOn χ).card :=
            injOn_coloring_card_ge hk (Fout.mem_card_le A hAF) hkl
        _ ≤ 2 * (fpSet k hl hp C.gates).card :=
            Nat.mul_le_mul_left 2 (Finset.card_le_card hgood_sub)
    have hfp := fpSet_card_le k hl hp hk C.gates
    have hmul : (k - 1) ^ p * (k - 1) ^ n ≤
        (2 * C.size * (sunflowerBound l p) ^ 2 * (Nat.choose l 2) ^ p) * (k - 1) ^ n := by
      calc (k - 1) ^ p * (k - 1) ^ n
          ≤ (k - 1) ^ p * (2 * (fpSet k hl hp C.gates).card) :=
            Nat.mul_le_mul_left _ hcard_ge
        _ = 2 * ((k - 1) ^ p * (fpSet k hl hp C.gates).card) := by ring
        _ ≤ 2 * (C.size * ((sunflowerBound l p) ^ 2 * (Nat.choose l 2) ^ p * (k - 1) ^ n)) :=
            Nat.mul_le_mul_left 2 hfp
        _ = (2 * C.size * (sunflowerBound l p) ^ 2 * (Nat.choose l 2) ^ p) * (k - 1) ^ n := by
            ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hall_sub : Finset.univ.powersetCard k ⊆ fnSet k hl hp C.gates := by
      intro K hK
      by_contra hnot
      have hKcard : K.card = k := (Finset.mem_powersetCard.mp hK).2
      have hC_true : C.eval (graphToInput n (cliqueGraph K)) = true := hC.1 K hKcard
      have hle := fnSet_sound k hl hp C.gates hK hnot C.output
      change C.eval (graphToInput n (cliqueGraph K)) ≤
        evalApprox Fout.family (cliqueGraph K) at hle
      rw [hC_true, hne, evalApprox_empty] at hle
      exact absurd hle (by decide)
    have hchoose_le : Nat.choose n k ≤ (fnSet k hl hp C.gates).card := by
      calc Nat.choose n k
          = (Finset.univ.powersetCard k : Finset (Finset (Fin n))).card := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        _ ≤ (fnSet k hl hp C.gates).card := Finset.card_le_card hall_sub
    have hfn := fnSet_card_le k hl hp hlk C.gates
    have hcomb : Nat.choose n k ≤
        C.size * ((sunflowerBound l p) ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1))) :=
      hchoose_le.trans hfn
    have hmul : n ^ (l + 1) * Nat.choose n k ≤
        (C.size * (sunflowerBound l p) ^ 2 * k ^ (l + 1)) * Nat.choose n k := by
      calc n ^ (l + 1) * Nat.choose n k
          ≤ n ^ (l + 1) *
              (C.size * ((sunflowerBound l p) ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)))) :=
            Nat.mul_le_mul_left _ hcomb
        _ = C.size * (sunflowerBound l p) ^ 2 *
              (n ^ (l + 1) * Nat.choose (n - (l + 1)) (k - (l + 1))) := by ring
        _ ≤ C.size * (sunflowerBound l p) ^ 2 * (k ^ (l + 1) * Nat.choose n k) :=
            Nat.mul_le_mul_left _ (choose_sub_mul_pow_le (l + 1) n k hlk hkn)
        _ = (C.size * (sunflowerBound l p) ^ 2 * k ^ (l + 1)) * Nat.choose n k := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.choose_pos hkn)

/-! ### Arithmetic Helpers for Explicit Exponential and Super-Polynomial Bounds -/

private lemma factorial_le_pow_self : ∀ l : ℕ, l.factorial ≤ l ^ l
  | 0 => by simp
  | l + 1 => by
      rw [Nat.factorial_succ, pow_succ']
      apply Nat.mul_le_mul_left
      calc l.factorial ≤ l ^ l := factorial_le_pow_self l
        _ ≤ (l + 1) ^ l := Nat.pow_le_pow_left (Nat.le_succ l) l

private lemma two_mul_choose_two (l : ℕ) : 2 * Nat.choose l 2 = l * (l - 1) := by
  induction l with
  | zero => simp
  | succ m ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      simp only [Nat.add_sub_cancel]
      cases m with
      | zero => simp
      | succ r =>
          simp only [Nat.add_sub_cancel] at ih
          linarith

private lemma pow_six_le_two_pow : ∀ {l : ℕ}, 30 ≤ l → l ^ 6 ≤ 2 ^ l := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      have hstep : (m + 1) ^ 6 ≤ 2 * m ^ 6 := by
        have h1 : (m + 1) ^ 6 =
            m ^ 6 + 6 * m ^ 5 + 15 * m ^ 4 + 20 * m ^ 3 + 15 * m ^ 2 + 6 * m + 1 := by ring
        have hm5 : 30 * m ^ 5 ≤ m ^ 6 := by
          calc 30 * m ^ 5 ≤ m * m ^ 5 := Nat.mul_le_mul_right _ hm
            _ = m ^ 6 := by ring
        have hm4 : 15 * m ^ 4 ≤ m ^ 5 := by
          calc 15 * m ^ 4 ≤ m * m ^ 4 := Nat.mul_le_mul_right _ (by omega)
            _ = m ^ 5 := by ring
        have hm3 : 20 * m ^ 3 ≤ m ^ 4 := by
          calc 20 * m ^ 3 ≤ m * m ^ 3 := Nat.mul_le_mul_right _ (by omega)
            _ = m ^ 4 := by ring
        have hm2 : 15 * m ^ 2 ≤ m ^ 3 := by
          calc 15 * m ^ 2 ≤ m * m ^ 2 := Nat.mul_le_mul_right _ (by omega)
            _ = m ^ 3 := by ring
        have hm1 : 6 * m + 1 ≤ m ^ 2 := by nlinarith
        have h45 : m ^ 4 ≤ m ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
        have h35 : m ^ 3 ≤ m ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
        have h25 : m ^ 2 ≤ m ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
        linarith
      calc (m + 1) ^ 6 ≤ 2 * m ^ 6 := hstep
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by rw [pow_succ']

private lemma choose_le_two_pow (l r : ℕ) : Nat.choose l r ≤ 2 ^ l := by
  have hsub : (Finset.univ.powersetCard r : Finset (Finset (Fin l))) ⊆ Finset.univ.powerset := by
    intro s _
    exact Finset.mem_powerset.mpr (Finset.subset_univ s)
  calc Nat.choose l r
      = (Finset.univ.powersetCard r : Finset (Finset (Fin l))).card := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ ≤ (Finset.univ.powerset : Finset (Finset (Fin l))).card := Finset.card_le_card hsub
    _ = 2 ^ l := by rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]

private lemma pow_le_two_pow_mul_descFactorial (l : ℕ) :
    ∀ d : ℕ, 2 * d ≤ l → l ^ (d + 1) ≤ 2 ^ (d + 1) * l.descFactorial (d + 1)
  | 0, _ => by simp; omega
  | d + 1, hle => by
      have ih := pow_le_two_pow_mul_descFactorial l d (by omega)
      have hfac : l ≤ 2 * (l - (d + 1)) := by omega
      rw [Nat.descFactorial_succ]
      calc l ^ (d + 2)
          = l * l ^ (d + 1) := by rw [pow_succ']
        _ ≤ (2 * (l - (d + 1))) * (2 ^ (d + 1) * l.descFactorial (d + 1)) :=
            Nat.mul_le_mul hfac ih
        _ = 2 ^ (d + 2) * ((l - (d + 1)) * l.descFactorial (d + 1)) := by
            rw [pow_succ']; ring

private lemma exists_pow_lt_two_pow (d : ℕ) : ∃ L₀ : ℕ, ∀ l ≥ L₀, l ^ d < 2 ^ l := by
  refine ⟨max (2 * d) (2 ^ (d + 1) * (d + 1).factorial + 1), ?_⟩
  intro l hl
  have h1 : 2 * d ≤ l := le_trans (le_max_left _ _) hl
  have h2 : 2 ^ (d + 1) * (d + 1).factorial < l := by
    have := le_trans (le_max_right _ _) hl
    omega
  have hdesc : l.descFactorial (d + 1) = (d + 1).factorial * Nat.choose l (d + 1) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
  have hbound : l ^ (d + 1) ≤ (2 ^ (d + 1) * (d + 1).factorial) * 2 ^ l := by
    calc l ^ (d + 1)
        ≤ 2 ^ (d + 1) * l.descFactorial (d + 1) := pow_le_two_pow_mul_descFactorial l d h1
      _ = (2 ^ (d + 1) * (d + 1).factorial) * Nat.choose l (d + 1) := by rw [hdesc]; ring
      _ ≤ (2 ^ (d + 1) * (d + 1).factorial) * 2 ^ l :=
          Nat.mul_le_mul_left _ (choose_le_two_pow l (d + 1))
  have hl_pos : 0 < l ^ d := Nat.pow_pos (by omega)
  have hstrict : (2 ^ (d + 1) * (d + 1).factorial) * l ^ d <
      (2 ^ (d + 1) * (d + 1).factorial) * 2 ^ l := by
    calc (2 ^ (d + 1) * (d + 1).factorial) * l ^ d
        < l * l ^ d := Nat.mul_lt_mul_of_pos_right h2 hl_pos
      _ = l ^ (d + 1) := by rw [pow_succ']
      _ ≤ (2 ^ (d + 1) * (d + 1).factorial) * 2 ^ l := hbound
  exact Nat.lt_of_mul_lt_mul_left hstrict

/-- **Explicit Exponential Monotone Circuit Lower Bound for Separating Functions (`[PROVED]`,
`[BARRIER]`).** For every `l ≥ 30` and every `n ≥ 6 * l ^ 8`, taking `k = 2 * l ^ 2 + 1`,
every monotone circuit separating `k`-cliques from `(k - 1)`-colorings on `n` vertices has
size at least `2 ^ l` (an explicit `2 ^ Ω(n ^ (1 / 8))` lower bound). -/
theorem monotone_circuit_lb_of_separates
    (l n : ℕ) (hl : 30 ≤ l) (hn : 6 * l ^ 8 ≤ n)
    (C : MonotoneCircuit (numEdges n))
    (hC : SeparatesCliqueColoringCircuit n (2 * l ^ 2 + 1) C) :
    2 ^ l ≤ C.size := by
  set k : ℕ := 2 * l ^ 2 + 1
  set p : ℕ := l ^ 2
  set M : ℕ := sunflowerBound l p
  have hk : 2 ≤ k := by
    have : 900 ≤ l ^ 2 := by nlinarith
    omega
  have hkn : k ≤ n := by
    have h1 : l ^ 2 ≤ l ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 1 ≤ l ^ 8 := Nat.one_le_pow 8 l (by omega)
    omega
  have hl2 : 2 ≤ l := by omega
  have hlk : l + 1 ≤ k := by
    have : l ≤ l ^ 2 := Nat.le_self_pow (by omega) l
    omega
  have hp : 2 ≤ p := by
    have : 900 ≤ l ^ 2 := by nlinarith
    omega
  have h4choose : 4 * Nat.choose l 2 ≤ k - 1 := by
    have h2c := two_mul_choose_two l
    have hll : l * (l - 1) ≤ l ^ 2 := by
      calc l * (l - 1) ≤ l * l := Nat.mul_le_mul_left l (Nat.sub_le l 1)
        _ = l ^ 2 := (sq l).symm
    have : k - 1 = 2 * l ^ 2 := by omega
    omega
  have hkl : 2 * Nat.choose l 2 ≤ k - 1 := by omega
  have hM_pos : 0 < M := sunflowerBound_pos l p hp
  have hM_le : M ≤ l ^ (3 * l) := by
    unfold M sunflowerBound
    calc l.factorial * (p - 1) ^ l
        ≤ l ^ l * p ^ l :=
          Nat.mul_le_mul (factorial_le_pow_self l) (Nat.pow_le_pow_left (Nat.sub_le p 1) l)
      _ = l ^ l * l ^ (2 * l) := by rw [← pow_mul]
      _ = l ^ (l + 2 * l) := (pow_add l l (2 * l)).symm
      _ = l ^ (3 * l) := by ring_nf
  have hM2_le : M ^ 2 ≤ l ^ (6 * l) := by
    calc M ^ 2 ≤ (l ^ (3 * l)) ^ 2 := Nat.pow_le_pow_left hM_le 2
      _ = l ^ (6 * l) := by rw [← pow_mul]; ring_nf
  rcases razborov_separates_lower_bound n k l p hk hkn hl2 hlk hp hkl C hC with h1 | h2
  · have h2kl6 : 2 * k * l ^ 6 ≤ n := by
      have hpow : l ^ 6 ≤ l ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
      calc 2 * k * l ^ 6 = 4 * l ^ 8 + 2 * l ^ 6 := by simp [k]; ring
        _ ≤ 4 * l ^ 8 + 2 * l ^ 8 := by linarith
        _ = 6 * l ^ 8 := by ring
        _ ≤ n := hn
    have hM2_le' : M ^ 2 ≤ l ^ (6 * (l + 1)) := by
      calc M ^ 2 ≤ l ^ (6 * l) := hM2_le
        _ ≤ l ^ (6 * (l + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : 2 ^ l * (M ^ 2 * k ^ (l + 1)) ≤ C.size * (M ^ 2 * k ^ (l + 1)) := by
      calc 2 ^ l * (M ^ 2 * k ^ (l + 1))
          ≤ 2 ^ (l + 1) * (l ^ (6 * (l + 1)) * k ^ (l + 1)) := by
            apply Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.le_succ l))
            exact Nat.mul_le_mul_right _ hM2_le'
        _ = (2 * k * l ^ 6) ^ (l + 1) := by
            rw [mul_pow, mul_pow, ← pow_mul]
            ring
        _ ≤ n ^ (l + 1) := Nat.pow_le_pow_left h2kl6 (l + 1)
        _ ≤ C.size * M ^ 2 * k ^ (l + 1) := h1
        _ = C.size * (M ^ 2 * k ^ (l + 1)) := by ring
    exact Nat.le_of_mul_le_mul_right hmul
      (Nat.mul_pos (Nat.pow_pos hM_pos) (Nat.pow_pos (by omega)))
  · have hch_pos : 0 < Nat.choose l 2 := by
      have h2c := two_mul_choose_two l
      have hprod : 2 * 1 ≤ l * (l - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have h4p_le : 4 ^ p ≤ 2 * C.size * M ^ 2 := by
      have hmul : 4 ^ p * (Nat.choose l 2) ^ p ≤ (2 * C.size * M ^ 2) * (Nat.choose l 2) ^ p := by
        calc 4 ^ p * (Nat.choose l 2) ^ p
            = (4 * Nat.choose l 2) ^ p := (mul_pow _ _ _).symm
          _ ≤ (k - 1) ^ p := Nat.pow_le_pow_left h4choose p
          _ ≤ 2 * C.size * M ^ 2 * (Nat.choose l 2) ^ p := h2
      exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos hch_pos)
    have hM2_two : M ^ 2 ≤ 2 ^ (l ^ 2) := by
      calc M ^ 2 ≤ l ^ (6 * l) := hM2_le
        _ = (l ^ 6) ^ l := by rw [← pow_mul]
        _ ≤ (2 ^ l) ^ l := Nat.pow_le_pow_left (pow_six_le_two_pow hl) l
        _ = 2 ^ (l ^ 2) := by rw [← pow_mul, sq]
    have h4p_eq : 4 ^ p = 2 ^ (2 * l ^ 2) := by
      have : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [this, ← pow_mul]
    have hexp : l ^ 2 + l + 1 ≤ 2 * l ^ 2 := by nlinarith
    have hmul : 2 ^ l * (2 * M ^ 2) ≤ C.size * (2 * M ^ 2) := by
      calc 2 ^ l * (2 * M ^ 2)
          = 2 ^ (l + 1) * M ^ 2 := by rw [pow_succ]; ring
        _ ≤ 2 ^ (l + 1) * 2 ^ (l ^ 2) := Nat.mul_le_mul_left _ hM2_two
        _ = 2 ^ (l ^ 2 + l + 1) := by rw [← pow_add]; ring_nf
        _ ≤ 2 ^ (2 * l ^ 2) := Nat.pow_le_pow_right (by omega) hexp
        _ = 4 ^ p := h4p_eq.symm
        _ ≤ 2 * C.size * M ^ 2 := h4p_le
        _ = C.size * (2 * M ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (by omega) (Nat.pow_pos hM_pos))

/-- **Super-Polynomial Monotone Lower Bound for Separating Circuits (`[PROVED]`, `[BARRIER]`).**
For every degree `c : ℕ`, there exist `n` and `k` (`2 ≤ k ≤ n`) such that every monotone
circuit separating `k`-cliques from `(k - 1)`-colorings has size strictly exceeding `n ^ c`. -/
theorem monotone_circuit_superpolynomial_of_separates (c : ℕ) :
    ∃ n k : ℕ, 2 ≤ k ∧ k ≤ n ∧
      ∀ C : MonotoneCircuit (numEdges n),
        SeparatesCliqueColoringCircuit n k C → n ^ c < C.size := by
  obtain ⟨L₀, hL₀⟩ := exists_pow_lt_two_pow (9 * c)
  let l : ℕ := max 30 L₀
  let n : ℕ := 6 * l ^ 8
  let k : ℕ := 2 * l ^ 2 + 1
  have hl30 : 30 ≤ l := le_max_left _ _
  have hlL₀ : L₀ ≤ l := le_max_right _ _
  refine ⟨n, k, ?_, ?_, ?_⟩
  · have : 900 ≤ l ^ 2 := by nlinarith
    omega
  · have h1 : l ^ 2 ≤ l ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 1 ≤ l ^ 8 := Nat.one_le_pow 8 l (by omega)
    omega
  · intro C hC
    have hge : 2 ^ l ≤ C.size := monotone_circuit_lb_of_separates l n hl30 le_rfl C hC
    have hn_le : n ≤ l ^ 9 := by
      calc n = 6 * l ^ 8 := rfl
        _ ≤ l * l ^ 8 := Nat.mul_le_mul_right _ (by omega)
        _ = l ^ 9 := by ring
    have hnc_lt : n ^ c < 2 ^ l := by
      calc n ^ c ≤ (l ^ 9) ^ c := Nat.pow_le_pow_left hn_le c
        _ = l ^ (9 * c) := by rw [← pow_mul]
        _ < 2 ^ l := hL₀ l hlL₀
    exact lt_of_lt_of_le hnc_lt hge

/-- **Strong Super-Polynomial Monotone Lower Bound for All Sufficiently Large `n` (`[PROVED]`,
`[BARRIER]`).** For every degree `c : ℕ`, there exists `N₀` such that for every `n ≥ N₀`,
there exists `k` (`2 ≤ k ≤ n`) for which every monotone circuit separating `k`-cliques from
`(k - 1)`-colorings has size strictly exceeding `n ^ c`. -/
theorem monotone_circuit_superpolynomial_of_separates_for_all_large_n (c : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ k : ℕ, 2 ≤ k ∧ k ≤ n ∧
      ∀ C : MonotoneCircuit (numEdges n),
        SeparatesCliqueColoringCircuit n k C → n ^ c < C.size := by
  obtain ⟨L₀, hL₀⟩ := exists_pow_lt_two_pow (10 * c)
  let L : ℕ := max 40 L₀
  refine ⟨6 * L ^ 8, ?_⟩
  intro n hn
  let valid : Finset ℕ := (Finset.range (n + 1)).filter (fun l => 6 * l ^ 8 ≤ n)
  have hL_le_n : L ≤ n := by
    have : L ≤ L ^ 8 := Nat.le_self_pow (by omega) L
    omega
  have hL_mem : L ∈ valid :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩
  obtain ⟨l, hl_mem, hl_max⟩ := Finset.exists_max_image valid id ⟨L, hL_mem⟩
  have hl_valid : 6 * l ^ 8 ≤ n := (Finset.mem_filter.mp hl_mem).2
  have hl_ge_L : L ≤ l := hl_max L hL_mem
  have hl40 : 40 ≤ l := le_trans (le_max_left _ _) hl_ge_L
  have hl30 : 30 ≤ l := by omega
  have hlL₀ : L₀ ≤ l := le_trans (le_max_right _ _) hl_ge_L
  have hn_lt_next : n < 6 * (l + 1) ^ 8 := by
    by_contra hge
    push Not at hge
    have hl1_le_n : l + 1 ≤ n := by
      have : l + 1 ≤ (l + 1) ^ 8 := Nat.le_self_pow (by omega) (l + 1)
      omega
    have hmem : l + 1 ∈ valid :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
    have := hl_max (l + 1) hmem
    dsimp at this
    omega
  refine ⟨2 * l ^ 2 + 1, ?_, ?_, ?_⟩
  · have : 900 ≤ l ^ 2 := by nlinarith
    omega
  · have h1 : l ^ 2 ≤ l ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 1 ≤ l ^ 8 := Nat.one_le_pow 8 l (by omega)
    omega
  · intro C hC
    have hge : 2 ^ l ≤ C.size := monotone_circuit_lb_of_separates l n hl30 hl_valid C hC
    have hn_le : n ≤ l ^ 10 := by
      have h2l : l + 1 ≤ 2 * l := by omega
      have h1536 : 1536 ≤ l ^ 2 := by nlinarith
      calc n ≤ 6 * (l + 1) ^ 8 := Nat.le_of_lt hn_lt_next
        _ ≤ 6 * (2 * l) ^ 8 := Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left h2l 8)
        _ = 1536 * l ^ 8 := by ring
        _ ≤ l ^ 2 * l ^ 8 := Nat.mul_le_mul_right _ h1536
        _ = l ^ 10 := by ring
    have hnc_lt : n ^ c < 2 ^ l := by
      calc n ^ c ≤ (l ^ 10) ^ c := Nat.pow_le_pow_left hn_le c
        _ = l ^ (10 * c) := by rw [← pow_mul]
        _ < 2 ^ l := hL₀ l hlL₀
    exact lt_of_lt_of_le hnc_lt hge

/-! ## Section 2: Lovász's $\vartheta$-Function via Orthonormal Representations -/

/-- Standard Euclidean inner product on `ι → ℝ` for any finite index type `ι`. -/
def dot {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  ∑ r : ι, x r * y r

/-- Squared Euclidean norm on `ι → ℝ`. -/
def normSq {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ r : ι, (x r) ^ 2

lemma dot_self {ι : Type*} [Fintype ι] (x : ι → ℝ) : dot x x = normSq x := by
  unfold dot normSq
  congr 1
  funext r
  ring

lemma dot_comm {ι : Type*} [Fintype ι] (x y : ι → ℝ) : dot x y = dot y x := by
  unfold dot
  congr 1
  funext r
  ring

lemma normSq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ normSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Finite-Dimensional Bessel's Inequality (`[PROVED]`).**
For any finite orthonormal family `{u_i | i ∈ S}` in `ℝ^ι` and any vector `c ∈ ℝ^ι`,
`∑_{i ∈ S} ⟨c, u_i⟩² ≤ ‖c‖²`. -/
theorem bessel_ineq {α ι : Type*} [DecidableEq α] [Fintype ι]
    (S : Finset α) (u : α → ι → ℝ) (c : ι → ℝ)
    (hunit : ∀ i ∈ S, normSq (u i) = 1)
    (horth : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → dot (u i) (u j) = 0) :
    ∑ i ∈ S, (dot c (u i)) ^ 2 ≤ normSq c := by
  let w : ι → ℝ := fun r => c r - ∑ i ∈ S, dot c (u i) * u i r
  have hw_nonneg : 0 ≤ normSq w := normSq_nonneg w
  have hexp : normSq w = normSq c - ∑ i ∈ S, (dot c (u i)) ^ 2 := by
    have hpt : ∀ r : ι,
        (c r - ∑ i ∈ S, dot c (u i) * u i r) ^ 2 =
          (c r) ^ 2 - 2 * (c r * ∑ i ∈ S, dot c (u i) * u i r) +
          (∑ i ∈ S, dot c (u i) * u i r) ^ 2 := by
      intro r
      ring
    have hsplit : normSq w =
        normSq c - 2 * ∑ r : ι, (c r * ∑ i ∈ S, dot c (u i) * u i r) +
          ∑ r : ι, (∑ i ∈ S, dot c (u i) * u i r) ^ 2 := by
      unfold normSq w
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcross :
        ∑ r : ι, (c r * ∑ i ∈ S, dot c (u i) * u i r) = ∑ i ∈ S, (dot c (u i)) ^ 2 := by
      calc ∑ r : ι, (c r * ∑ i ∈ S, dot c (u i) * u i r)
          = ∑ r : ι, ∑ i ∈ S, dot c (u i) * (c r * u i r) := by
              congr 1; funext r
              rw [Finset.mul_sum]
              congr 1; funext i; ring
        _ = ∑ i ∈ S, ∑ r : ι, dot c (u i) * (c r * u i r) := Finset.sum_comm
        _ = ∑ i ∈ S, dot c (u i) * dot c (u i) := by
              congr 1; funext i
              rw [← Finset.mul_sum]; rfl
        _ = ∑ i ∈ S, (dot c (u i)) ^ 2 := by
              congr 1; funext i; ring
    have hdiag :
        ∑ r : ι, (∑ i ∈ S, dot c (u i) * u i r) ^ 2 = ∑ i ∈ S, (dot c (u i)) ^ 2 := by
      calc ∑ r : ι, (∑ i ∈ S, dot c (u i) * u i r) ^ 2
          = ∑ r : ι, ∑ i ∈ S, ∑ j ∈ S,
              (dot c (u i) * dot c (u j)) * (u i r * u j r) := by
              congr 1; funext r
              rw [sq, Finset.sum_mul]
              congr 1; funext i
              rw [Finset.mul_sum]
              congr 1; funext j; ring
        _ = ∑ i ∈ S, ∑ r : ι, ∑ j ∈ S,
              (dot c (u i) * dot c (u j)) * (u i r * u j r) := Finset.sum_comm
        _ = ∑ i ∈ S, ∑ j ∈ S, ∑ r : ι,
              (dot c (u i) * dot c (u j)) * (u i r * u j r) := by
              congr 1; funext i; exact Finset.sum_comm
        _ = ∑ i ∈ S, ∑ j ∈ S, (dot c (u i) * dot c (u j)) * dot (u i) (u j) := by
              congr 1; funext i; congr 1; funext j
              rw [← Finset.mul_sum]; rfl
        _ = ∑ i ∈ S, (dot c (u i)) ^ 2 := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [Finset.sum_eq_single i]
              · rw [dot_self, hunit i hi]; ring
              · intro j hj hji
                rw [horth i hi j hj hji.symm, mul_zero]
              · intro hni
                exact absurd hi hni
    rw [hsplit, hcross, hdiag]
    ring
  linarith

/-- An **orthonormal representation** of a graph `G` on `Fin n` in `ℝ^d` (Lovász 1979):
unit vectors `vec i ∈ ℝ^d` such that distinct non-adjacent vertices are orthogonal. -/
structure OrthonormalRep {n : ℕ} (G : Fin n → Fin n → Bool) (d : ℕ) where
  vec : Fin n → Fin d → ℝ
  unit : ∀ i : Fin n, normSq (vec i) = 1
  orth : ∀ i j : Fin n, i ≠ j → G i j = false → dot (vec i) (vec j) = 0

/-- A **Lovász representation** of `G` in `ℝ^d`: an orthonormal representation together with
a unit handle vector `handle ∈ ℝ^d`. -/
structure LovaszRep {n : ℕ} (G : Fin n → Fin n → Bool) (d : ℕ)
    extends OrthonormalRep G d where
  handle : Fin d → ℝ
  handle_unit : normSq handle = 1

/-- The set of valid upper bounds `t ≥ 0` witnessed by some finite-dimensional Lovász
representation `(u, c)` of `G` satisfying `∀ i, 1 ≤ t * ⟨c, u_i⟩²`. -/
def lovaszFeasible {n : ℕ} (G : Fin n → Fin n → Bool) : Set ℝ :=
  { t : ℝ | 0 ≤ t ∧ ∃ (d : ℕ) (R : LovaszRep G d),
      ∀ i : Fin n, (1 : ℝ) ≤ t * (dot R.handle (R.vec i)) ^ 2 }

/-- **Lovász $\vartheta$-function (1979)**:
`ϑ(G) = inf { t ≥ 0 | ∃ d, ∃ (u, c) ∈ LovaszRep G d, ∀ i, 1 ≤ t * ⟨c, u_i⟩² }`. -/
noncomputable def lovaszTheta {n : ℕ} (G : Fin n → Fin n → Bool) : ℝ :=
  sInf (lovaszFeasible G)

/-- Complement adjacency relation on `Fin n` (irreflexive): distinct non-edges of `G`
become edges of `graphCompl G`. -/
def graphCompl {n : ℕ} (G : Fin n → Fin n → Bool) (u v : Fin n) : Bool :=
  decide (u ≠ v ∧ G u v = false)

/-- **Complement Lovász number `θ̄(G) := ϑ(Gᶜ)`**: satisfies the Lovász Sandwich Theorem
`ω(G) ≤ θ̄(G) ≤ χ(G)` and is monotone increasing in the edge set of `G`. -/
noncomputable def thetaBar {n : ℕ} (G : Fin n → Fin n → Bool) : ℝ :=
  lovaszTheta (graphCompl G)

lemma lovaszFeasible_bddBelow {n : ℕ} (G : Fin n → Fin n → Bool) :
    BddBelow (lovaszFeasible G) :=
  ⟨0, fun _ ht => ht.1⟩

/-- Standard-basis Lovász representation in `ℝ^n` witnessing `n ∈ lovaszFeasible G` for
every graph `G` on `Fin n`. -/
theorem lovaszFeasible_card_mem {n : ℕ} (G : Fin n → Fin n → Bool) :
    (n : ℝ) ∈ lovaszFeasible G := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨by norm_num, 1,
      { vec := Fin.elim0
        unit := fun i => Fin.elim0 i
        orth := fun i => Fin.elim0 i
        handle := fun _ => 1
        handle_unit := by simp [normSq] },
      fun i => Fin.elim0 i⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hsq_sqrt : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
    refine ⟨le_of_lt hn_pos, n,
      { vec := fun i r => if r = i then (1 : ℝ) else 0
        unit := fun i => by
          unfold normSq
          rw [Finset.sum_eq_single i]
          · simp
          · intro r _ hri; simp [hri]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        orth := fun i j hij _ => by
          unfold dot
          apply Finset.sum_eq_zero
          intro r _
          by_cases hri : r = i
          · subst hri; simp [hij]
          · simp [hri]
        handle := fun _ => 1 / Real.sqrt (n : ℝ)
        handle_unit := by
          unfold normSq
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            div_pow, one_pow, hsq_sqrt]
          field_simp [ne_of_gt hn_pos] },
      fun i => by
        have hdot : dot (fun _ : Fin n => 1 / Real.sqrt (n : ℝ))
            (fun r : Fin n => if r = i then (1 : ℝ) else 0) = 1 / Real.sqrt (n : ℝ) := by
          unfold dot
          rw [Finset.sum_eq_single i]
          · simp
          · intro r _ hri; simp [hri]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hdot, div_pow, one_pow, hsq_sqrt]
        have hmul : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [ne_of_gt hn_pos]
        linarith⟩

lemma lovaszFeasible_nonempty {n : ℕ} (G : Fin n → Fin n → Bool) :
    (lovaszFeasible G).Nonempty :=
  ⟨(n : ℝ), lovaszFeasible_card_mem G⟩

lemma lovaszTheta_nonneg {n : ℕ} (G : Fin n → Fin n → Bool) :
    0 ≤ lovaszTheta G :=
  le_csInf (lovaszFeasible_nonempty G) fun _ ht => ht.1

lemma thetaBar_nonneg {n : ℕ} (G : Fin n → Fin n → Bool) :
    0 ≤ thetaBar G :=
  lovaszTheta_nonneg (graphCompl G)

lemma lovaszTheta_le_of_rep {n d : ℕ} {G : Fin n → Fin n → Bool}
    (R : LovaszRep G d) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ i : Fin n, (1 : ℝ) ≤ t * (dot R.handle (R.vec i)) ^ 2) :
    lovaszTheta G ≤ t :=
  csInf_le (lovaszFeasible_bddBelow G) ⟨ht0, d, R, ht⟩

lemma thetaBar_le_of_rep {n d : ℕ} {G : Fin n → Fin n → Bool}
    (R : LovaszRep (graphCompl G) d) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ i : Fin n, (1 : ℝ) ≤ t * (dot R.handle (R.vec i)) ^ 2) :
    thetaBar G ≤ t :=
  lovaszTheta_le_of_rep R ht0 ht

/-- **Antitonicity of Lovász $\vartheta$ (`[PROVED]`).** Adding edges to `G` relaxes the
orthogonality constraints and therefore cannot increase `ϑ(G)`. -/
theorem lovaszTheta_antitone {n : ℕ} {G₁ G₂ : Fin n → Fin n → Bool}
    (h : ∀ u v : Fin n, u ≠ v → G₁ u v = true → G₂ u v = true) :
    lovaszTheta G₂ ≤ lovaszTheta G₁ := by
  apply csInf_le_csInf (lovaszFeasible_bddBelow G₂) (lovaszFeasible_nonempty G₁)
  rintro t ⟨ht0, d, R, ht⟩
  refine ⟨ht0, d,
    { vec := R.vec
      unit := R.unit
      orth := fun i j hij hG₂ => by
        apply R.orth i j hij
        cases h1 : G₁ i j
        · rfl
        · have h2 := h i j hij h1
          rw [hG₂] at h2
          exact absurd h2 (by decide)
      handle := R.handle
      handle_unit := R.handle_unit },
    ht⟩

/-- **Monotonicity of `θ̄` (`[PROVED]`).** Adding edges to `G` can only increase
`θ̄(G) = ϑ(Gᶜ)`. -/
theorem thetaBar_mono {n : ℕ} {G₁ G₂ : Fin n → Fin n → Bool}
    (h : ∀ u v : Fin n, G₁ u v = true → G₂ u v = true) :
    thetaBar G₁ ≤ thetaBar G₂ := by
  unfold thetaBar
  apply lovaszTheta_antitone
  intro u v huv hcompl
  simp only [graphCompl, decide_eq_true_eq] at hcompl ⊢
  refine ⟨huv, ?_⟩
  cases h1 : G₁ u v
  · rfl
  · have h2 := h u v h1
    rw [hcompl.2] at h2
    exact absurd h2 (by decide)

theorem thetaBar_monotone (n : ℕ) : Monotone (@thetaBar n) := by
  intro G₁ G₂ hle
  exact thetaBar_mono fun u v h1 => Bool.le_iff_imp.mp (hle u v) h1

/-- **Graph Isomorphism Invariance of `ϑ` (`[PROVED]`).** -/
theorem lovaszTheta_of_equiv {n : ℕ} {G₁ G₂ : Fin n → Fin n → Bool}
    (e : Fin n ≃ Fin n) (he : ∀ u v : Fin n, G₁ u v = G₂ (e u) (e v)) :
    lovaszTheta G₁ = lovaszTheta G₂ := by
  have hsub : ∀ {H₁ H₂ : Fin n → Fin n → Bool} (f : Fin n ≃ Fin n),
      (∀ u v, H₁ u v = H₂ (f u) (f v)) → lovaszFeasible H₂ ⊆ lovaszFeasible H₁ := by
    intro H₁ H₂ f hf t ⟨ht0, d, R, ht⟩
    refine ⟨ht0, d,
      { vec := fun i => R.vec (f i)
        unit := fun i => R.unit (f i)
        orth := fun i j hij hH₁ => by
          apply R.orth (f i) (f j) (fun h => hij (f.injective h))
          rw [← hf i j, hH₁]
        handle := R.handle
        handle_unit := R.handle_unit },
      fun i => ht (f i)⟩
  have hset : lovaszFeasible G₁ = lovaszFeasible G₂ := by
    apply Set.Subset.antisymm
    · apply hsub e.symm
      intro u v
      have := he (e.symm u) (e.symm v)
      simpa using this.symm
    · exact hsub e he
  unfold lovaszTheta
  rw [hset]

/-- **Graph Isomorphism Invariance of `θ̄` (`[PROVED]`).** -/
theorem thetaBar_of_equiv {n : ℕ} {G₁ G₂ : Fin n → Fin n → Bool}
    (e : Fin n ≃ Fin n) (he : ∀ u v : Fin n, G₁ u v = G₂ (e u) (e v)) :
    thetaBar G₁ = thetaBar G₂ := by
  unfold thetaBar
  apply lovaszTheta_of_equiv e
  intro u v
  unfold graphCompl
  rw [he u v]
  by_cases huv : u = v
  · subst huv; simp
  · have heuv : e u ≠ e v := fun h => huv (e.injective h)
    simp [huv, heuv]

/-- Independent set predicate on `Fin n → Fin n → Bool`. -/
def isIndep {n : ℕ} (G : Fin n → Fin n → Bool) (I : Finset (Fin n)) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, u ≠ v → G u v = false

/-- Proper `m`-coloring predicate on `Fin n → Fin n → Bool`. -/
def IsProperColoring {n m : ℕ} (G : Fin n → Fin n → Bool) (χ : Fin n → Fin m) : Prop :=
  ∀ u v : Fin n, G u v = true → χ u ≠ χ v

/-- **Lovász Sandwich Lower Bound for `ϑ` (`[PROVED]`): `α(G) ≤ ϑ(G)`.**
Every independent set `I` of `G` satisfies `|I| ≤ ϑ(G)`. -/
theorem indep_le_lovaszTheta {n : ℕ} {G : Fin n → Fin n → Bool}
    {I : Finset (Fin n)} (hI : isIndep G I) :
    (I.card : ℝ) ≤ lovaszTheta G := by
  apply le_csInf (lovaszFeasible_nonempty G)
  rintro t ⟨ht0, d, R, ht⟩
  have hbessel : ∑ i ∈ I, (dot R.handle (R.vec i)) ^ 2 ≤ 1 := by
    calc ∑ i ∈ I, (dot R.handle (R.vec i)) ^ 2
        ≤ normSq R.handle :=
          bessel_ineq I R.vec R.handle
            (fun i _ => R.unit i)
            (fun i hi j hj hij => R.orth i j hij (hI i hi j hj hij))
      _ = 1 := R.handle_unit
  calc (I.card : ℝ)
      = ∑ _i ∈ I, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ I, t * (dot R.handle (R.vec i)) ^ 2 := Finset.sum_le_sum fun i _ => ht i
    _ = t * ∑ i ∈ I, (dot R.handle (R.vec i)) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ t * 1 := mul_le_mul_of_nonneg_left hbessel ht0
    _ = t := mul_one t

/-- **Lovász Sandwich Lower Bound for `θ̄` (`[PROVED]`): `ω(G) ≤ θ̄(G)`.**
Every clique `K` of `G` satisfies `|K| ≤ θ̄(G)`. -/
theorem clique_le_thetaBar {n : ℕ} {G : Fin n → Fin n → Bool}
    {K : Finset (Fin n)} (hK : isClique G K) :
    (K.card : ℝ) ≤ thetaBar G := by
  apply indep_le_lovaszTheta
  intro u hu v hv huv
  have hedge : G u v = true := hK u hu v hv huv
  simp [graphCompl, hedge]

/-- **Lovász Sandwich Upper Bound for `θ̄` (`[PROVED]`): `θ̄(G) ≤ χ(G)`.**
Every proper `m`-coloring `χ : Fin n → Fin m` of `G` yields `θ̄(G) ≤ m`. -/
theorem thetaBar_le_coloring {n m : ℕ} {G : Fin n → Fin n → Bool}
    {χ : Fin n → Fin m} (hχ : IsProperColoring G χ) :
    thetaBar G ≤ (m : ℝ) := by
  by_cases hm : m = 0
  · subst hm
    have hzero : n = 0 := by
      by_contra hn
      exact Fin.elim0 (χ ⟨0, Nat.pos_of_ne_zero hn⟩)
    subst hzero
    exact thetaBar_le_of_rep (d := 1)
      { vec := Fin.elim0
        unit := fun i => Fin.elim0 i
        orth := fun i => Fin.elim0 i
        handle := fun _ => (1 : ℝ)
        handle_unit := by simp [normSq] }
      (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
      (fun i => Fin.elim0 i)
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hsq_sqrt : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
    refine thetaBar_le_of_rep (d := m)
      { vec := fun i r => if r = χ i then (1 : ℝ) else 0
        unit := fun i => by
          unfold normSq
          rw [Finset.sum_eq_single (χ i)]
          · simp
          · intro r _ hri; simp [hri]
          · intro hi; exact absurd (Finset.mem_univ (χ i)) hi
        orth := fun i j hij hcompl => by
          have hedge : G i j = true := by
            simp only [graphCompl, decide_eq_false_iff_not, not_and] at hcompl
            cases hG : G i j
            · exact absurd hG (hcompl hij)
            · rfl
          have hne : χ i ≠ χ j := hχ i j hedge
          unfold dot
          apply Finset.sum_eq_zero
          intro r _
          by_cases hri : r = χ i
          · subst hri; simp [hne]
          · simp [hri]
        handle := fun _ => 1 / Real.sqrt (m : ℝ)
        handle_unit := by
          unfold normSq
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            div_pow, one_pow, hsq_sqrt]
          field_simp [ne_of_gt hm_pos] }
      (le_of_lt hm_pos)
      (fun i => by
        have hdot : dot (fun _ : Fin m => 1 / Real.sqrt (m : ℝ))
            (fun r : Fin m => if r = χ i then (1 : ℝ) else 0) = 1 / Real.sqrt (m : ℝ) := by
          unfold dot
          rw [Finset.sum_eq_single (χ i)]
          · simp
          · intro r _ hri; simp [hri]
          · intro hi; exact absurd (Finset.mem_univ (χ i)) hi
        rw [hdot, div_pow, one_pow, hsq_sqrt]
        have hmul : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp [ne_of_gt hm_pos]
        linarith)

/-- **Lovász Sandwich Theorem (1979) (`[PROVED]`).**
For every graph `G`, clique `K` in `G`, and proper `m`-coloring `χ` of `G`:
`|K| ≤ θ̄(G) ≤ m`. -/
theorem lovasz_sandwich {n m : ℕ} {G : Fin n → Fin n → Bool}
    {K : Finset (Fin n)} {χ : Fin n → Fin m}
    (hK : isClique G K) (hχ : IsProperColoring G χ) :
    (K.card : ℝ) ≤ thetaBar G ∧ thetaBar G ≤ (m : ℝ) :=
  ⟨clique_le_thetaBar hK, thetaBar_le_coloring hχ⟩

/-- **Lovász's Product Inequality (1979) (`[PROVED]`): `n ≤ ϑ(G) * θ̄(G)`.**
Proved by taking the tensor product `u_i ⊗ v_i` of orthonormal representations of `G` and
`Gᶜ`, which forms an orthonormal family of size `n`, and applying Bessel's inequality. -/
theorem card_le_lovaszTheta_mul_thetaBar {n : ℕ} (G : Fin n → Fin n → Bool) :
    (n : ℝ) ≤ lovaszTheta G * thetaBar G := by
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero]
    exact mul_nonneg (lovaszTheta_nonneg G) (thetaBar_nonneg G)
  · have hpair : ∀ t₁ ∈ lovaszFeasible G, ∀ t₂ ∈ lovaszFeasible (graphCompl G),
        (n : ℝ) ≤ t₁ * t₂ := by
      rintro t₁ ⟨ht₁0, d₁, R₁, ht₁⟩ t₂ ⟨ht₂0, d₂, R₂, ht₂⟩
      let w : Fin n → Fin d₁ × Fin d₂ → ℝ := fun i p => R₁.vec i p.1 * R₂.vec i p.2
      let e : Fin d₁ × Fin d₂ → ℝ := fun p => R₁.handle p.1 * R₂.handle p.2
      have hw_unit : ∀ i ∈ (Finset.univ : Finset (Fin n)), normSq (w i) = 1 := by
        intro i _
        unfold normSq w
        rw [Fintype.sum_prod_type]
        calc ∑ a : Fin d₁, ∑ b : Fin d₂, (R₁.vec i a * R₂.vec i b) ^ 2
            = ∑ a : Fin d₁, (R₁.vec i a) ^ 2 * ∑ b : Fin d₂, (R₂.vec i b) ^ 2 := by
                congr 1; funext a
                rw [Finset.mul_sum]
                congr 1; funext b; ring
          _ = (∑ a : Fin d₁, (R₁.vec i a) ^ 2) * (∑ b : Fin d₂, (R₂.vec i b) ^ 2) :=
                (Finset.sum_mul _ _ _).symm
          _ = normSq (R₁.vec i) * normSq (R₂.vec i) := rfl
          _ = 1 := by rw [R₁.unit i, R₂.unit i, mul_one]
      have he_unit : normSq e = 1 := by
        unfold normSq e
        rw [Fintype.sum_prod_type]
        calc ∑ a : Fin d₁, ∑ b : Fin d₂, (R₁.handle a * R₂.handle b) ^ 2
            = ∑ a : Fin d₁, (R₁.handle a) ^ 2 * ∑ b : Fin d₂, (R₂.handle b) ^ 2 := by
                congr 1; funext a
                rw [Finset.mul_sum]
                congr 1; funext b; ring
          _ = normSq R₁.handle * normSq R₂.handle := (Finset.sum_mul _ _ _).symm
          _ = 1 := by rw [R₁.handle_unit, R₂.handle_unit, mul_one]
      have hw_orth : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          ∀ j ∈ (Finset.univ : Finset (Fin n)), i ≠ j → dot (w i) (w j) = 0 := by
        intro i _ j _ hij
        have hfact : dot (w i) (w j) = dot (R₁.vec i) (R₁.vec j) * dot (R₂.vec i) (R₂.vec j) := by
          unfold dot w
          rw [Fintype.sum_prod_type]
          calc ∑ a : Fin d₁, ∑ b : Fin d₂, (R₁.vec i a * R₂.vec i b) * (R₁.vec j a * R₂.vec j b)
              = ∑ a : Fin d₁, (R₁.vec i a * R₁.vec j a) * ∑ b : Fin d₂, (R₂.vec i b * R₂.vec j b) := by
                  congr 1; funext a
                  rw [Finset.mul_sum]
                  congr 1; funext b; ring
            _ = (∑ a : Fin d₁, R₁.vec i a * R₁.vec j a) *
                (∑ b : Fin d₂, R₂.vec i b * R₂.vec j b) := (Finset.sum_mul _ _ _).symm
        rw [hfact]
        cases hG : G i j
        · rw [R₁.orth i j hij hG, zero_mul]
        · have hcompl : graphCompl G i j = false := by simp [graphCompl, hG]
          rw [R₂.orth i j hij hcompl, mul_zero]
      have hew_dot : ∀ i : Fin n,
          dot e (w i) = dot R₁.handle (R₁.vec i) * dot R₂.handle (R₂.vec i) := by
        intro i
        unfold dot e w
        rw [Fintype.sum_prod_type]
        calc ∑ a : Fin d₁, ∑ b : Fin d₂, (R₁.handle a * R₂.handle b) * (R₁.vec i a * R₂.vec i b)
            = ∑ a : Fin d₁, (R₁.handle a * R₁.vec i a) * ∑ b : Fin d₂, (R₂.handle b * R₂.vec i b) := by
                congr 1; funext a
                rw [Finset.mul_sum]
                congr 1; funext b; ring
          _ = (∑ a : Fin d₁, R₁.handle a * R₁.vec i a) *
              (∑ b : Fin d₂, R₂.handle b * R₂.vec i b) := (Finset.sum_mul _ _ _).symm
      have hbessel : ∑ i : Fin n, (dot e (w i)) ^ 2 ≤ 1 := by
        calc ∑ i : Fin n, (dot e (w i)) ^ 2
            ≤ normSq e := bessel_ineq Finset.univ w e hw_unit hw_orth
          _ = 1 := he_unit
      have hterm : ∀ i : Fin n, (1 : ℝ) ≤ (t₁ * t₂) * (dot e (w i)) ^ 2 := by
        intro i
        rw [hew_dot i, mul_pow]
        have h1 := ht₁ i
        have h2 := ht₂ i
        have hprod := mul_le_mul h1 h2 (by norm_num)
          (mul_nonneg ht₁0 (sq_nonneg _))
        linarith
      calc (n : ℝ)
          = ∑ _i : Fin n, (1 : ℝ) := by simp
        _ ≤ ∑ i : Fin n, (t₁ * t₂) * (dot e (w i)) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
        _ = (t₁ * t₂) * ∑ i : Fin n, (dot e (w i)) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (t₁ * t₂) * 1 := mul_le_mul_of_nonneg_left hbessel (mul_nonneg ht₁0 ht₂0)
        _ = t₁ * t₂ := mul_one _
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hstep1 : ∀ t₂ ∈ lovaszFeasible (graphCompl G), (n : ℝ) ≤ lovaszTheta G * t₂ := by
      intro t₂ ht₂
      have ht₂_pos : 0 < t₂ := by
        have hle := hpair (n : ℝ) (lovaszFeasible_card_mem G) t₂ ht₂
        nlinarith [ht₂.1]
      have hdiv : (n : ℝ) / t₂ ≤ lovaszTheta G := by
        apply le_csInf (lovaszFeasible_nonempty G)
        intro t₁ ht₁
        exact (div_le_iff₀ ht₂_pos).mpr (by linarith [hpair t₁ ht₁ t₂ ht₂])
      exact (div_le_iff₀ ht₂_pos).mp hdiv
    have htheta_pos : 0 < lovaszTheta G := by
      have hle := hstep1 (n : ℝ) (lovaszFeasible_card_mem (graphCompl G))
      nlinarith [lovaszTheta_nonneg G]
    have hdiv2 : (n : ℝ) / lovaszTheta G ≤ thetaBar G := by
      apply le_csInf (lovaszFeasible_nonempty (graphCompl G))
      intro t₂ ht₂
      exact (div_le_iff₀ htheta_pos).mpr (by linarith [hstep1 t₂ ht₂])
    have hfin := (div_le_iff₀ htheta_pos).mp hdiv2
    linarith

/-! ## Section 3: Tardos's Monotone Separating Function & Exponential Lower Bound -/

/-- **Tardos's Monotone Boolean Graph Function (1988).**
Given a graph `G` on `Fin n` and threshold `k : ℕ`, outputs `true` iff `k ≤ θ̄(G)`. -/
noncomputable def tardosFunc (n k : ℕ) (G : Fin n → Fin n → Bool) : Bool :=
  @decide ((k : ℝ) ≤ thetaBar G) (Classical.propDecidable _)

lemma tardosFunc_eq_true_iff {n k : ℕ} {G : Fin n → Fin n → Bool} :
    tardosFunc n k G = true ↔ (k : ℝ) ≤ thetaBar G := by
  unfold tardosFunc
  exact decide_eq_true_iff

lemma tardosFunc_eq_false_iff {n k : ℕ} {G : Fin n → Fin n → Bool} :
    tardosFunc n k G = false ↔ ¬ ((k : ℝ) ≤ thetaBar G) := by
  unfold tardosFunc
  exact decide_eq_false_iff_not

/-- **Monotonicity of `tardosFunc` (`[PROVED]`).** Adding edges to `G` can only flip
`tardosFunc n k G` from `false` to `true`. -/
theorem tardosFunc_monotone (n k : ℕ) : Monotone (tardosFunc n k) := by
  intro G₁ G₂ hle
  cases h1 : tardosFunc n k G₁
  · exact Bool.false_le _
  · have hge1 : (k : ℝ) ≤ thetaBar G₁ := tardosFunc_eq_true_iff.mp h1
    have hmono : thetaBar G₁ ≤ thetaBar G₂ := thetaBar_monotone n hle
    have h2 : tardosFunc n k G₂ = true := tardosFunc_eq_true_iff.mpr (le_trans hge1 hmono)
    rw [h2]

/-- Edge-vector monotonicity of `tardosFunc n k ∘ inputToGraph n` (`[PROVED]`). -/
theorem tardosFunc_input_monotone (n k : ℕ) :
    Monotone (fun x : Fin (numEdges n) → Bool => tardosFunc n k (inputToGraph n x)) := by
  intro x y hxy
  apply tardosFunc_monotone n k
  intro u v
  unfold inputToGraph
  split_ifs with h1 h2
  · exact hxy (edgeEquiv n ⟨(u, v), h1⟩)
  · exact hxy (edgeEquiv n ⟨(v, u), h2⟩)
  · exact le_refl false

/-- **`tardosFunc` Separates `k`-Cliques from `(k - 1)`-Colorings (`[PROVED]`).**
By the Lovász Sandwich Theorem, `tardosFunc n k` evaluates to `true` on every `k`-clique
graph `cliqueGraph K` and to `false` on every `(k - 1)`-coloring graph `coloringGraph χ`. -/
theorem tardosFunc_separates (n k : ℕ) (hk : 1 ≤ k) :
    SeparatesCliqueColoring n k (tardosFunc n k) := by
  refine ⟨?_, ?_⟩
  · intro K hK
    rw [tardosFunc_eq_true_iff]
    have hcl : isClique (cliqueGraph K) K := by
      intro u hu v hv huv
      simp [cliqueGraph, hu, hv, huv]
    have hle := clique_le_thetaBar hcl
    rwa [hK] at hle
  · intro χ
    rw [tardosFunc_eq_false_iff]
    have hprop : IsProperColoring (coloringGraph χ) χ := by
      intro u v h
      simpa [coloringGraph] using h
    have hle : thetaBar (coloringGraph χ) ≤ ((k - 1 : ℕ) : ℝ) := thetaBar_le_coloring hprop
    have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by
      exact_mod_cast Nat.sub_lt (by omega) (by omega)
    linarith

/-- **Tardos (1988) General Monotone Circuit Lower Bound (`[PROVED]`, `[BARRIER]`).** -/
theorem tardos_monotone_circuit_lb_general
    (n k l p : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (hl : 2 ≤ l) (hlk : l + 1 ≤ k) (hp : 2 ≤ p)
    (hkl : 2 * Nat.choose l 2 ≤ k - 1)
    (C : MonotoneCircuit (numEdges n))
    (hC : ComputesGraphFunc n (tardosFunc n k) C) :
    n ^ (l + 1) ≤ C.size * (sunflowerBound l p) ^ 2 * k ^ (l + 1) ∨
    (k - 1) ^ p ≤ 2 * C.size * (sunflowerBound l p) ^ 2 * (Nat.choose l 2) ^ p :=
  razborov_separates_lower_bound n k l p hk hkn hl hlk hp hkl C
    (computesGraphFunc_separates hC (tardosFunc_separates n k (by omega)))

/-- **Tardos (1988) Explicit Exponential Monotone Circuit Lower Bound (`[PROVED]`, `[BARRIER]`).**
For every `l ≥ 30` and `n ≥ 6 * l ^ 8`, taking `k = 2 * l ^ 2 + 1`, every monotone circuit
computing Tardos's Lovász-threshold function `tardosFunc n k` on `n`-vertex graphs has size
at least `2 ^ l` (an explicit `2 ^ Ω(n ^ (1 / 8))` exponential lower bound).

*Epistemic note:* While `tardosFunc` is the idealized exact real-valued $\bar{\vartheta}$
threshold, Tardos (1988) constructs an $\varepsilon$-approximate polynomial-time monotone
separator via SDP / the ellipsoid method (Grötschel–Lovász–Schrijver 1981, cited from
literature and not formalized in Lean) that likewise satisfies `SeparatesCliqueColoring`
and therefore inherits the same `2 ^ Ω(n ^ (1 / 8))` monotone circuit lower bound via
`monotone_circuit_lb_of_separates`, establishing an exponential gap between monotone and
general circuit complexity. -/
theorem tardos_monotone_circuit_lb
    (l n : ℕ) (hl : 30 ≤ l) (hn : 6 * l ^ 8 ≤ n)
    (C : MonotoneCircuit (numEdges n))
    (hC : ComputesGraphFunc n (tardosFunc n (2 * l ^ 2 + 1)) C) :
    2 ^ l ≤ C.size :=
  monotone_circuit_lb_of_separates l n hl hn C
    (computesGraphFunc_separates hC (tardosFunc_separates n (2 * l ^ 2 + 1) (by omega)))

/-- **Tardos (1988) Super-Polynomial Monotone Circuit Lower Bound (`[PROVED]`, `[BARRIER]`).** -/
theorem tardos_monotone_circuit_superpolynomial (c : ℕ) :
    ∃ n k : ℕ, 2 ≤ k ∧ k ≤ n ∧
      ∀ C : MonotoneCircuit (numEdges n),
        ComputesGraphFunc n (tardosFunc n k) C → n ^ c < C.size := by
  obtain ⟨n, k, hk, hkn, hlb⟩ := monotone_circuit_superpolynomial_of_separates c
  refine ⟨n, k, hk, hkn, fun C hC => ?_⟩
  exact hlb C (computesGraphFunc_separates hC (tardosFunc_separates n k (by omega)))

/-- **Tardos (1988) Strong Super-Polynomial Lower Bound for All Large `n` (`[PROVED]`,
`[BARRIER]`).** -/
theorem tardos_monotone_circuit_superpolynomial_for_all_large_n (c : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ k : ℕ, 2 ≤ k ∧ k ≤ n ∧
      ∀ C : MonotoneCircuit (numEdges n),
        ComputesGraphFunc n (tardosFunc n k) C → n ^ c < C.size := by
  obtain ⟨N₀, hN₀⟩ := monotone_circuit_superpolynomial_of_separates_for_all_large_n c
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨k, hk, hkn, hlb⟩ := hN₀ n hn
  refine ⟨k, hk, hkn, fun C hC => ?_⟩
  exact hlb C (computesGraphFunc_separates hC (tardosFunc_separates n k (by omega)))

/-! ## Section 4: Concrete Expressivity Witnesses (`C₅` Umbrella & `K₃` Separation) -/

/-! ### Witness 1: The 5-Cycle `C₅` and Lovász's 3D Umbrella (`ω = 2 < θ̄ = √5 < χ = 3`) -/

/-- Adjacency matrix of the 5-cycle `C₅` on `Fin 5`. -/
def cycle5 (u v : Fin 5) : Bool :=
  decide (v = u + 1 ∨ u = v + 1)

lemma cycle5_symm (u v : Fin 5) : cycle5 u v = cycle5 v u := by
  revert u v; decide

lemma cycle5_irrefl (u : Fin 5) : cycle5 u u = false := by
  revert u; decide

/-- `C₅` contains a 2-clique (`{0, 1}`). -/
theorem cycle5_has_clique_two : hasClique 5 2 cycle5 := by
  refine ⟨{(0 : Fin 5), 1}, by decide, ?_⟩
  intro u hu v hv huv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl huv
  · decide
  · decide
  · exact absurd rfl huv

/-- `C₅` is triangle-free: no 3-element subset of `Fin 5` is a clique in `C₅`. -/
theorem cycle5_no_clique_three : ¬ hasClique 5 3 cycle5 := by
  rintro ⟨S, hScard, hScl⟩
  have h1 : ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S, u ≠ v ∧ u ≠ w ∧ v ≠ w := by
    have hne1 : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu⟩ := hne1
    have hne2 : (S.erase u).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hu]; omega
    obtain ⟨v, hv⟩ := hne2
    have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    have hvS : v ∈ S := (Finset.mem_erase.mp hv).2
    have hne3 : ((S.erase u).erase v).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]; omega
    obtain ⟨w, hw⟩ := hne3
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    have hwS : w ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
    exact ⟨u, hu, v, hvS, w, hwS, hvu.symm, hwu.symm, hwv.symm⟩
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := h1
  have e1 := hScl u hu v hv huv
  have e2 := hScl u hu w hw huw
  have e3 := hScl v hv w hw hvw
  have hno : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
      cycle5 a b = true → cycle5 a c = true → cycle5 b c = true → False := by
    decide
  exact hno u v w huv huw hvw e1 e2 e3

/-- **`ω(C₅) = 2` (`[PROVED]`).** `C₅` has a 2-clique and no clique of size `≥ 3`. -/
theorem cycle5_omega_eq_two :
    hasClique 5 2 cycle5 ∧ ∀ k : ℕ, 3 ≤ k → ¬ hasClique 5 k cycle5 := by
  refine ⟨cycle5_has_clique_two, fun k hk ⟨S, hScard, hScl⟩ => ?_⟩
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ S.card)
  exact cycle5_no_clique_three
    ⟨T, hTcard, fun u hu v hv huv => hScl u (hTS hu) v (hTS hv) huv⟩

/-- `C₅` has a proper 3-coloring (`[PROVED]`). -/
theorem cycle5_three_colorable : ∃ χ : Fin 5 → Fin 3, IsProperColoring cycle5 χ := by
  refine ⟨![(0 : Fin 3), 1, 0, 1, 2], ?_⟩
  intro u v
  revert u v
  decide

/-- `C₅` is NOT 2-colorable (`[PROVED]`): hence `χ(C₅) = 3`. -/
theorem cycle5_not_two_colorable : ¬ ∃ χ : Fin 5 → Fin 2, IsProperColoring cycle5 χ := by
  rintro ⟨χ, hχ⟩
  have h01 : χ 0 ≠ χ 1 := hχ 0 1 (by decide)
  have h12 : χ 1 ≠ χ 2 := hχ 1 2 (by decide)
  have h23 : χ 2 ≠ χ 3 := hχ 2 3 (by decide)
  have h34 : χ 3 ≠ χ 4 := hχ 3 4 (by decide)
  have h40 : χ 4 ≠ χ 0 := hχ 4 0 (by decide)
  have hval : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by fin_cases a <;> simp
  rcases hval (χ 0) with c0 | c0 <;> rcases hval (χ 1) with c1 | c1 <;>
    rcases hval (χ 2) with c2 | c2 <;> rcases hval (χ 3) with c3 | c3 <;>
    rcases hval (χ 4) with c4 | c4 <;> simp_all

/-! #### Explicit 3D Lovász Umbrella Coordinates for `C₅` -/

/-- Exact radical coordinates of `cos(2π/5)`, `cos(4π/5)`, `sin(2π/5)`, `sin(4π/5)`. -/
noncomputable def pentCos1 : ℝ := (Real.sqrt 5 - 1) / 4
noncomputable def pentCos2 : ℝ := -(Real.sqrt 5 + 1) / 4
noncomputable def pentSin1 : ℝ := Real.sqrt ((5 + Real.sqrt 5) / 8)
noncomputable def pentSin2 : ℝ := Real.sqrt ((5 - Real.sqrt 5) / 8)

/-- Radial and axial parameters of Lovász's 3D umbrella:
`r = √((5 - √5) / 5)` and `z = √(√5 / 5)` satisfy `r² + z² = 1` and
`r² * (-(√5 + 1) / 4) + z² = 0`. -/
noncomputable def umbR : ℝ := Real.sqrt ((5 - Real.sqrt 5) / 5)
noncomputable def umbZ : ℝ := Real.sqrt (Real.sqrt 5 / 5)

private lemma sqrt5_sq : (Real.sqrt 5) ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt5_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  have hsq : (2 : ℝ) ^ 2 < (Real.sqrt 5) ^ 2 := by rw [sqrt5_sq]; norm_num
  nlinarith [Real.sqrt_nonneg 5]

private lemma sqrt5_lt_three : Real.sqrt 5 < 3 := by
  have hsq : (Real.sqrt 5) ^ 2 < (3 : ℝ) ^ 2 := by rw [sqrt5_sq]; norm_num
  nlinarith [Real.sqrt_nonneg 5]

private lemma pentSin1_sq : pentSin1 ^ 2 = (5 + Real.sqrt 5) / 8 := by
  unfold pentSin1
  exact Real.sq_sqrt (by linarith [Real.sqrt_nonneg 5])

private lemma pentSin2_sq : pentSin2 ^ 2 = (5 - Real.sqrt 5) / 8 := by
  unfold pentSin2
  exact Real.sq_sqrt (by linarith [sqrt5_lt_three])

private lemma pentSin1_mul_pentSin2 : pentSin1 * pentSin2 = Real.sqrt 5 / 4 := by
  unfold pentSin1 pentSin2
  have hnonneg : 0 ≤ (5 + Real.sqrt 5) / 8 := by linarith [Real.sqrt_nonneg 5]
  rw [← Real.sqrt_mul hnonneg]
  have hprod : ((5 + Real.sqrt 5) / 8) * ((5 - Real.sqrt 5) / 8) = 5 / 16 := by
    nlinarith [sqrt5_sq]
  rw [hprod, Real.sqrt_div (by norm_num)]
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h16]

private lemma pentCos1_sq_add_sin1_sq : pentCos1 ^ 2 + pentSin1 ^ 2 = 1 := by
  rw [pentSin1_sq]; unfold pentCos1; nlinarith [sqrt5_sq]

private lemma pentCos2_sq_add_sin2_sq : pentCos2 ^ 2 + pentSin2 ^ 2 = 1 := by
  rw [pentSin2_sq]; unfold pentCos2; nlinarith [sqrt5_sq]

private lemma pentCos1_mul_cos2_sub_sin :
    pentCos1 * pentCos2 - pentSin1 * pentSin2 = -(Real.sqrt 5 + 1) / 4 := by
  rw [pentSin1_mul_pentSin2]; unfold pentCos1 pentCos2; nlinarith [sqrt5_sq]

private lemma pentCos1_sq_sub_sin1_sq :
    pentCos1 ^ 2 - pentSin1 ^ 2 = -(Real.sqrt 5 + 1) / 4 := by
  rw [pentSin1_sq]; unfold pentCos1; nlinarith [sqrt5_sq]

private lemma umbR_sq : umbR ^ 2 = (5 - Real.sqrt 5) / 5 := by
  unfold umbR
  exact Real.sq_sqrt (by linarith [sqrt5_lt_three])

private lemma umbZ_sq : umbZ ^ 2 = Real.sqrt 5 / 5 := by
  unfold umbZ
  exact Real.sq_sqrt (by linarith [Real.sqrt_nonneg 5])

private lemma umbR_sq_add_umbZ_sq : umbR ^ 2 + umbZ ^ 2 = 1 := by
  rw [umbR_sq, umbZ_sq]; ring

private lemma umb_orth_cancel :
    umbR ^ 2 * (-(Real.sqrt 5 + 1) / 4) + umbZ ^ 2 = 0 := by
  rw [umbR_sq, umbZ_sq]
  nlinarith [sqrt5_sq]

/-- 2D regular pentagram unit vectors `v_k = (cos(4πk/5), sin(4πk/5))` for `k ∈ Fin 5`. -/
noncomputable def pentVec : Fin 5 → Fin 2 → ℝ
  | 0 => ![1, 0]
  | 1 => ![pentCos2, pentSin2]
  | 2 => ![pentCos1, -pentSin1]
  | 3 => ![pentCos1, pentSin1]
  | 4 => ![pentCos2, -pentSin2]

private lemma pentVec_unit (i : Fin 5) :
    (pentVec i 0) ^ 2 + (pentVec i 1) ^ 2 = 1 := by
  fin_cases i
  · simp [pentVec]
  · simpa [pentVec] using pentCos2_sq_add_sin2_sq
  · simpa [pentVec, neg_sq] using pentCos1_sq_add_sin1_sq
  · simpa [pentVec] using pentCos1_sq_add_sin1_sq
  · simpa [pentVec, neg_sq] using pentCos2_sq_add_sin2_sq

private lemma pentVec_cycle5_dot {i j : Fin 5} (hij : cycle5 i j = true) :
    pentVec i 0 * pentVec j 0 + pentVec i 1 * pentVec j 1 = -(Real.sqrt 5 + 1) / 4 := by
  fin_cases i <;> fin_cases j <;> simp_all [cycle5, pentVec]
  · unfold pentCos2; ring
  · unfold pentCos2; ring
  · unfold pentCos2; ring
  · linarith [pentCos1_mul_cos2_sub_sin]
  · linarith [pentCos1_mul_cos2_sub_sin]
  · linarith [pentCos1_sq_sub_sin1_sq]
  · linarith [pentCos1_sq_sub_sin1_sq]
  · linarith [pentCos1_mul_cos2_sub_sin]
  · unfold pentCos2; ring
  · linarith [pentCos1_mul_cos2_sub_sin]

/-- **Lovász's 3D Umbrella Representation of `C₅ᶜ` (`[PROVED]`).**
The five unit ribs `u_k = (r * cos(4πk/5), r * sin(4πk/5), z) ∈ ℝ³` are mutually orthogonal
along every edge of `C₅`, and each makes equal inner product `z = (5)^(-1/4)` with the axial
handle `c = (0, 0, 1)`. -/
noncomputable def lovaszUmbrellaC5 : LovaszRep (graphCompl cycle5) 3 where
  vec i := ![umbR * pentVec i 0, umbR * pentVec i 1, umbZ]
  unit i := by
    unfold normSq
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    have hcalc : (umbR * pentVec i 0) ^ 2 + (umbR * pentVec i 1) ^ 2 + umbZ ^ 2 =
        umbR ^ 2 * ((pentVec i 0) ^ 2 + (pentVec i 1) ^ 2) + umbZ ^ 2 := by ring
    rw [hcalc, pentVec_unit i, mul_one, umbR_sq_add_umbZ_sq]
  orth i j hij hcompl := by
    have hedge : cycle5 i j = true := by
      simp only [graphCompl, decide_eq_false_iff_not, not_and] at hcompl
      cases hG : cycle5 i j
      · exact absurd hG (hcompl hij)
      · rfl
    unfold dot
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    have hcalc : (umbR * pentVec i 0) * (umbR * pentVec j 0) +
        (umbR * pentVec i 1) * (umbR * pentVec j 1) + umbZ * umbZ =
        umbR ^ 2 * (pentVec i 0 * pentVec j 0 + pentVec i 1 * pentVec j 1) + umbZ ^ 2 := by ring
    rw [hcalc, pentVec_cycle5_dot hedge, umb_orth_cancel]
  handle := ![(0 : ℝ), 0, 1]
  handle_unit := by
    unfold normSq
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    norm_num

/-- **Upper Bound `θ̄(C₅) ≤ √5` via Lovász's 3D Umbrella (`[PROVED]`).** -/
theorem thetaBar_cycle5_le_sqrt5 : thetaBar cycle5 ≤ Real.sqrt 5 := by
  refine thetaBar_le_of_rep lovaszUmbrellaC5 (Real.sqrt_nonneg 5) ?_
  intro i
  have hdot : dot lovaszUmbrellaC5.handle (lovaszUmbrellaC5.vec i) = umbZ := by
    unfold dot lovaszUmbrellaC5
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    ring
  rw [hdot, umbZ_sq]
  have hmul : Real.sqrt 5 * (Real.sqrt 5 / 5) = 1 := by
    have hsq : Real.sqrt 5 * Real.sqrt 5 = 5 := by
      rw [← sq, sqrt5_sq]
    linarith [show Real.sqrt 5 * (Real.sqrt 5 / 5) = (Real.sqrt 5 * Real.sqrt 5) / 5 by ring]
  linarith

/-- **Lower Bound `2 ≤ θ̄(C₅)` from `ω(C₅) = 2` (`[PROVED]`).** -/
theorem two_le_thetaBar_cycle5 : (2 : ℝ) ≤ thetaBar cycle5 := by
  obtain ⟨K, hKcard, hKcl⟩ := cycle5_has_clique_two
  have hle := clique_le_thetaBar hKcl
  rw [hKcard] at hle
  simpa using hle

/-- Self-complementarity automorphism `i ↦ 2 * i` of `C₅` in `Fin 5`. -/
def cycle5ComplEquiv : Fin 5 ≃ Fin 5 where
  toFun i := 2 * i
  invFun i := 3 * i
  left_inv i := by revert i; decide
  right_inv i := by revert i; decide

lemma cycle5_self_complementary (u v : Fin 5) :
    cycle5 u v = graphCompl cycle5 (cycle5ComplEquiv u) (cycle5ComplEquiv v) := by
  revert u v; decide

/-- **Lower Bound `√5 ≤ θ̄(C₅)` via Self-Complementarity and Lovász's Product Bound
(`[PROVED]`).** -/
theorem sqrt5_le_thetaBar_cycle5 : Real.sqrt 5 ≤ thetaBar cycle5 := by
  have heq : lovaszTheta cycle5 = thetaBar cycle5 :=
    lovaszTheta_of_equiv cycle5ComplEquiv cycle5_self_complementary
  have hprod : (5 : ℝ) ≤ lovaszTheta cycle5 * thetaBar cycle5 := by
    simpa using card_le_lovaszTheta_mul_thetaBar cycle5
  rw [heq] at hprod
  have hnonneg : 0 ≤ thetaBar cycle5 := thetaBar_nonneg cycle5
  have hsq : (Real.sqrt 5) ^ 2 ≤ (thetaBar cycle5) ^ 2 := by
    rw [sqrt5_sq, sq]
    exact hprod
  nlinarith [Real.sqrt_nonneg 5]

/-- **Lovász's Theorem on `C₅` (`[PROVED]`): `θ̄(C₅) = √5`.** -/
theorem thetaBar_cycle5_eq_sqrt5 : thetaBar cycle5 = Real.sqrt 5 :=
  le_antisymm thetaBar_cycle5_le_sqrt5 sqrt5_le_thetaBar_cycle5

/-- **Strict Sandwich Separation on `C₅` (`[PROVED]`): `ω(C₅) = 2 < θ̄(C₅) = √5 < 3 = χ(C₅)`.**
This witnesses that `θ̄` strictly separates both the clique number and the chromatic number. -/
theorem thetaBar_cycle5_strict_sandwich :
    (2 : ℝ) < thetaBar cycle5 ∧ thetaBar cycle5 < 3 := by
  rw [thetaBar_cycle5_eq_sqrt5]
  exact ⟨sqrt5_gt_two, sqrt5_lt_three⟩

/-- Evaluation of `tardosFunc` on `C₅`: `true` at threshold `2`, `false` at threshold `3`. -/
theorem tardosFunc_cycle5_values :
    tardosFunc 5 2 cycle5 = true ∧ tardosFunc 5 3 cycle5 = false := by
  refine ⟨?_, ?_⟩
  · rw [tardosFunc_eq_true_iff]
    exact two_le_thetaBar_cycle5
  · rw [tardosFunc_eq_false_iff]
    have hlt : thetaBar cycle5 < 3 := thetaBar_cycle5_strict_sandwich.2
    push_cast
    linarith

/-! ### Witness 2: Complete Graphs `K_n` (`θ̄(K₃) = 3`) and Concrete Separation -/

/-- Adjacency matrix of the complete graph `K_n` on `Fin n`. -/
def completeGraph (n : ℕ) (u v : Fin n) : Bool :=
  decide (u ≠ v)

/-- **Exact Value `θ̄(K_n) = n` (`[PROVED]`).** -/
theorem thetaBar_completeGraph (n : ℕ) : thetaBar (completeGraph n) = (n : ℝ) := by
  apply le_antisymm
  · have hprop : IsProperColoring (completeGraph n) (id : Fin n → Fin n) := by
      intro u v h
      simpa [completeGraph] using h
    exact thetaBar_le_coloring hprop
  · have hcl : isClique (completeGraph n) (Finset.univ : Finset (Fin n)) := by
      intro u _ v _ huv
      simp [completeGraph, huv]
    have hle := clique_le_thetaBar hcl
    simpa using hle

/-- **`θ̄(K₃) = 3` (`[PROVED]`).** -/
theorem thetaBar_K3 : thetaBar (completeGraph 3) = 3 := by
  simpa using thetaBar_completeGraph 3

/-- Concrete 2-coloring of 3 vertices producing a 2-colorable graph on `Fin 3`. -/
def twoColoring3 : Fin 3 → Fin 2
  | 0 => 0
  | 1 => 1
  | 2 => 0

/-- **Concrete `K₃` vs. 2-Colorable Separation Witness (`[PROVED]`).**
At `n = 3, k = 3`, `tardosFunc 3 3` evaluates to `true` on `K₃` and `false` on the
2-colorable graph `coloringGraph twoColoring3`. -/
theorem tardosFunc_K3_separation_witness :
    tardosFunc 3 3 (completeGraph 3) = true ∧
    tardosFunc 3 3 (coloringGraph twoColoring3) = false := by
  refine ⟨?_, ?_⟩
  · rw [tardosFunc_eq_true_iff, thetaBar_K3]
    norm_num
  · exact (tardosFunc_separates 3 3 (by omega)).2 twoColoring3

end ComplexityTheory.TardosMonotoneGap
