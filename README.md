# Lean Complexity Theory

[![Lean 4 Build & Verify](https://github.com/mcmorrod-web/lean-complexity-theory/actions/workflows/ci.yml/badge.svg)](https://github.com/mcmorrod-web/lean-complexity-theory/actions/workflows/ci.yml)
[![Lean](https://img.shields.io/badge/Lean-v4.33.1-blue.svg)](https://lean-lang.org/)
[![License](https://img.shields.io/badge/License-Apache_2.0-green.svg)](LICENSE)
[![Sorry](https://img.shields.io/badge/sorry-0-brightgreen.svg)](scripts/verify.sh)

A kernel-verified **Lean 4** (`v4.33.1`, Mathlib `v4.33.1`) library of foundational **computational complexity theory**: **60 authored modules (131,753 LoC, 3,862 proved theorems/lemmas)** compiling together under strict `lake --wfail build` with **zero `sorry`**, **zero custom axioms**, and **zero warnings**.

Highlights include the **complete 4-Barrier Tetrad of $\mathsf{P}$-vs-$\mathsf{NP}$** (Baker–Gill–Solovay **Relativization**, Razborov–Rudich **Natural Proofs**, Aaronson–Wigderson **All-Finite-Field Algebrization**, and Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam **CHOPRS Locality Barrier** + Oliveira–Santhanam Hardness Magnification), **Berkowitz–Wegener Slice-Function Transfer** (`monotone size ≤ 2s + O(n³)` on every `k`-slice), **HMPST (1993) Depth-2 Threshold Circuit Lower Bounds** (`IP₂ ∉ MAJ ∘ THR` via Lindsey's Lemma & dyadic halfspace decomposition), **Exact Exponential Algorithms & Pseudo-Polynomial Trap** (Held–Karp $O(n^2 2^n)$ asymmetric TSP, Horowitz–Sahni $O(2^{n/2})$ Subset-Sum, Bellman binary bit-length trap), **LP/SDP Integrality Gaps** (SAT-LP all-$\frac{1}{2}$, Vertex Cover $2(n-1)/n \to 2$, Goemans–Williamson $C_5$ SDP $5(5+\sqrt{5})/8 > 4$), **FMPTW Stable-Set Extended Formulations** ($\mathrm{xc}(\mathrm{STAB}(G_n)) \ge (3/2)^n$ on $2n^2$ vertices), **Atserias–Dalmau Local Consistency ↔ Resolution Width** (with $K_4$ Tseitin barrier), **XORSAT Clustering Counterexample** ($\mathsf{XORSAT} \in \mathsf{P}$ via $\mathbb{F}_2$ Gaussian elimination + Hadamard $3$-XOR clustering), **BBCMW Quantum Query Polynomial Method** ($\Omega(n)$ `PARITY`/`OR` lower bounds + Deutsch 1-query witness), **Concrete Cook–Levin Theorem** ($\mathsf{SAT}$ & $3\text{-}\mathsf{SAT}$ $\mathsf{NP}$-completeness for `FinTM2` + linear-size Tseitin), **Concrete Sipser–Gács–Lautemann** ($\mathsf{BPP} \subseteq \Sigma_2^p \cap \Pi_2^p$) & **Concrete Karp–Lipton** ($\mathsf{NP} \subseteq \mathsf{P/poly} \implies \mathsf{PH} = \Sigma_2^p$), **Valiant's `#P`-Completeness of the Permanent** (exact $4 \times 4$ XOR/clause gadgets + $\mathbb{Z} \to \mathbb{N} \to \{0,1\}$ reductions), **Concrete Deterministic Time & Space Hierarchy Theorems** ($\mathsf{P} \subsetneq \mathsf{EXP}$, $\mathsf{L} \subsetneq \mathsf{PSPACE} \subsetneq \mathsf{EXPSPACE}$), **Fagin's Theorem** ($\mathsf{NP} = \exists\mathsf{SO}$, $\mathsf{coNP} = \forall\mathsf{SO}$, $\mathsf{FO} \subsetneq \exists\mathsf{SO}$), **Full End-to-End Razborov–Smolensky** ($\mathsf{PARITY} \notin \mathsf{AC}^0[p]$, $\mathsf{AC}^0[2] \nsubseteq \mathsf{AC}^0[p]$ for every odd prime $p$), **Ryan Williams's Non-Relativizing Algorithmic Method** (`Fast Circuit-SAT ⟹ NEXP ⊈ P/poly`, Nisan–Wigderson PRG, BFNW, IKW Easy Witness Lemma), **Impagliazzo–Wigderson (1997) Derandomization** (`E ⊈ SIZE(2^{εn}) ⟹ BPP = P`, Yao Next-Bit Test, Expander-Walk XOR Lemma, Multilinear LDE), **Hartmanis–Hopcroft (1976) Formal Oracle Independence** + **Ladner (1975)** + **Mahaney (1982)**, **Kannan (1982)** ($\Sigma_2^p \nsubseteq \mathrm{SIZE}(n^k)$) + **Kaibel–Weltge / Fiorini et al. / Rothvoß** asymmetric extended formulations, **Shamir's $\mathsf{IP} = \mathsf{PSPACE}$**, **Toda's `PH ⊆ P^{#P[1]}`**, **PCP Theorem Pillars** (BLR, Hadamard PCP, Dinur Gap Amplification), **Valiant's Algebraic Complexity** ($\mathsf{VP}$/$\mathsf{VNP}$, **Baur–Strassen Partial Derivative Theorem**, Bird $\det \in \mathsf{VP}$), **Full Iterated Håstad Depth-`d` $\mathsf{AC}^0 \subsetneq \mathsf{NC}^1$**, **Razborov / Alon–Boppana Monotone $\mathsf{CLIQUE}$**, **Ben-Sasson–Wigderson Resolution**, **Yannakakis Extended Formulations**, **Savitch** & **Immerman–Szelepcsényi** ($\mathsf{NL}=\mathsf{coNL}$), **Barrington**, **Catalytic $\mathrm{SL}_3(\mathbb{F}_2)$**, **Impagliazzo Hardcore**, **Goldreich–Levin**, **Korten Range Avoidance**, **Karchmer–Wigderson**, **Blum Abstract Complexity**, **Hennie–Rabin**, **Ehrenfeucht–Fraïssé**, **Markov (1957, 1963)** negation-limited circuits, **Cook–Reckhow / Pudlák `p`-optimal proof systems under `P = NP`**, and **Square-Root Sum polynomial-time reduction**.

> **Epistemic Hygiene Note:** Every theorem proved in this repository is a classical or previously published result in computational complexity theory (or a structural barrier / conditional implication). This repository provides verified formalization infrastructure and makes **no claim of progress** toward resolving $\mathsf{P} \stackrel{?}{=} \mathsf{NP}$.

---

## Quick Start

Requires [`elan`](https://github.com/leanprover/elan) (automatically installs `leanprover/lean4:v4.33.1`).

```bash
git clone https://github.com/mcmorrod-web/lean-complexity-theory.git
cd lean-complexity-theory
lake exe cache get
./scripts/verify.sh
```

`./scripts/verify.sh` checks that zero `sorry`, `admit`, or custom `axiom` declarations exist anywhere in `LeanComplexity/` or `LeanComplexity.lean`, and builds all 62 modules (`LeanComplexity.BitstringEncoding`, `LeanComplexity.Complexity`, and all 60 authored modules) with `lake --wfail build`.

---

## Companion Paper

The companion paper — [*The Complete $\mathsf{P}$-vs.-$\mathsf{NP}$ Four-Barrier Tetrad, Algorithmic Lower Bounds, and Structural Complexity in Lean 4*](paper/main.pdf) ([LaTeX source](paper/main.tex)) — documents the formal architecture, theorem statements, Woeginger barrier/failure-mode taxonomy, verification metrics, upstream ecosystem contributions, and related work across Lean 4, Coq/Rocq, and Isabelle/HOL.

---

## Module Inventory (60 Authored Modules — 131,753 LoC)

### 1. The Complete 4-Barrier Tetrad, Oracle Independence & Non-Relativizing Breakthrough `[BARRIER]`
| Module | Lines | Core Verified Results |
|---|---:|---|
| [`RelativizationBarrier.lean`](LeanComplexity/RelativizationBarrier.lean) | 2,313 | Baker–Gill–Solovay (1975) over countable `OracleTM`: $\exists A,\;\mathsf{P}^A = \mathsf{NP}^A$ and $\exists B,\;\mathsf{P}^B \neq \mathsf{NP}^B$ |
| [`NaturalProofs.lean`](LeanComplexity/NaturalProofs.lean) | 936 | Razborov–Rudich (1994/1997) exact, approximate & asymptotic barrier; concrete `SLCircuit` Shannon largeness & MCSP non-constructivity |
| [`AlgebrizationBarrier.lean`](LeanComplexity/AlgebrizationBarrier.lean) | 4,233 | Aaronson–Wigderson (2009) over countable algebraic oracle machines querying **all finite fields $\mathbb{F}_{p^e} \simeq \mathrm{AdjoinRoot}(f)$** (including $\mathbb{F}_4$): collapsing & separating oracles |
| [`LocalityBarrier.lean`](LeanComplexity/LocalityBarrier.lean) | 3,052 | **CHOPRS (2020/2022) Locality Barrier** + **Oliveira–Santhanam (2018) Hardness Magnification**: unconditional zero-error `[t, 2N]`-local oracle circuit for `GapMCSP`, anti-naturalization, local-oracle robustness, and barrier impossibility |
| [`OracleIndependence.lean`](LeanComplexity/OracleIndependence.lean) | 1,953 | **Hartmanis–Hopcroft (1976) Formal Oracle Independence** (Kleene recursion theorem + lockstep finite-patch invariance atop `RelativizationBarrier`), **Ladner's Theorem (1975)** ($\mathsf{NP}$-intermediate languages), and **Mahaney's Theorem (1982)** (no sparse $\mathsf{NP}$-complete set unless $\mathsf{P}=\mathsf{NP}$) |
| [`WilliamsCircuitLowerBound.lean`](LeanComplexity/WilliamsCircuitLowerBound.lean) | 3,473 | **Ryan Williams (2011/2014)** Non-Relativizing Algorithmic Method: Nisan–Wigderson PRG, BFNW, IKW Easy Witness Lemma ($\mathsf{NEXP}\subseteq\mathsf{P/poly}\implies\mathsf{NEXP}=\mathsf{MA}$), exponential Žák $\mathsf{NTIME}$ hierarchy, and `Fast Circuit-SAT ⟹ NEXP ⊈ P/poly` |

### 2. Proof Complexity, Interactive Proofs, PCP, $\mathsf{IP}=\mathsf{PSPACE}$, Polynomial Hierarchy, Toda, `#P` & Derandomization
| Module | Lines | Core Verified Results |
|---|---:|---|
| [`ProofComplexity.lean`](LeanComplexity/ProofComplexity.lean) | 2,813 | Ben-Sasson–Wigderson (2001) tree-like & DAG Resolution size–width trade-offs, subadditive measure $\mu$, exponential Tseitin DAG lower bound, $\mathsf{PHP}$/$\mathsf{EPHP}$ bounds, Cook–Reckhow equivalence |
| [`LocalConsistency.lean`](LeanComplexity/LocalConsistency.lean) | 503 | **Atserias–Dalmau (2008) Local Consistency ↔ Resolution Width**: `HasKConsistentFamily F k ↔` no width `< k` Resolution refutation, plus explicit $K_4$ odd-charge Tseitin barrier defeating local-propagation 3-SAT refuters |
| [`PudlakProofSystemOptimal.lean`](LeanComplexity/PudlakProofSystemOptimal.lean) | 663 | **Cook–Reckhow / Pudlák `p`-Optimal Proof Systems under `P = NP`**: explicit `FinTM2` selector `π ↦ if L π then π else y₀` proving every nonempty `NP`-complete language has a `p`-optimal proof system when `P = NP` (linked from `formal-conjectures` `#9218`) |
| [`InteractiveProofs.lean`](LeanComplexity/InteractiveProofs.lean) | 1,565 | Schwartz–Zippel (via Mathlib `schwartz_zippel_totalDegree`), LFKN Sum-Check completeness & $nd/\|F\|$ soundness, `#SAT`/`UNSAT` arithmetization, positive algebrizing Sum-Check over $\tilde{A}_n$, optimal-prover recurrence |
| [`IPeqPSPACE.lean`](LeanComplexity/IPeqPSPACE.lean) | 2,469 | Shamir (1992) $\mathsf{IP}=\mathsf{PSPACE}$: QBF → multilinear prenex compilation, Shamir linearization $L_{x_i}$ keeping degree $\le 2$ in every round, completeness $1$ & adaptive soundness $\le 2R/\|F\|$, Bertrand prime-field instantiation ($\le 1/3$), and bounded-stack $\mathsf{IP}\subseteq\mathsf{PSPACE}$ evaluator |
| [`PCPTheorem.lean`](LeanComplexity/PCPTheorem.lean) | 4,159 | BLR linearity testing & self-correction, Hadamard PCP ($\mathsf{NP}\subseteq\mathsf{PCP}[\mathrm{poly}(n), O(1)]$, completeness $1$ & constant soundness), Spectral Expander Mixing Lemma, Dinur (2007) quantitative gap amplification, and Gap-2CSP ↔ 2-query PCP equivalence |
| [`PolynomialHierarchy.lean`](LeanComplexity/PolynomialHierarchy.lean) | 3,456 | Lautemann XOR covering + integer Chernoff amplification, abstract Sipser–Gács–Lautemann ($\mathsf{BPP} \subseteq \Sigma_2^p \cap \Pi_2^p$), assumption-free $(2+v(s+2))$-gate SAT witness-circuit self-reduction, abstract Karp–Lipton ($\mathsf{SAT} \in \mathsf{P/poly} \implies \mathsf{PH} = \Sigma_2^p$) |
| [`ConcretePolynomialHierarchy.lean`](LeanComplexity/ConcretePolynomialHierarchy.lean) | 4,660 | **Concrete `FinTM2` `PolyPredClass` instantiation** (`ConcreteSigmaP 0 = P`, `ConcreteSigmaP 1 = NP`, `ConcretePiP 1 = coNP`, `BPP`, `InPPoly` bridges), **Concrete Sipser–Gács–Lautemann** ($\mathsf{BPP} \subseteq \Sigma_2^p \cap \Pi_2^p$), **Concrete Karp–Lipton** ($\mathsf{NP} \subseteq \mathsf{P/poly} \implies \mathsf{PH} = \Sigma_2^p$), and upward PH collapse |
| [`TodaTheorem.lean`](LeanComplexity/TodaTheorem.lean) | 3,501 | Toda (1991) `PH ⊆ BP·⊕P ⊆ P^{#P[1]}`: nonnegative polynomial lifting $P(x)=3x^4+4x^3$ mod $2^{2^m}$, concrete `TodaTree` `#P` witness algebra, amplified Valiant–Vazirani collapse, single-query `#P` threshold extraction |
| [`ValiantSharpP.lean`](LeanComplexity/ValiantSharpP.lean) | 3,702 | **Valiant's (1979) `#P`-Completeness of the Permanent**: weighted cycle-cover algebra, exact $4 \times 4$ XOR & clause gadgets, master identity $\mathrm{perm}(M_\varphi) = 4^{3m} \cdot \mathrm{count}(\varphi)$, signed $\mathbb{Z} \to \mathbb{N} \to \{0,1\}$ binary-edge reductions, and `#3-SAT ≤_T^{FP[1]} 0/1-Perm` |
| [`HardnessVsRandomness.lean`](LeanComplexity/HardnessVsRandomness.lean) | 5,879 | **Impagliazzo–Wigderson (1997) Derandomization**: Yao Next-Bit Test, greedy `O(log M)`-seed NW designs, Yao XOR Lemma, Expander-Walk XOR Lemma, multilinear LDE Lagrange self-correction, and `E ⊈ SIZE(2^{εn}) ⟹ BPP = P` |

### 3. Non-Uniform Boolean, Monotone, Constant-Depth, Algebraic Circuits & Extended Formulations
| Module | Lines | Core Verified Results |
|---|---:|---|
| [`KannanAndAsymmetricLP.lean`](LeanComplexity/KannanAndAsymmetricLP.lean) | 2,745 | **Kannan's Theorem (1982)** ($\forall k,\;\Sigma_2^p \nsubseteq \mathrm{SIZE}(n^k)$ via Karp–Lipton + Shannon) + **Kaibel–Weltge (2015) / Fiorini et al. (2012) / Rothvoß (2012)** asymmetric extended formulation lower bounds ($\mathsf{COR}(n) \simeq \mathsf{CUT}(n+1)$, exact $(3/2)^n$ bound + counting bound) |
| [`StableSetExtendedFormulation.lean`](LeanComplexity/StableSetExtendedFormulation.lean) | 539 | **FMPTW (2012) Concrete Stable-Set Extended Formulation Barrier**: concrete $2n^2$-vertex graph `fmptwGraph n` (`isStable_iff_isIndepSet` Mathlib bridge) embedding `corrSlackMatrix` as a submatrix, proving `3^n ≤ 2^n * extensionComplexity` over all stable sets |
| [`RelaxationGaps.lean`](LeanComplexity/RelaxationGaps.lean) | 694 | **LP/SDP Integrality Gaps**: all-$\frac{1}{2}$ SAT-LP feasibility on unsatisfiable 2-CNFs, Vertex Cover LP exact optimum $n/2$ vs. $n-1$ on $K_n$ (gap $2(n-1)/n \to 2$), and Goemans–Williamson (1995) Max-Cut SDP on $C_5$ ($5(5+\sqrt{5})/8 > 4.52 > 4$) |
| [`AC0ParityLowerBound.lean`](LeanComplexity/AC0ParityLowerBound.lean) | 2,166 | Full iterated Håstad (1986) depth-$d$ switching collapse atop `SwitchingLemma.lean`, proving explicit $2^{n^{1/(d-1)}/64}$ size lower bounds for $\mathsf{PARITY}$, $\mathsf{PARITY} \notin \mathsf{AC}^0$, and unconditional $\mathsf{AC}^0 \subsetneq \mathsf{NC}^1$ |
| [`SmolenskyAC0p.lean`](LeanComplexity/SmolenskyAC0p.lean) | 1,765 | **Full End-to-End Razborov–Smolensky Lower Bound** atop `PolynomialMethod.lean`: unbounded fan-in $\mathsf{AC}^0[p]$ circuits, Fermat `MOD_p` polynomials, Razborov randomized `OR` approximation, central-binomial tail bound, explicit $p^{\Omega(n^{1/(2d)})}$ size bound, $\mathsf{PARITY} \notin \mathsf{AC}^0[p]$, and $\mathsf{AC}^0[2] \nsubseteq \mathsf{AC}^0[p]$ for every odd prime $p$ |
| [`ThresholdCircuitLowerBounds.lean`](LeanComplexity/ThresholdCircuitLowerBounds.lean) | 1,261 | **HMPST (1993) Depth-2 Threshold Circuit Lower Bound** (`THR_int ∘ THR_real` / `MAJ ∘ THR` for `IP₂`) atop `GoldreichLevin.lean`: Lindsey's Lemma, dyadic halfspace-to-rectangle decomposition (`(n+1)√(2^{3n})` correlation), exponential bound $2^n \le (2 \cdot \mathrm{topWeight} \cdot (n+2))^2$, plus `n = 1` witness |
| [`MonotoneCircuitClique.lean`](LeanComplexity/MonotoneCircuitClique.lean) | 2,221 | Erdős–Rado (1960) Sunflower Lemma + Razborov (1985) / Alon–Boppana (1987) Approximation Method proving explicit $2^{\Omega(n^{1/8})}$ and superpolynomial monotone DAG circuit lower bounds for $\mathsf{CLIQUE}$ |
| [`SliceFunctions.lean`](LeanComplexity/SliceFunctions.lean) | 1,509 | **Berkowitz (1982) / Wegener (1985) Slice-Function Transfer**: `pseudoNeg` identity, De Morgan push-down, $O(n^2)$ monotone threshold DP, transfer $\le 2s + 2n^3 + 2n^2 + 4n + 4$ on every $k$-slice, `slice_monotone_lb_implies_general_lb`, and `n = 3, k = 1` compiled witness |
| [`AlgebraicComplexity.lean`](LeanComplexity/AlgebraicComplexity.lean) | 3,754 | Valiant's (1979) $\mathsf{VP}$/$\mathsf{VNP}$, Strassen homogenization, **Baur–Strassen (1983) partial derivative theorem** ($\le 5s$ size + power-sum lower bound), Ryser's formula, $\mathrm{perm} \in \mathsf{VNP}$, and division-free Bird $O(n^4)$ circuit proving $\det \in \mathsf{VP}$ |
| [`Circuit.lean`](LeanComplexity/Circuit.lean) | 78 | Straight-line Boolean circuit core (`CircuitGate`, `InPPoly`); upstream PR `#8807` (approved on `google-deepmind/formal-conjectures`) |
| [`PSubsetInPPoly.lean`](LeanComplexity/PSubsetInPPoly.lean) | 3,833 | $\mathsf{P} \subseteq \mathsf{P/poly}$ (Arora–Barak Theorem 6.6) via pinned `FinTM2` simulation; upstream PR `#8915` (approved on `google-deepmind/formal-conjectures`) |
| [`CircuitLowerBound.lean`](LeanComplexity/CircuitLowerBound.lean) | 412 | Shannon counting lower bound and $\mathsf{P/poly} \neq \mathcal{P}(\{0,1\}^*)$ |
| [`BPPSubsetInPPoly.lean`](LeanComplexity/BPPSubsetInPPoly.lean) | 756 | Adleman's theorem ($\mathsf{BPP} \subseteq \mathsf{P/poly}$) via probability amplification & majority circuits |
| [`SwitchingLemma.lean`](LeanComplexity/SwitchingLemma.lean) | 1,789 | Håstad (1986) / Razborov (1995) Switching Lemma via bijective canonical decision-tree encoding + exact depth-2 parity lower bounds |
| [`PolynomialMethod.lean`](LeanComplexity/PolynomialMethod.lean) | 1,464 | Smolensky (1987) low-degree $\mathsf{PARITY}$ inapproximability over any $\mathrm{char}\neq 2$ field & $\mathbb{F}_p$ (odd prime $p$), exact multilinear degree of $\mathsf{OR}_n$ & $\mathsf{PARITY}_n$ |
| [`ExtendedFormulations.lean`](LeanComplexity/ExtendedFormulations.lean) | 1,316 | Yannakakis (1988/1991) Factorization Theorem ($\mathrm{xc}(P)=\mathrm{rank}_+(S_P)$), fooling/rectangle bounds, $\mathrm{rank}_+(\mathsf{DISJ}_n) = 2^n$ exponential lower bound vs. $2d$ cross-polytope |
| [`Barrington.lean`](LeanComplexity/Barrington.lean) | 637 | Barrington's $S_5$ theorem ($\mathsf{NC}^1 \subseteq \mathsf{BWBP}_5$) and aperiodicity contrast for order-preserving monoids $O_w$ |
| [`Catalytic.lean`](LeanComplexity/Catalytic.lean) | 526 | Clean 3-register $\mathrm{SL}_3(\mathbb{F}_2)$ catalytic formula simulation in length $\le 6 \cdot 4^d$ (constructive: omits `Classical.choice`) |
| [`NegationLimitedCircuit.lean`](LeanComplexity/NegationLimitedCircuit.lean) | 1,199 | Markov's (1957) exact negation-limited circuit complexity $\lceil \log_2(\mathrm{alt}(f)+1)\rceil$ |

### 4. Communication, Query, Space, Cryptographic Hardness & Isolation
| Module | Lines | Core Verified Results |
|---|---:|---|
| [`CommunicationComplexity.lean`](LeanComplexity/CommunicationComplexity.lean) | 1,208 | Yao (1979) rectangle partition, fooling sets, Mehlhorn–Schmidt log-rank bound, exact $n+1$ depth & $2^n$ rank for $\mathsf{EQ}_n$ and $\mathsf{DISJ}_n$ |
| [`DecisionTreeComplexity.lean`](LeanComplexity/DecisionTreeComplexity.lean) | 1,664 | Nisan ($C \le s \cdot bs$), Blum–Impagliazzo ($D \le C_0 C_1$), Buhrman–de Wolf ($D \le C \cdot bs \le bs^3$), Möbius $\deg \le D$ |
| [`QuantumQueryLowerBounds.lean`](LeanComplexity/QuantumQueryLowerBounds.lean) | 517 | **BBCMW (2001) Quantum Query Polynomial Method** atop `PolynomialMethod.lean`: degree $\le 2T$ acceptance polynomials, bounded-error $\mathsf{PARITY}_n$ ($n \le 2T$) & exact $\mathsf{OR}_n$ ($n \le 2T$) lower bounds, plus explicit 1-query Deutsch algorithm witness |
| [`KarchmerWigderson.lean`](LeanComplexity/KarchmerWigderson.lean) | 914 | Karchmer–Wigderson (1988) exact depth duality for De Morgan formulas, monotone formulas, and `CircuitGate` circuits |
| [`ReachabilitySpace.lean`](LeanComplexity/ReachabilitySpace.lean) | 2,459 | Savitch (1970) bounded-stack evaluator ($\le 4(\lceil\log_2 n\rceil+1)^2$ bits) & Immerman–Szelepcsényi (1987/1988) inductive counting ($\mathsf{NL}=\mathsf{coNL}$) |
| [`RangeAvoidance.lean`](LeanComplexity/RangeAvoidance.lean) | 843 | $\mathsf{AVOID}$ totality, truth-table generator bridge, and Korten (FOCS 2021) GGM-tree reduction |
| [`ImpagliazzoHardcore.lean`](LeanComplexity/ImpagliazzoHardcore.lean) | 551 | Impagliazzo Hardcore Lemma (FOCS 1995) via real-free integer-potential smooth boosting |
| [`GoldreichLevin.lean`](LeanComplexity/GoldreichLevin.lean) | 1,240 | Walsh–Hadamard Parseval, Rackoff pairwise-independent list decoding, and `CircuitGate` hardcore-bit inverter |
| [`LocalNC0.lean`](LeanComplexity/LocalNC0.lean) | 989 | $\mathsf{NC}^0_d$ $\mathsf{AVOID}$ bridge, Siegenthaler's trade-off, Goldreich $P_5$ optimality, monotone bijection rigidity |
| [`IsolationLemma.lean`](LeanComplexity/IsolationLemma.lean) | 306 | Mulmuley–Vazirani–Vazirani (STOC 1987) Isolation Lemma |
| [`ValiantVazirani.lean`](LeanComplexity/ValiantVazirani.lean) | 441 | Valiant–Vazirani (1986) unique-witness isolation via pairwise-independent affine $\mathbb{F}_2$ hashing |
| [`LeftoverHashLemma.lean`](LeanComplexity/LeftoverHashLemma.lean) | 467 | Strong Leftover Hash Lemma (HILL 1999) for almost-universal and linear $\mathbb{F}_2$ hash families |

### 5. Uniform Turing Machines, Cook–Levin, Hierarchies, Descriptive & Abstract Complexity
| Module | Lines | Core Verified Results |
|---|---:|---|
| [`CookLevin.lean`](LeanComplexity/CookLevin.lean) | 10,509 | **Concrete Cook–Levin Theorem**: linear-size Tseitin reduction (`List CircuitGate → CNF3`), concrete `FinTM2` verifiers (`SAT`, `3-SAT ∈ NP`), two-stage polynomial-time `FinTM2` tableau compiler proving **`IsNPComplete SAT3Lang`**, **`IsNPComplete SATLang`**, and **`P = NP ↔ SAT3Lang ∈ P`** |
| [`TimeSpaceHierarchy.lean`](LeanComplexity/TimeSpaceHierarchy.lean) | 12,139 | **Concrete Deterministic Time & Space Hierarchy Theorems** on concrete multi-tape `DetTM`s: explicit universal simulators & binary-counter halting, Hartmanis–Stearns quadratic time hierarchy (`DTIME(n^k) ⊂ DTIME(n^{2k+2})`, **`P_TM ⊂ EXP_TM`**), Stearns–Hartmanis–Lewis space hierarchy (**`L_TM ⊂ PSPACE_TM ⊂ EXPSPACE_TM`**), and `L ⊆ P ⊆ PSPACE ⊆ EXP ⊆ EXPSPACE` |
| [`FaginTheorem.lean`](LeanComplexity/FaginTheorem.lean) | 7,894 | **Concrete Fagin's Theorem** extending `EhrenfeuchtFraisse.lean`: concrete `FinTM2` FO-evaluator (`ESO ⊆ NP`) + `FinTM2` micro-step tableau axiomatization (`NP ⊆ ESO`), proving **`NP = ESOClass`**, **`coNP = USOClass`**, and **`FOClass ⊂ ESOClass`** via `evenLen` |
| [`XorSatClustering.lean`](LeanComplexity/XorSatClustering.lean) | 744 | **XORSAT Clustering Counterexample (Deolalikar Objection)**: sound & complete $\mathbb{F}_2$ Gaussian elimination (`solveCost ≤ (m+1)²(n+1)`), affine solution count $0$ or $2^m$, plus Hadamard $3$-XOR family with $2^k$ solutions at pairwise Hamming distance $2^{k-1}$ and no globally fixed non-zero variables |
| [`ExactExponentialAlgorithms.lean`](LeanComplexity/ExactExponentialAlgorithms.lean) | 1,242 | **Exact Exponential Algorithms & Pseudo-Polynomial Trap**: Held–Karp (1962) $O(n^2 2^n)$ asymmetric TSP DP (beats $n!$ for $n \ge 8$, 4-city witness cost $10$ vs. greedy $55$), Horowitz–Sahni (1974) $O(2^{n/2})$ Meet-in-the-Middle Subset-Sum, and Bellman (1957) binary bit-length trap outgrowing every polynomial |
| [`SquareRootSumReduction.lean`](LeanComplexity/SquareRootSumReduction.lean) | 1,851 | **Square-Root Sum Polynomial-Time Reduction**: explicit quadratic-time binary-squaring `FinTM2` proving `isPolyTime_squareRootSum_of_twoSided` via `squareRootSum l t = squareRootSumTwoSided l [t * t]` (linked from `formal-conjectures` `#9219`) |
| [`TM2Subroutine.lean`](LeanComplexity/TM2Subroutine.lean) | 1,316 | `FinTM2` subroutine embedding, sequential composition (`TM2ComputableInPolyTime.comp`), $\mathsf{coP}=\mathsf{P}$, $\mathsf{P}\subseteq\mathsf{NP}$, $\mathsf{P}\subseteq\mathsf{BPP}$ (linked from `formal-conjectures` `#9217`) |
| [`SearchToDecision.lean`](LeanComplexity/SearchToDecision.lean) | 3,228 | Worst-case search-to-decision: $\mathsf{NP}\subseteq\mathsf{P} \implies$ deterministic poly-time `FinTM2` inverter for every poly-time function |
| [`OneTapeLowerBound.lean`](LeanComplexity/OneTapeLowerBound.lean) | 927 | Hennie–Rabin (1963/1965) crossing-sequence splicing and $\Omega(n^2)$ 1-tape Turing machine lower bound for palindromes |
| [`ZakDelayedDiagonalization.lean`](LeanComplexity/ZakDelayedDiagonalization.lean) | 389 | Žák (1983) complement-free delayed diagonalization and abstract $\mathsf{NTIME}$ hierarchy theorem |
| [`AbstractComplexity.lean`](LeanComplexity/AbstractComplexity.lean) | 860 | Blum (1967) axioms on `Nat.Partrec.Code.evaln`, Borodin–Trakhtenbrot Gap, Recursive Relatedness, Rabin–Blum |
| [`EhrenfeuchtFraisse.lean`](LeanComplexity/EhrenfeuchtFraisse.lean) | 996 | Ehrenfeucht–Fraïssé $k$-round game soundness (only `propext`), Hintikka completeness, $\mathsf{EVEN}$ FO-inexpressibility |

---

## Attribution & License

Licensed under the **Apache License 2.0** (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)).

The two foundational definition files [`LeanComplexity/BitstringEncoding.lean`](LeanComplexity/BitstringEncoding.lean) and [`LeanComplexity/Complexity.lean`](LeanComplexity/Complexity.lean) are adapted from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (Copyright 2026 The Formal Conjectures Authors, Apache-2.0) so that the full 60-authored-module (62-module total) library compiles cleanly as a self-contained Lean 4 package. The core circuit model (`Circuit.lean`) and $\mathsf{P} \subseteq \mathsf{P/poly}$ proof (`PSubsetInPPoly.lean`) correspond to reviewer-approved pull requests `#8807` and `#8915` on `google-deepmind/formal-conjectures`.
