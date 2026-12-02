# Lean Complexity Theory

A kernel-verified **Lean 4** (`v4.33.1`, Mathlib `v4.33.1`) library of foundational **computational complexity theory**: **33 authored modules (45,374 LoC)** compiling together under strict `lake --wfail build` with **zero `sorry`**, **zero custom axioms**, and **zero warnings**.

Highlights include the **complete $\mathsf{P}$-vs-$\mathsf{NP}$ Barrier Trinity** (Baker–Gill–Solovay **Relativization**, Razborov–Rudich **Natural Proofs**, and Aaronson–Wigderson **Algebrization**), **Ben-Sasson–Wigderson** Resolution size–width lower bounds, **Yannakakis** Extended Formulations, **Håstad–Razborov** Switching Lemma, **Smolensky** Polynomial Method, **Savitch** and **Immerman–Szelepcsényi** ($\mathsf{NL}=\mathsf{coNL}$), **LFKN Sum-Check** & **Schwartz–Zippel**, **Sipser–Gács–Lautemann** & **Karp–Lipton**, **Barrington** over $S_5$, **Ben-Or–Cleve / BCKLS** $\mathrm{SL}_3(\mathbb{F}_2)$ catalytic computing, **Impagliazzo Hardcore**, **Goldreich–Levin**, **Korten Range Avoidance**, **Karchmer–Wigderson**, **Blum Abstract Complexity**, **Hennie–Rabin** $\Omega(n^2)$ 1-tape lower bound, **Ehrenfeucht–Fraïssé**, and **Markov** negation-limited circuits.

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

`./scripts/verify.sh` checks that zero `sorry`, `admit`, or custom `axiom` declarations exist anywhere in `LeanComplexity/` or `LeanComplexity.lean`, and builds all 35 modules (`LeanComplexity.BitstringEncoding`, `LeanComplexity.Complexity`, and all 33 authored modules) with `lake --wfail build`.

---

## Companion Paper

The full companion paper — [*A Kernel-Verified Lean 4 Library for Computational Complexity Theory: The Complete P-vs-NP Barrier Trinity, Proof Complexity, Circuit Lower Bounds, and Structural Theorems*](paper/main.pdf) ([LaTeX source](paper/main.tex)) — documents the formal architecture, theorem statements, Woeginger barrier/failure-mode taxonomy, verification metrics, and related work across Lean 4, Coq/Rocq, and Isabelle/HOL.

---

## Module Inventory (33 Authored Modules — 45,374 LoC)

### 1. The Complete $\mathsf{P}$-vs-$\mathsf{NP}$ Barrier Trinity `[BARRIER]`
| Module | Lines | Core Verified Results |
|---|---:|---|
| [`RelativizationBarrier.lean`](LeanComplexity/RelativizationBarrier.lean) | 2,313 | Baker–Gill–Solovay (1975) over countable `OracleTM`: $\exists A,\;\mathsf{P}^A = \mathsf{NP}^A$ and $\exists B,\;\mathsf{P}^B \neq \mathsf{NP}^B$ |
| [`NaturalProofs.lean`](LeanComplexity/NaturalProofs.lean) | 936 | Razborov–Rudich (1994/1997) exact, approximate & asymptotic barrier; concrete `SLCircuit` Shannon largeness & MCSP non-constructivity |
| [`AlgebrizationBarrier.lean`](LeanComplexity/AlgebrizationBarrier.lean) | 3,444 | Aaronson–Wigderson (2009) over countable algebraic oracle machines with multilinear extensions $\tilde{A}_{m,p}$: $\exists A,\;\mathsf{NP}^A \subseteq \mathsf{P}^{\tilde{A}} \wedge \mathsf{P}^{\tilde{A}} = \mathsf{NP}^{\tilde{A}}$ and $\exists B,\;\mathsf{NP}^B \nsubseteq \mathsf{P}^{\tilde{B}}$ |

### 2. Proof Complexity, Interactive Proofs & Polynomial Hierarchy
| Module | Lines | Core Verified Results |
|---|---:|---|
| [`ProofComplexity.lean`](LeanComplexity/ProofComplexity.lean) | 2,813 | Ben-Sasson–Wigderson (2001) tree-like & DAG Resolution size–width trade-offs, subadditive measure $\mu$, exponential Tseitin DAG lower bound, $\mathsf{PHP}$/$\mathsf{EPHP}$ bounds, Cook–Reckhow equivalence |
| [`InteractiveProofs.lean`](LeanComplexity/InteractiveProofs.lean) | 1,638 | Schwartz–Zippel Lemma, LFKN Sum-Check completeness & $nd/\|F\|$ soundness, $\#\mathsf{SAT}$/$\mathsf{UNSAT}$ arithmetization, positive algebrizing Sum-Check over $\tilde{A}_n$, optimal-prover recurrence |
| [`PolynomialHierarchy.lean`](LeanComplexity/PolynomialHierarchy.lean) | 3,422 | Lautemann XOR covering + integer Chernoff amplification, Sipser–Gács–Lautemann ($\mathsf{BPP} \subseteq \Sigma_2^p \cap \Pi_2^p$), assumption-free $(2+v(s+2))$-gate SAT witness-circuit self-reduction, Karp–Lipton ($\mathsf{SAT} \in \mathsf{P/poly} \implies \mathsf{PH} = \Sigma_2^p$) |

### 3. Non-Uniform Boolean Circuits, Switching, Polynomial Method & Extended Formulations
| Module | Lines | Core Verified Results |
|---|---:|---|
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
| [`KarchmerWigderson.lean`](LeanComplexity/KarchmerWigderson.lean) | 914 | Karchmer–Wigderson (1988) exact depth duality for De Morgan formulas, monotone formulas, and `CircuitGate` circuits |
| [`ReachabilitySpace.lean`](LeanComplexity/ReachabilitySpace.lean) | 2,459 | Savitch (1970) bounded-stack evaluator ($\le 4(\lceil\log_2 n\rceil+1)^2$ bits) & Immerman–Szelepcsényi (1987/1988) inductive counting ($\mathsf{NL}=\mathsf{coNL}$) |
| [`RangeAvoidance.lean`](LeanComplexity/RangeAvoidance.lean) | 843 | $\mathsf{AVOID}$ totality, truth-table generator bridge, and Korten (FOCS 2021) GGM-tree reduction |
| [`ImpagliazzoHardcore.lean`](LeanComplexity/ImpagliazzoHardcore.lean) | 551 | Impagliazzo Hardcore Lemma (FOCS 1995) via real-free integer-potential smooth boosting |
| [`GoldreichLevin.lean`](LeanComplexity/GoldreichLevin.lean) | 1,240 | Walsh–Hadamard Parseval, Rackoff pairwise-independent list decoding, and `CircuitGate` hardcore-bit inverter |
| [`LocalNC0.lean`](LeanComplexity/LocalNC0.lean) | 989 | $\mathsf{NC}^0_d$ $\mathsf{AVOID}$ bridge, Siegenthaler's trade-off, Goldreich $P_5$ optimality, monotone bijection rigidity |
| [`IsolationLemma.lean`](LeanComplexity/IsolationLemma.lean) | 306 | Mulmuley–Vazirani–Vazirani (STOC 1987) Isolation Lemma |
| [`ValiantVazirani.lean`](LeanComplexity/ValiantVazirani.lean) | 441 | Valiant–Vazirani (1986) unique-witness isolation via pairwise-independent affine $\mathbb{F}_2$ hashing |
| [`LeftoverHashLemma.lean`](LeanComplexity/LeftoverHashLemma.lean) | 467 | Strong Leftover Hash Lemma (HILL 1999) for almost-universal and linear $\mathbb{F}_2$ hash families |

### 5. Uniform Turing Machines, Hierarchies, Descriptive & Abstract Complexity
| Module | Lines | Core Verified Results |
|---|---:|---|
| [`TM2Subroutine.lean`](LeanComplexity/TM2Subroutine.lean) | 1,316 | `FinTM2` subroutine embedding, sequential composition (`TM2ComputableInPolyTime.comp`), $\mathsf{coP}=\mathsf{P}$, $\mathsf{P}\subseteq\mathsf{NP}$, $\mathsf{P}\subseteq\mathsf{BPP}$ |
| [`SearchToDecision.lean`](LeanComplexity/SearchToDecision.lean) | 3,228 | Worst-case search-to-decision: $\mathsf{NP}\subseteq\mathsf{P} \implies$ deterministic poly-time `FinTM2` inverter for every poly-time function |
| [`OneTapeLowerBound.lean`](LeanComplexity/OneTapeLowerBound.lean) | 927 | Hennie–Rabin (1963/1965) crossing-sequence splicing and $\Omega(n^2)$ 1-tape Turing machine lower bound for palindromes |
| [`ZakDelayedDiagonalization.lean`](LeanComplexity/ZakDelayedDiagonalization.lean) | 389 | Žák (1983) complement-free delayed diagonalization and abstract $\mathsf{NTIME}$ hierarchy theorem |
| [`AbstractComplexity.lean`](LeanComplexity/AbstractComplexity.lean) | 860 | Blum (1967) axioms on `Nat.Partrec.Code.evaln`, Borodin–Trakhtenbrot Gap, Recursive Relatedness, Rabin–Blum |
| [`EhrenfeuchtFraisse.lean`](LeanComplexity/EhrenfeuchtFraisse.lean) | 996 | Ehrenfeucht–Fraïssé $k$-round game soundness (only `propext`), Hintikka completeness, $\mathsf{EVEN}$ FO-inexpressibility |

---

## Attribution & License

Licensed under the **Apache License 2.0** (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)).

The two foundational definition files [`LeanComplexity/BitstringEncoding.lean`](LeanComplexity/BitstringEncoding.lean) and [`LeanComplexity/Complexity.lean`](LeanComplexity/Complexity.lean) are adapted from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (Copyright 2026 The Formal Conjectures Authors, Apache-2.0) so that the full 33-module library compiles cleanly as a self-contained Lean 4 package. The core circuit model (`Circuit.lean`) and $\mathsf{P} \subseteq \mathsf{P/poly}$ proof (`PSubsetInPPoly.lean`) correspond to reviewer-approved pull requests `#8807` and `#8915` on `google-deepmind/formal-conjectures`.
