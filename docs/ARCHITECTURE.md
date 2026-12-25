# Architecture & Module Dependency Map (`lean-complexity-theory`)

This document maps the thematic layers and exact inter-module import graph of **`mcmorrod-web/lean-complexity-theory`** across all **90 Lean 4.33.1 modules** (**88 authored modules** — including the 3 Wave 17, 3 Wave 18, 3 Wave 19, 3 Wave 20, and 3 Wave 21 modules — plus the **2 Apache-2.0 base files** `BitstringEncoding.lean` and `Complexity.lean`), all unified by the root barrel [`LeanComplexity.lean`](../LeanComplexity.lean).

---

## Design Principles

1. **Zero Circularity, Flat DAG**: Modules are kept deliberately self-contained when a result has a clean Mathlib-only entry point, and compose via explicit `public import LeanComplexity.<Mod>` edges whenever shared models (`Complexity`, `Circuit`, `TM2Subroutine`, `ProofComplexity`, `PolynomialMethod`, `ExtendedFormulations`, `PolynomialCalculusColoring`, etc.) eliminate duplication.
2. **Namespace Isolation**: Every authored module uses Lean 4.33 `module` syntax and scopes its definitions inside `namespace ComplexityTheory.<ModuleName>` so all 90 modules compile together in a single `lake --wfail build`.
3. **Standard Axioms Only**: Every headline theorem across all 8 layers uses at most `[propext, Classical.choice, Quot.sound]` (with constructive highlights in `Catalytic.lean`, `EhrenfeuchtFraisse.lean`, `MultiQueueTape.lean`, and `TapeModelComparison.lean` omitting `Classical.choice`).

---

## High-Level Dependency Overview

```mermaid
flowchart TD
    L0["Layer 0: Base & Core Models (5)<br/>BitstringEncoding · Complexity · TM2Subroutine · Circuit · PSubsetInPPoly"]
    L1["Layer 1: 4-Barrier Tetrad, Model Audit & Non-Relativizing (7)<br/>Relativization · NaturalProofs · Algebrization · Locality · OracleIndep · Williams · ModelFidelity"]
    L2["Layer 2: Uniform, Cook-Levin, Hierarchies, Tapes, FPT & WeakETH (21)<br/>CookLevin · TimeSpace · NTIME · MultiQueue · TapeComp · FineGrained · ParamComp · WeakETH ..."]
    L3["Layer 3: Proof Complexity, Algebraic PC/PCR & Equivariant LP/SDP (7)<br/>ProofComplexity · LocalConsistency · Pudlak · PCColoring · PCLowerBounds · PCSizeDegree · EquivLP"]
    L4["Layer 4: IP, PCP, Approx, PH, #P, AvgCase, TFNP & Derand (14)<br/>IP · IPeqPSPACE · AM · GS · PCP · Approx · PH · Toda · #P · AvgCase · TFNP · IW97"]
    L5["Layer 5: Boolean, Fourier, Depth/NC, AC0, Catalytic, TreeEval & VP (17)<br/>DepthNC · Switching · AC0 · Fourier · PolyMethod · Smolensky · Catalytic · TreeEvalSqrt · VP"]
    L6["Layer 6: Extended Formulations & LP/SDP Gaps (5)<br/>ExtendedFormulations · KannanAsymLP · StableSetEF · TSPEF · RelaxationGaps"]
    L7["Layer 7: Communication, Query, Streaming, Isolation & Crypto (14)<br/>Comm · CommRand · Streaming · DecisionTree · QuantumQuery · KW · Avoid · Hardcore · GL · YaoOWF · VV · LHL"]

    L0 --> L1
    L0 --> L2
    L0 --> L3
    L0 --> L4
    L0 --> L5
    L0 --> L7
    L2 --> L1
    L3 --> L6
    L4 --> L6
    L5 --> L2
    L5 --> L7
    L7 --> L4
    L7 --> L5
    L1 --> L4
```

---

## Complete 90-Module Layer Inventory & Verified Import Table

> In the tables below, **Direct `LeanComplexity.*` Imports** lists every `public import LeanComplexity.*` edge directly verified from `LeanComplexity/*.lean` (`(private)` marks a non-public proof-only `import`). `Mathlib only` denotes zero internal `LeanComplexity.*` imports. Wave 17 (`v1.2.0`), Wave 18 (`v1.3.0`), Wave 19 (`v1.4.0`), Wave 20 (`v1.5.0`), and Wave 21 (`v1.6.0`) modules are tagged **`[Wave 17]`**–**`[Wave 21]`**.

### Layer 0 — Foundational Definitions & Core Machine/Circuit Models (5 modules: 2 base + 3 authored)

| Module | Role | Direct `LeanComplexity.*` Imports |
| :--- | :--- | :--- |
| [`BitstringEncoding.lean`](../LeanComplexity/BitstringEncoding.lean) | *(Base, Apache-2.0 from `formal-conjectures`)* Canonical bitstring encodings & polynomial bounds | `Mathlib only` |
| [`Complexity.lean`](../LeanComplexity/Complexity.lean) | *(Base, Apache-2.0 from `formal-conjectures`)* `FinTM2`-based `InP`, `InNP`, `IncoNP`, `InBPP`, `P`, `NP`, `coNP`, `BPP` | `BitstringEncoding` |
| [`TM2Subroutine.lean`](../LeanComplexity/TM2Subroutine.lean) | `FinTM2` subroutine embedding, sequential composition, $\mathsf{coP}=\mathsf{P}$, $\mathsf{P}\subseteq\mathsf{NP}$, $\mathsf{P}\subseteq\mathsf{BPP}$ | `Complexity` |
| [`Circuit.lean`](../LeanComplexity/Circuit.lean) | Straight-line Boolean circuit core (`CircuitGate`, `InPPoly`) | `Complexity` |
| [`PSubsetInPPoly.lean`](../LeanComplexity/PSubsetInPPoly.lean) | Arora–Barak Theorem 6.6: $\mathsf{P} \subseteq \mathsf{P/poly}$ via pinned `FinTM2` simulation | `Circuit`, `Complexity`, `BitstringEncoding` *(private)* |

---

### Layer 1 — The Complete 4-Barrier Tetrad, Oracle Independence, Model Audit & Non-Relativizing Breakthrough (7 modules)

| Module | Core Verified Results | Direct `LeanComplexity.*` Imports |
| :--- | :--- | :--- |
| [`RelativizationBarrier.lean`](../LeanComplexity/RelativizationBarrier.lean) | Baker–Gill–Solovay (1975) over countable `OracleTM`: $\exists A,\;\mathsf{P}^A=\mathsf{NP}^A$ and $\exists B,\;\mathsf{P}^B\neq\mathsf{NP}^B$ | `Mathlib only` |
| [`NaturalProofs.lean`](../LeanComplexity/NaturalProofs.lean) | Razborov–Rudich (1994/1997) exact, approximate & asymptotic barrier; `SLCircuit` Shannon largeness | `Mathlib only` |
| [`AlgebrizationBarrier.lean`](../LeanComplexity/AlgebrizationBarrier.lean) | Aaronson–Wigderson (2009) over all finite fields $\mathbb{F}_{p^e} \simeq \mathrm{AdjoinRoot}(f)$ (including $\mathbb{F}_4$) | `Mathlib only` |
| [`LocalityBarrier.lean`](../LeanComplexity/LocalityBarrier.lean) | CHOPRS (2020/2022) Locality Barrier + Oliveira–Santhanam (2018) Hardness Magnification | `NaturalProofs` |
| [`OracleIndependence.lean`](../LeanComplexity/OracleIndependence.lean) | Hartmanis–Hopcroft (1976) formal oracle independence, Ladner (1975), and Mahaney (1982) | `RelativizationBarrier` |
| [`WilliamsCircuitLowerBound.lean`](../LeanComplexity/WilliamsCircuitLowerBound.lean) | Ryan Williams (2011/2014) non-relativizing algorithmic method: `Fast Circuit-SAT ⟹ NEXP ⊈ P/poly`, NW PRG, BFNW, IKW Easy Witness | `Circuit`, `ZakDelayedDiagonalization` |
| [`ModelFidelityAudit.lean`](../LeanComplexity/ModelFidelityAudit.lean) | **`[Wave 20]`** Ungrounded cost-model collapse (`ungrounded_P_eq_NP`), advice collapse vs. `InPPoly ⊂ Set.univ`, canonical `FinTM2` countability (`countable_P`/`NP`/`coNP`) + Cantor diagonalization (`P ⊂ Set.univ`), cross-model `DetTM`/`Circuit` consistency & Lean pitfall guards | `Circuit`, `CircuitLowerBound`, `Complexity`, `TM2Subroutine`, `TimeSpaceHierarchy` |

---

### Layer 2 — Uniform Complexity, Cook–Levin, Hierarchies, Tape Simulation, Descriptive, Fine-Grained, Parameterized & Surviving Hardness (21 modules)

| Module | Core Verified Results | Direct `LeanComplexity.*` Imports |
| :--- | :--- | :--- |
| [`CookLevin.lean`](../LeanComplexity/CookLevin.lean) | Concrete `FinTM2` Cook–Levin theorem: linear Tseitin, `IsNPComplete SAT3Lang`, `IsNPComplete SATLang`, `P = NP ↔ SAT3Lang ∈ P` | `Circuit`, `Complexity`, `TM2Subroutine` |
| [`TimeSpaceHierarchy.lean`](../LeanComplexity/TimeSpaceHierarchy.lean) | Concrete multi-tape `DetTM` hierarchies: $\mathsf{P}_{\mathrm{TM}} \subsetneq \mathsf{EXP}_{\mathrm{TM}}$, $\mathsf{L}_{\mathrm{TM}} \subsetneq \mathsf{PSPACE}_{\mathrm{TM}} \subsetneq \mathsf{EXPSPACE}_{\mathrm{TM}}$ | `Mathlib only` |
| [`ZakDelayedDiagonalization.lean`](../LeanComplexity/ZakDelayedDiagonalization.lean) | Žák (1983) complement-free delayed diagonalization & abstract $\mathsf{NTIME}$ hierarchy | `Mathlib only` |
| [`NondeterministicTimeHierarchy.lean`](../LeanComplexity/NondeterministicTimeHierarchy.lean) | **`[Wave 18]`** Concrete `FinTM2` nondeterministic time hierarchy: `V2Stack` compiler, 8-stack `univFinTM2`, 24-stack Žák diagonalizer, cross-model `InNTIME2BigO (n^k) ⊊ InNTIME_FinTM2BigO (n^{k+1})` (`k ≥ 1`) | `Complexity`, `ZakDelayedDiagonalization` |
| [`OneTapeLowerBound.lean`](../LeanComplexity/OneTapeLowerBound.lean) | Hennie–Rabin (1963/1965) crossing-sequence $\Omega(n^2)$ 1-tape TM lower bound for palindromes | `Mathlib only` |
| [`MultiQueueTape.lean`](../LeanComplexity/MultiQueueTape.lean) | **`[Wave 21]`** ICLR 2026 synchronous multi-queue tape simulation: two-list `FifoQueue` amortized `O(1)` potential proof, `QueueTape` ↔ `Tape2Stack` exact simulation (`simulateTapeOps_correct`), power-of-2 queue bank flush bounds | `Mathlib only` |
| [`TapeModelComparison.lean`](../LeanComplexity/TapeModelComparison.lean) | **`[Wave 21]`** Unified 5-model tape taxonomy (`multitape`, `singleWritable`, `singleTapeOneWayInput`, `catalytic`, `gridReduction`), Hartmanis–Stearns sweep cost, palindrome 2-vs-1-tape gap, Williams `√(t log t)` vs `t / log t`, epistemic claim registry tagging `openai/math` family 137 as `.unrefereedClaim` | `OneTapeLowerBound`, `TreeEvalSqrtSpace` |
| [`AbstractComplexity.lean`](../LeanComplexity/AbstractComplexity.lean) | Blum (1967) axioms on `Nat.Partrec.Code.evaln`, Borodin–Trakhtenbrot Gap, Recursive Relatedness, Rabin–Blum | `Mathlib only` |
| [`SearchToDecision.lean`](../LeanComplexity/SearchToDecision.lean) | Worst-case search-to-decision: $\mathsf{NP}\subseteq\mathsf{P} \implies$ poly-time `FinTM2` inverter | `TM2Subroutine` |
| [`SquareRootSumReduction.lean`](../LeanComplexity/SquareRootSumReduction.lean) | Quadratic-time binary-squaring `FinTM2` reduction for Square-Root Sum | `Complexity` |
| [`EhrenfeuchtFraisse.lean`](../LeanComplexity/EhrenfeuchtFraisse.lean) | Ehrenfeucht–Fraïssé $k$-round games, Hintikka completeness, $\mathsf{EVEN}$ FO-inexpressibility | `Mathlib only` |
| [`FaginTheorem.lean`](../LeanComplexity/FaginTheorem.lean) | Concrete Fagin's theorem: $\mathsf{NP} = \exists\mathsf{SO}$, $\mathsf{coNP} = \forall\mathsf{SO}$, $\mathsf{FO} \subsetneq \exists\mathsf{SO}$ | `EhrenfeuchtFraisse`, `TM2Subroutine` |
| [`ReachabilitySpace.lean`](../LeanComplexity/ReachabilitySpace.lean) | Savitch (1970) $O(\log^2 n)$ reachability & Immerman–Szelepcsényi (1987/1988) $\mathsf{NL} = \mathsf{coNL}$ | `Mathlib only` |
| [`XorSatClustering.lean`](../LeanComplexity/XorSatClustering.lean) | $\mathbb{F}_2$ Gaussian elimination & Hadamard $3$-XOR solution-space clustering counterexample | `Mathlib only` |
| [`SchaeferDichotomy.lean`](../LeanComplexity/SchaeferDichotomy.lean) | Schaefer's (1978) Boolean CSP dichotomy: all 6 tractable solvers + $3\text{-}\mathsf{SAT} \le_p \text{1-in-3 SAT}, \mathsf{NAE\text{-}3SAT}$ | `XorSatClustering` |
| [`WeisfeilerLemanCFI.lean`](../LeanComplexity/WeisfeilerLemanCFI.lean) | 1-WL color refinement ($C_6$ vs. `K₃ ⊔ K₃`) & Cai–Fürer–Immerman (1992) GI barrier (`K₄` 40-vertex witness) | `Mathlib only` |
| [`CliqueHeuristicCounterexamples.lean`](../LeanComplexity/CliqueHeuristicCounterexamples.lean) | Unbounded-gap counterexamples for greedy/local-search Clique, MIS, Chvátal–Johnson Vertex Cover & hypohamiltonian Petersen graph | `Mathlib only` |
| [`ExactExponentialAlgorithms.lean`](../LeanComplexity/ExactExponentialAlgorithms.lean) | Held–Karp $O(n^2 2^n)$ TSP, Horowitz–Sahni $O(2^{n/2})$ Subset-Sum, and Bellman binary bit-length trap | `Mathlib only` |
| [`FineGrainedComplexity.lean`](../LeanComplexity/FineGrainedComplexity.lean) | Williams $\mathsf{SETH}\to\mathsf{OV}$, Roditty–Vassilevska Williams $\mathsf{OV}\to\text{Diameter } 2\text{ vs. }3$, IPZ Sparsification Tree Core | `Mathlib only` |
| [`ParameterizedComplexity.lean`](../LeanComplexity/ParameterizedComplexity.lean) | **`[Wave 19]`** Abstract-cost `FPT`/`XP`/`fpt_iff_kernelizable`, Buss Vertex Cover kernel ($2k^2+k+2$ vertices) & $O(2^k|E|)$ branching, Sunflower $d$-Hitting Set kernel, AYZ color-coding for $k$-Path, `W[1]`-style FPT reductions & conditional ETH bridges | `ApproximationHardness`, `FineGrainedComplexity`, `MonotoneCircuitClique` |
| [`WeakETHAndSurvivingHardness.lean`](../LeanComplexity/WeakETHAndSurvivingHardness.lean) | **`[Wave 20]`** `WeakETH`, `UnboundedCNFSETH`, `HasSlightlySubexpKCNF`, separating models (`¬ETH ∧ WeakETH ∧ OVH`), surviving Diameter & Dominating Set lower bounds, linear-vs-quadratic blowup triage | `FineGrainedComplexity`, `ParameterizedComplexity` |

---

### Layer 3 — Proof Complexity, Algebraic Proof Lower Bounds & Equivariant Coloring LP/SDP (7 modules)

```mermaid
flowchart LR
    PC["ProofComplexity"] --> LC["LocalConsistency"]
    PC --> RG["RelaxationGaps (Layer 6)"]
    C["Complexity (Layer 0)"] --> PU["PudlakProofSystemOptimal"]
    PCC["PolynomialCalculusColoring"] --> PCLB["PolynomialCalculusLowerBounds"]
    PCLB --> PCSD["PolynomialCalculusSizeDegree"]
    PCC --> ECLP["EquivariantColoringLP"]
    PCLB --> ECLP
```

| Module | Core Verified Results | Direct `LeanComplexity.*` Imports |
| :--- | :--- | :--- |
| [`ProofComplexity.lean`](../LeanComplexity/ProofComplexity.lean) | Ben-Sasson–Wigderson (2001) tree-like & DAG Resolution size–width trade-offs, Tseitin & PHP bounds, Cook–Reckhow | `Mathlib only` |
| [`LocalConsistency.lean`](../LeanComplexity/LocalConsistency.lean) | Atserias–Dalmau (2008) $k$-consistency ↔ Resolution width $< k$, plus $K_4$ Tseitin barrier | `ProofComplexity` |
| [`PudlakProofSystemOptimal.lean`](../LeanComplexity/PudlakProofSystemOptimal.lean) | Cook–Reckhow / Pudlák `p`-optimal proof systems under $\mathsf{P} = \mathsf{NP}$ | `Complexity` |
| [`PolynomialCalculusColoring.lean`](../LeanComplexity/PolynomialCalculusColoring.lean) | 1-var $\mathbb{F}_3$ PC for 3-coloring, $K_4$ deg-3 refutation, Hajós join, Lauria–Nordström 0/1 transfer, generalized Mycielskians ($M_3(C_7)$) | `Mathlib only` |
| [`PolynomialCalculusLowerBounds.lean`](../LeanComplexity/PolynomialCalculusLowerBounds.lean) | Razborov / Mikša–Nordström reduction operators, deg-$2n$ $\mathbb{F}_3$ PC completeness, universal triangle-free deg-3 barrier, Grigoriev/BGIP Tseitin degree lower bounds ($\Omega(n), \Omega(\sqrt{N}), \Omega(N^{2/3})$) | `PolynomialCalculusColoring` |
| [`PolynomialCalculusSizeDegree.lean`](../LeanComplexity/PolynomialCalculusSizeDegree.lean) | IPS/ABRW PCR size–degree trade-off, $0/1$-PCR $\to \pm 1$-PC transfer, unconditional $2^{\Omega(N^{1/3})}$ (3D torus) and $2^{\Omega(N)}$ (expander) PCR size lower bounds | `PolynomialCalculusLowerBounds` |
| [`EquivariantColoringLP.lean`](../LeanComplexity/EquivariantColoringLP.lean) | **`[Wave 20]`** $S_3$-equivariant pair-indicator 3-coloring LP hierarchy ($A_0 \supseteq A_1 \supseteq A_2$), universal triangle-free $q=2/5$ ghost barrier, kernel-checked rational Farkas refutations ($K_4$, Moser spindle, 11-vertex Grötzsch separating $A_1$ from $A_0$), exact KMS $3Q - J \succeq 0$ PSD identity | `PolynomialCalculusColoring`, `PolynomialCalculusLowerBounds` |

---

### Layer 4 — Interactive Proofs, PCP, Approximation Hardness, PH, `#P`, Average-Case, `TFNP` & Derandomization (14 modules)

| Module | Core Verified Results | Direct `LeanComplexity.*` Imports |
| :--- | :--- | :--- |
| [`InteractiveProofs.lean`](../LeanComplexity/InteractiveProofs.lean) | Schwartz–Zippel (Mathlib), LFKN Sum-Check completeness & soundness, `#SAT`/`UNSAT` arithmetization | `Mathlib only` |
| [`IPeqPSPACE.lean`](../LeanComplexity/IPeqPSPACE.lean) | Shamir (1992) $\mathsf{IP} = \mathsf{PSPACE}$ via QBF multilinearization & degree-$\le 2$ linearization | `InteractiveProofs` |
| [`AMPerfectCompleteness.lean`](../LeanComplexity/AMPerfectCompleteness.lean) | FGMZS (1989) $\mathsf{AM}$ perfect completeness & $\mathsf{AM} \subseteq \Pi_2^p$ with concrete `FinTM2` binary gadgets | `Mathlib only` |
| [`GoldwasserSipser.lean`](../LeanComplexity/GoldwasserSipser.lean) | Goldwasser–Sipser (1986) Set Lower-Bound Protocol, $r$-blind `PrivateCoinIP2` for GNI, $\mathsf{GNI} \in \mathsf{AM}$, Babai $\mathsf{MA} \subseteq \mathsf{AM}$ | `LeftoverHashLemma`, `ValiantVazirani` |
| [`PCPTheorem.lean`](../LeanComplexity/PCPTheorem.lean) | BLR linearity testing, Hadamard PCP, Spectral Expander Mixing, Dinur gap amplification, Gap-2CSP ↔ 2-query PCP | `Mathlib only` |
| [`ApproximationHardness.lean`](../LeanComplexity/ApproximationHardness.lean) | **`[Wave 17]`** Hardness of approximation & gap reductions (MAX-3SAT $7/8$, Håstad `3-LIN → 3-SAT`, FGLSS Clique + lexProd amplification, Vertex Cover 2-approx, MAX-CUT $1/2$, General TSP) | `PCPTheorem` |
| [`PolynomialHierarchy.lean`](../LeanComplexity/PolynomialHierarchy.lean) | Lautemann XOR covering, abstract Sipser–Gács–Lautemann, SAT witness-circuit self-reduction, abstract Karp–Lipton | `Mathlib only` |
| [`ConcretePolynomialHierarchy.lean`](../LeanComplexity/ConcretePolynomialHierarchy.lean) | Concrete `FinTM2` `PolyPredClass`, concrete Sipser–Gács–Lautemann ($\mathsf{BPP}\subseteq\Sigma_2^p\cap\Pi_2^p$), concrete Karp–Lipton | `Circuit`, `Complexity`, `PolynomialHierarchy`, `TM2Subroutine` |
| [`TodaTheorem.lean`](../LeanComplexity/TodaTheorem.lean) | Toda (1991) $\mathsf{PH} \subseteq \mathsf{BP}\cdot\oplus\mathsf{P} \subseteq \mathsf{P}^{\#\mathsf{P}[1]}$ | `ValiantVazirani` |
| [`ValiantSharpP.lean`](../LeanComplexity/ValiantSharpP.lean) | Valiant (1979) `#P`-completeness of the Permanent ($4\times 4$ XOR/clause gadgets, $\mathbb{Z}\to\mathbb{N}\to\{0,1\}$ reductions) | `Complexity` |
| [`KahnPermanentPolarization.lean`](../LeanComplexity/KahnPermanentPolarization.lean) | Kahn permanent cubic-ideal polarization ($\mathrm{char}=2$ & $\mathrm{char}\neq 2$) | `Mathlib only` |
| [`HardnessVsRandomness.lean`](../LeanComplexity/HardnessVsRandomness.lean) | Impagliazzo–Wigderson (1997) derandomization ($\mathsf{E}\nsubseteq\mathrm{SIZE}(2^{\varepsilon n})\implies\mathsf{BPP}=\mathsf{P}$) | `BPPSubsetInPPoly`, `Circuit`, `Complexity`, `GoldreichLevin`, `ImpagliazzoHardcore`, `InteractiveProofs`, `PCPTheorem`, `WilliamsCircuitLowerBound` |
| [`AverageCaseComplexity.lean`](../LeanComplexity/AverageCaseComplexity.lean) | **`[Wave 18]`** Levin `AvgP`/`InLevinTailOn`, `BoundedHalting` completeness relative to `UnivClockModel` + `PolyPrefixCode` & relaxed `IsPolyComputableDist`, Impagliazzo's Five Worlds partition (5 witnesses), `ImpagliazzoHardcore` bridge | `Complexity`, `ImpagliazzoHardcore`, `TM2Subroutine` |
| [`TotalSearchTFNP.lean`](../LeanComplexity/TotalSearchTFNP.lean) | **`[Wave 19]`** Classical `TFNP` foundations: conditional `P=NP ⇒ TFNP=FP` (concrete `FinTM2`), `TFNP=FP ⇒ NP∩coNP=P`, Megiddo–Papadimitriou, `PPAD`/`PPADS`/`PPA`/`PPP`/`PLS`/`EOPL` totality & inclusion web, 2D Sperner, Thomason second Hamiltonian cycle, weighted `LocalMaxCut`, deterministic query LBs | `ApproximationHardness`, `Complexity`, `ConcretePolynomialHierarchy` *(private)* |

---

### Layer 5 — Boolean, Fourier Analysis, Depth/NC, Constant-Depth, Threshold, Monotone, Catalytic & Algebraic Circuits (17 modules)

| Module | Core Verified Results | Direct `LeanComplexity.*` Imports |
| :--- | :--- | :--- |
| [`CircuitLowerBound.lean`](../LeanComplexity/CircuitLowerBound.lean) | Shannon counting lower bound & $\mathsf{P/poly} \neq \mathcal{P}(\{0,1\}^*)$ | `Circuit` |
| [`BPPSubsetInPPoly.lean`](../LeanComplexity/BPPSubsetInPPoly.lean) | Adleman's theorem ($\mathsf{BPP} \subseteq \mathsf{P/poly}$) via probability amplification & majority circuits | `Circuit`, `Complexity`, `PSubsetInPPoly` *(private)* |
| [`CircuitDepthNC.lean`](../LeanComplexity/CircuitDepthNC.lean) | **`[Wave 18]`** Spira (1971) & Brent formula balancing, `InNC`/`InAC`/`InTC` hierarchy, carry-save `TC⁰ ⊆ NC¹`, `NC = AC = TC ⊆ P/poly`, 6-layer `AC⁰` CLA addition, `PARITY ∈ NC¹` ($O(n\log n)$ size) | `Circuit` |
| [`SwitchingLemma.lean`](../LeanComplexity/SwitchingLemma.lean) | Håstad (1986) / Razborov (1995) Switching Lemma via bijective canonical decision-tree encoding | `Mathlib only` |
| [`AC0ParityLowerBound.lean`](../LeanComplexity/AC0ParityLowerBound.lean) | Iterated depth-$d$ Håstad switching collapse: $2^{n^{1/(d-1)}/64}$ parity bound, $\mathsf{AC}^0 \subsetneq \mathsf{NC}^1$ | `SwitchingLemma` |
| [`BooleanFourierAnalysis.lean`](../LeanComplexity/BooleanFourierAnalysis.lean) | **`[Wave 19]`** Walsh–Fourier analysis (`PCPTheorem` bridge), `(2,4)`-Hypercontractivity, Bonami ($9^d$), KKL, Kalai symmetric Arrow's Theorem, LMN decision-tree degree & restricted-$\rho$ $\mathsf{AC}^0$/width-$w$ DNF Fourier tails | `AC0ParityLowerBound`, `PCPTheorem`, `SwitchingLemma` |
| [`PolynomialMethod.lean`](../LeanComplexity/PolynomialMethod.lean) | Smolensky (1987) low-degree $\mathsf{PARITY}$ inapproximability over $\mathrm{char}\neq 2$ & $\mathbb{F}_p$, multilinear degree of $\mathsf{OR}_n$/$\mathsf{PARITY}_n$ | `Mathlib only` |
| [`SmolenskyAC0p.lean`](../LeanComplexity/SmolenskyAC0p.lean) | Full end-to-end Razborov–Smolensky: $p^{\Omega(n^{1/(2d)})}$ bound, $\mathsf{PARITY}\notin\mathsf{AC}^0[p]$, $\mathsf{AC}^0[2]\nsubseteq\mathsf{AC}^0[p]$ | `PolynomialMethod` |
| [`ThresholdCircuitLowerBounds.lean`](../LeanComplexity/ThresholdCircuitLowerBounds.lean) | HMPST (1993) depth-2 threshold lower bound ($\mathsf{IP}_2 \notin \mathsf{MAJ} \circ \mathsf{THR}$) via Lindsey's Lemma | `GoldreichLevin` |
| [`MonotoneCircuitClique.lean`](../LeanComplexity/MonotoneCircuitClique.lean) | Erdős–Rado Sunflower Lemma & Razborov / Alon–Boppana $2^{\Omega(n^{1/8})}$ monotone $\mathsf{CLIQUE}$ lower bound | `Mathlib only` |
| [`TardosMonotoneGap.lean`](../LeanComplexity/TardosMonotoneGap.lean) | Tardos (1988) exponential monotone-vs-general circuit gap, Lovász $\vartheta$ sandwich, $\bar{\vartheta}(C_5)=\sqrt{5}$ | `MonotoneCircuitClique` |
| [`SliceFunctions.lean`](../LeanComplexity/SliceFunctions.lean) | Berkowitz (1982) / Wegener (1985) slice-function transfer ($\le 2s + O(n^3)$) | `Mathlib only` |
| [`Barrington.lean`](../LeanComplexity/Barrington.lean) | Barrington's $S_5$ theorem ($\mathsf{NC}^1 \subseteq \mathsf{BWBP}_5$) & order-preserving monoid aperiodicity | `Circuit` |
| [`Catalytic.lean`](../LeanComplexity/Catalytic.lean) | Clean 3-register $\mathrm{SL}_3(\mathbb{F}_2)$ catalytic formula simulation in length $\le 6\cdot 4^d$ (constructive) | `Circuit` |
| [`TreeEvalSqrtSpace.lean`](../LeanComplexity/TreeEvalSqrtSpace.lean) | **`[Wave 21]`** Cook–Mertz (STOC 2024) clean catalytic arithmetic tree evaluation (`2 * t.height` dirty scratch restored identically), Lagrange-at-zero recovery, and Williams (STOC 2025) `√(t log t)` block-respecting space-time balance | `Mathlib only` |
| [`NegationLimitedCircuit.lean`](../LeanComplexity/NegationLimitedCircuit.lean) | Markov's (1957) exact negation-limited circuit complexity $\lceil \log_2(\mathrm{alt}(f)+1)\rceil$ | `Mathlib only` |
| [`AlgebraicComplexity.lean`](../LeanComplexity/AlgebraicComplexity.lean) | Valiant $\mathsf{VP}$/$\mathsf{VNP}$, Strassen homogenization, Baur–Strassen (1983), Ryser $\mathrm{perm}\in\mathsf{VNP}$, Bird $\det\in\mathsf{VP}$ | `Mathlib only` |

---

### Layer 6 — Polyhedral Extended Formulations & LP/SDP Relaxation Gaps (5 modules)

```mermaid
flowchart LR
    EF["ExtendedFormulations"] --> KALP["KannanAndAsymmetricLP"]
    PH["PolynomialHierarchy (Layer 4)"] --> KALP
    EF --> SSEF["StableSetExtendedFormulation"]
    KALP --> SSEF
    EF --> TSPEF["TSPExtendedFormulation"]
    KALP --> TSPEF
    SSEF --> TSPEF
    PC["ProofComplexity (Layer 3)"] --> RG["RelaxationGaps"]
```

| Module | Core Verified Results | Direct `LeanComplexity.*` Imports |
| :--- | :--- | :--- |
| [`ExtendedFormulations.lean`](../LeanComplexity/ExtendedFormulations.lean) | Yannakakis (1988/1991) Factorization Theorem ($\mathrm{xc}(P)=\mathrm{rank}_+(S_P)$), $\mathrm{rank}_+(\mathsf{DISJ}_n)=2^n$ | `Mathlib only` |
| [`KannanAndAsymmetricLP.lean`](../LeanComplexity/KannanAndAsymmetricLP.lean) | Kannan (1982) $\Sigma_2^p \nsubseteq \mathrm{SIZE}(n^k)$ + Kaibel–Weltge / FMPTW / Rothvoß asymmetric extended formulations | `ExtendedFormulations`, `PolynomialHierarchy` |
| [`StableSetExtendedFormulation.lean`](../LeanComplexity/StableSetExtendedFormulation.lean) | FMPTW (2012) concrete stable-set polytope barrier ($3^n \le 2^n \cdot \mathrm{xc}$ on $2n^2$ vertices) | `ExtendedFormulations`, `KannanAndAsymmetricLP` |
| [`TSPExtendedFormulation.lean`](../LeanComplexity/TSPExtendedFormulation.lean) | FMPTW (2012 §5) concrete `ATSP(K_N)` & symmetric `TSP(K_{3N})` extended-formulation lower bounds ($3^n \le 2^n \cdot \mathrm{xc}$) | `ExtendedFormulations`, `KannanAndAsymmetricLP`, `StableSetExtendedFormulation` |
| [`RelaxationGaps.lean`](../LeanComplexity/RelaxationGaps.lean) | SAT-LP all-$\frac{1}{2}$ gap, Vertex Cover LP $2(n-1)/n\to 2$ gap, Goemans–Williamson $C_5$ SDP gap | `ProofComplexity` |

---

### Layer 7 — Communication, Query, Streaming, Isolation, Hashing & Cryptographic Hardness (14 modules)

| Module | Core Verified Results | Direct `LeanComplexity.*` Imports |
| :--- | :--- | :--- |
| [`CommunicationComplexity.lean`](../LeanComplexity/CommunicationComplexity.lean) | Yao rectangle partition, fooling sets, Mehlhorn–Schmidt log-rank, tight $n+1$ depth for $\mathsf{EQ}_n$ & $\mathsf{DISJ}_n$ | `Mathlib only` |
| [`CommunicationRandomized.lean`](../LeanComplexity/CommunicationRandomized.lean) | **`[Wave 17]`** Public/private-coin randomized communication ($R_{\mathrm{pub}}(\mathsf{EQ}_n)=O(1)$, $R_{\mathrm{priv}}(\mathsf{EQ}_n)=O(\log n)$ vs. $D(\mathsf{EQ}_n)=n+1$), Newman (1991), Yao minimax & discrepancy, Lindsey's lemma & $\Omega(n)$ lower bound for $\mathsf{IP}_n$ | `CommunicationComplexity` |
| [`StreamingComplexity.lean`](../LeanComplexity/StreamingComplexity.lean) | **`[Wave 17]`** Multi-pass streaming-to-communication ($\Omega(n/p)$ for $\mathsf{EQ}/\mathsf{DISJ}$), exact $F_0/F_\infty/F_2$ $\Omega(n)$ bounds, AMS (1999) Tug-of-War $F_2$ sketch, Boyer–Moore, Misra–Gries, Vitter reservoir sampling | `CommunicationComplexity` |
| [`DecisionTreeComplexity.lean`](../LeanComplexity/DecisionTreeComplexity.lean) | Nisan ($C \le s\cdot bs$), Blum–Impagliazzo ($D \le C_0 C_1$), Buhrman–de Wolf ($D \le C\cdot bs \le bs^3$), Möbius $\deg \le D$ | `Mathlib only` |
| [`QuantumQueryLowerBounds.lean`](../LeanComplexity/QuantumQueryLowerBounds.lean) | BBCMW (2001) quantum query polynomial method ($\Omega(n)$ `PARITY`/`OR` lower bounds + 1-query Deutsch witness) | `PolynomialMethod` |
| [`KarchmerWigderson.lean`](../LeanComplexity/KarchmerWigderson.lean) | Karchmer–Wigderson (1988) exact depth duality for De Morgan formulas, monotone formulas & `CircuitGate` circuits | `Circuit` |
| [`RangeAvoidance.lean`](../LeanComplexity/RangeAvoidance.lean) | $\mathsf{AVOID}$ totality, truth-table generator bridge & Korten (FOCS 2021) GGM-tree reduction | `Circuit`, `CircuitLowerBound` |
| [`LocalNC0.lean`](../LeanComplexity/LocalNC0.lean) | $\mathsf{NC}^0_d$ $\mathsf{AVOID}$ bridge, Siegenthaler's trade-off, Goldreich $P_5$ optimality, monotone bijection rigidity | `Circuit`, `RangeAvoidance` |
| [`ImpagliazzoHardcore.lean`](../LeanComplexity/ImpagliazzoHardcore.lean) | Impagliazzo Hardcore Lemma (FOCS 1995) via real-free integer-potential smooth boosting | `BPPSubsetInPPoly`, `Circuit` |
| [`GoldreichLevin.lean`](../LeanComplexity/GoldreichLevin.lean) | Walsh–Hadamard Parseval, Rackoff pairwise-independent list decoding & `CircuitGate` hardcore-bit inverter | `BPPSubsetInPPoly`, `Circuit` |
| [`YaoOWFAmplification.lean`](../LeanComplexity/YaoOWFAmplification.lean) | Yao (1982) weak-to-strong OWF amplification via 28-stack `FinTM2` compiler & rational Bernoulli hybrid reduction | `Complexity` |
| [`IsolationLemma.lean`](../LeanComplexity/IsolationLemma.lean) | Mulmuley–Vazirani–Vazirani (STOC 1987) Isolation Lemma | `Mathlib only` |
| [`ValiantVazirani.lean`](../LeanComplexity/ValiantVazirani.lean) | Valiant–Vazirani (1986) unique-witness isolation via pairwise-independent affine $\mathbb{F}_2$ hashing | `Mathlib only` |
| [`LeftoverHashLemma.lean`](../LeanComplexity/LeftoverHashLemma.lean) | Strong Leftover Hash Lemma (HILL 1999) for almost-universal & linear $\mathbb{F}_2$ hash families | `Mathlib only` |

---

## Verification Check Summary

- **Total modules mapped**: `5 + 7 + 21 + 7 + 14 + 17 + 5 + 14 = 90` (`88` authored + `2` base).
- **Root barrel**: [`LeanComplexity.lean`](../LeanComplexity.lean) publicly re-exports every module in alphabetical order.
- **Hub modules (most imported across currently built modules, public + private)**:
  - `Circuit.lean` (imported by 16 modules),
  - `Complexity.lean` (imported by 15 modules),
  - `TM2Subroutine.lean` (imported by 6 modules),
  - `BPPSubsetInPPoly.lean`, `ExtendedFormulations.lean`, `PCPTheorem.lean` (each imported by 3 modules),
  - `ApproximationHardness.lean`, `BitstringEncoding.lean`, `CircuitLowerBound.lean`, `CommunicationComplexity.lean`, `FineGrainedComplexity.lean`, `GoldreichLevin.lean`, `ImpagliazzoHardcore.lean`, `InteractiveProofs.lean`, `KannanAndAsymmetricLP.lean`, `MonotoneCircuitClique.lean`, `PolynomialCalculusColoring.lean`, `PolynomialCalculusLowerBounds.lean`, `PolynomialHierarchy.lean`, `PolynomialMethod.lean`, `ProofComplexity.lean`, `SwitchingLemma.lean`, `ValiantVazirani.lean`, `ZakDelayedDiagonalization.lean` (each imported by 2 modules).
