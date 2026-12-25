# Changelog

All notable changes to **`mcmorrod-web/lean-complexity-theory`** are documented in this file.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

> **Epistemic Hygiene Note:** Every theorem proved across all releases is a classical or previously published result in computational complexity theory (or a structural barrier / conditional implication). This repository provides kernel-verified Lean 4 formalization infrastructure and makes **no claim of progress** toward resolving $\mathsf{P} \stackrel{?}{=} \mathsf{NP}$, $\mathsf{NP} \stackrel{?}{=} \mathsf{coNP}$, or $\mathsf{P} \stackrel{?}{=} \mathsf{BPP}$.

---

## [1.6.0] - 2026-12-25

**90 Lean 4.33.1 modules** (**88 authored** + 2 Apache-2.0 base files), **210,277 authored LoC**, **6,470 proved theorems/lemmas**, **3,297/3,297 Lake jobs**, strict `lake --wfail build`, zero `sorry`, zero warnings, and zero custom axioms (`[propext, Classical.choice, Quot.sound]` only; `simulateTapeOps_correct` uses `[propext]` only and `catalytic_contains_clean_space` depends on no axioms).

### Added — Wave 21 (+3 Authored Modules, +1,300 LoC, +45 Theorems/Lemmas)
- **`LeanComplexity/TreeEvalSqrtSpace.lean`** (570 LoC, 17 theorems/lemmas) — Cook–Mertz (STOC 2024) clean catalytic arithmetic tree evaluation & Williams (STOC 2025, `arXiv:2502.17779`) `√(t log t)` space-time algebra: reversible register compiler `compileATree` restoring every dirty register `j ≠ dst` identically (`compileATree_clean`, `compileATree_restores_dirty`, `compileATree_scratch_bound` using `2 * t.height` scratch), Lagrange-at-zero recovery (`lagrange_eval_zero_recovery`, `quadratic_interp_mul_identity`, `quadratic_interp_mul_zmod`), and block-respecting space-time balance (`williams_block_balance`, `williams_opt_lower_bound`, `williams_space_lt_time`, `williams_sqrt_t_log_t_bound`).
- **`LeanComplexity/MultiQueueTape.lean`** (406 LoC, 17 theorems/lemmas) — ICLR 2026 (`alphaxiv:2506.12027`) synchronous multi-queue simulation of Turing-machine tapes: exact two-list `FifoQueue` with potential-function amortized `O(1)` bound (`queueOp_amortized_bound`, `runQueueTrace_amortized`, `runQueueTrace_empty_le`), queue-backed `QueueTape` ↔ `Tape2Stack` cell-for-cell simulation (`simulateTapeOps_correct`, `[propext]` only), and power-of-2 hierarchical queue bank bounds (`queueBank_total_capacity`, `geometric_offset_covered`, `requiredStages_covers_radius`, `stage_flush_exact_fit`, `multiQueue_total_flush_cost_le`).
- **`LeanComplexity/TapeModelComparison.lean`** (324 LoC, 11 theorems/lemmas) — Unified 5-model tape taxonomy (`multitape`, `singleWritable`, `singleTapeOneWayInput`, `catalytic`, `gridReduction`) atop `OneTapeLowerBound` and `TreeEvalSqrtSpace`: exact Hartmanis–Stearns sweep cost (`hartmanisStearns_step_cost_exact`, `hartmanisStearns_step_cost_le_quad`), quadratic palindrome 2-tape vs. 1-tape gap (`palindrome_twoTape_vs_oneTape_gap`), axiom-free clean-to-catalytic embedding (`catalytic_contains_clean_space`), Williams `√(t log t)` vs. `t / log t` comparison (`williams_dominates_t_div_log_t`), and explicit `EpistemicStatus` claim registry tagging `openai/math` family 137 (`O(T^{2/5})`) strictly as `.unrefereedClaim` (`openai_family_137_is_unrefereed`, `no_unrefereed_entry_marked_proved`).

### Documentation, Paper & Ecosystem Sync
- Synced `scripts/verify.sh`, `README.md`, `CHANGELOG.md`, `CITATION.cff`, `AGENTS.md`, `docs/ARCHITECTURE.md`, `docs/UPSTREAM_CONTRIBUTIONS.md`, and `paper/main.tex` (2-pass `pdflatex` verified).
- Recorded LeftToSolve Wave 25 live queued receipts (`#135009`–`#135012`: `opg-p-vs-np.R11`, `-39.5%` header-compliant `P_ne_NP.R1.H2.R2.H2.R2.H3`, `R11.H2`, `R11.H3`) and verified Wave 26 `proofs/opg-p-vs-np.R11.H1.lean` (`verdict: accepted`, closing the third provable leaf of `R11`; `R11.H4` remains open).

---

## [1.5.0] - 2026-12-22

**87 Lean 4.33.1 modules** (**85 authored** + 2 Apache-2.0 base files), **208,977 authored LoC**, **6,425 proved theorems/lemmas**, **3,293/3,293 Lake jobs**, strict `lake --wfail build`, zero `sorry`, zero warnings, and zero custom axioms (`[propext, Classical.choice, Quot.sound]` only).

### Added — Wave 20 (+3 Authored Modules, +4,934 LoC, +187 Theorems/Lemmas)
- **`LeanComplexity/WeakETHAndSurvivingHardness.lean`** (2,349 LoC, 63 theorems/lemmas) — Post-ETH fine-grained & parameterized triage atop `FineGrainedComplexity` and `ParameterizedComplexity`: `HasSlightlySubexpKCNF` ($2^{O(n/\sqrt{\log(n+2)})}$), `WeakETH` (no $2^{O(n^{1-\eta})}$ 3-SAT), `UnboundedCNFSETH` (with `seth_implies_unboundedCNFSETH`, `unboundedCNFSETH_implies_ovh`, `unboundedCNFSETH_implies_diameter_lb`), exact separation of `ETH` vs. `WeakETH`/`OVH` via separating models (`postETHModel`, `postETHUnboundedModel`, `postETHDomSetModel`), surviving conditional lower bounds (`ovh_surviving_diameter_lb`, `weakETH_implies_no_polyexp_fpt_domSet`, `weakETH_implies_domSet_lb`, `weakETH_implies_no_poly_3sat`), linear-vs-quadratic blowup triage (`linear_blowup_inherits_slightlySubexp`, `quadratic_blowup_fails_subexp_transfer`), and 6 non-vacuity witnesses.
- **`LeanComplexity/EquivariantColoringLP.lean`** (1,413 LoC, 77 theorems/lemmas) — $S_3$-equivariant pair-indicator LP & SDP relaxations for Graph 3-Coloring atop `PolynomialCalculusColoring` and `PolynomialCalculusLowerBounds`: $S_3$-invariant `pairIndicator` + $\mathbb{F}_3$ bridge $1-(c(u)-c(v))^2$, nested relaxations $A_0 \supseteq A_1 \supseteq A_2$ (`c5_conservation`, `four_vertex_pigeonhole`, `c4_diagonal_ge_one`, `diamond_tips_eq_one`, `triangle_barycentric`, `neighborhood_turan_bound`), universal triangle-free uniform $q = 2/5$ fractional ghost barrier (`triangleFree_A0_feasible_ghost`, `grotzsch_A0_feasible`, `a395Graph_A0_feasible`), rational Farkas dual framework (`farkas_dual_unsat`) with kernel-checked refutations of $K_4$, Moser spindle, and the 11-vertex Grötzsch graph (`grotzsch_A0_vs_A1_separation` via $D_5$-orbit Farkas certificate), plus exact KMS sum-of-squares PSD identity $3Q - J \succeq 0$ (`three_Q_sub_J_psd_of_coloring`, `ghost_C5_psd_check`, `psd_separates_fractional_ghost`).
- **`LeanComplexity/ModelFidelityAudit.lean`** (1,172 LoC, 47 theorems/lemmas) — Machine-checked definition-fidelity & non-collapse audit suite atop `Complexity`, `TM2Subroutine`, `Circuit`, `CircuitLowerBound`, and `TimeSpaceHierarchy`: ungrounded cost-model collapse (`everything_in_ungrounded_P`, `ungrounded_P_eq_NP`, `ungrounded_P_ne_NP_false`), truth-table/length-independent advice collapse vs. `InPPoly ⊂ Set.univ`, canonical `FinTM2` countability (`countable_P`, `countable_NP`, `countable_coNP`) + Cantor diagonalization (`not_countable_DecisionProblem`) proving strict non-collapse (`P_strict_subset_univ`, `NP_strict_subset_univ`, `ungrounded_strictly_wider_than_P`/`NP`), cross-model consistency bridges (`detTM_P_strict_subset_EXP`, `detTM_hierarchy_noncollapse`, `P_nonempty_and_nontrivial`), and Lean pitfall audit witnesses (`nat_sub_underflow_trap`, `div_zero_trap`).

---

## [1.4.0] - 2026-12-21

**84 Lean 4.33.1 modules** (**82 authored** + 2 Apache-2.0 base files), **204,043 authored LoC**, **6,238 proved theorems/lemmas**, **3,290/3,290 Lake jobs**, strict `lake --wfail build`, zero `sorry`, zero warnings, and zero custom axioms (`[propext, Classical.choice, Quot.sound]` only).

### Added — Wave 19 (+3 Authored Modules, +8,847 LoC, +259 Theorems/Lemmas)
- **`LeanComplexity/BooleanFourierAnalysis.lean`** (3,039 LoC, 137 theorems/lemmas) — Analysis of Boolean functions atop `SwitchingLemma`, `AC0ParityLowerBound`, and `PCPTheorem`: Walsh–Fourier orthogonality/inversion/Plancherel/Parseval/Poincaré (`PCPTheorem` bridge), `(2,4)`-Hypercontractivity (`hypercontractivity_2_4`, $\rho^2 \le 1/3$), Bonami (`bonami_degree_d`, $9^d$), KKL (`kkl_talagrand_ineq`, `kkl_max_influence`, `kkl_exists_influential_coord`), Kalai (2002) symmetric Arrow's Theorem (`kalai_nae_identity`, `arrows_theorem_fourier`), LMN (1993) decision-tree degree bound + random-restriction hypergeometric tail + width-$w$ DNF tail (`lmn_dnf_fourier_tail`, `ac0_restricted_dnf_fourier_tail` for restricted-$\rho$ depth-$d$ $\mathsf{AC}^0$ circuits), and 4 concrete witnesses (`dictator_witness`, `parity_witness`, `maj3_fourier_witness`, `hypercontractivity_tight_witness`).
- **`LeanComplexity/ParameterizedComplexity.lean`** (2,950 LoC, 54 theorems/lemmas) — Parameterized complexity (FPT, kernelization, color-coding, conditional ETH bridges) atop `MonotoneCircuitClique`, `FineGrainedComplexity`, and `ApproximationHardness`: abstract-cost-model `ParamProblem`/`HasFPTTime`/`HasXPTime`/`FPTReduction`/`HasKernel`/`HasPolyKernel` (`fpt_subset_xp`, `fpt_iff_kernelizable`), Buss Vertex Cover kernel (`buss_kernel_correct`, `buss_kernel_size_le`, `vertexCover_hasPolyKernel` with exact $2k^2+k+2$ vertex bound) + exact $O(2^k|E|)$ `vcBranchSolve`, Sunflower $d$-Hitting Set kernel reusing `erdos_rado_sunflower` ($\le d!\cdot k^d$), AYZ (1995) Color-Coding for $k$-Path (`colorfulPathDP_correct`, `colorfulPathDP_cost_le` $= O(2^k(|V|+|E|))$, `exists_k_perfect_coloring_family`), FPT reductions underlying `W[1]`-hardness ($k$-Clique $\leftrightarrow$ $k$-IS, $k$-Clique $\le_{\mathrm{fpt}}$ $k$-MulticoloredClique $\le_{\mathrm{fpt}}$ $k$-DominatingSet), conditional ETH bridges (`eth_implies_no_fpt_domSet`, `eth_implies_domSet_not_subexp_k`, `eth_canonicalHardDomSetModel`), and 5 witnesses.
- **`LeanComplexity/TotalSearchTFNP.lean`** (2,858 LoC, 68 theorems/lemmas) — Classical foundations of $\mathsf{TFNP}$ atop `Complexity`, `ApproximationHardness`, and private `ConcretePolynomialHierarchy`: `TotalSearchProblem`/`InTFNP`/`InFP`/`PolySearchReduces`, conditional implications (`p_eq_np_implies_tfnp_eq_fp` via concrete `FinTM2` prefix self-reduction, `tfnp_eq_fp_implies_np_inter_conp_eq_p`, Megiddo–Papadimitriou 1991 `np_eq_conp_of_tfnp_np_hard`), canonical syntactic classes & totality (`PPAD`, `PPADS`, `PPA`, `PPP`, `PLS`, `EOPL`), inclusion web (`ppad_reduces_to_ppa` bipartite double cover, `ppad_reduces_to_ppads`, `ppads_reduces_to_ppp`, `eopl_reduces_to_ppad`, `eopl_reduces_to_pls`, `eopl_in_ppad_inter_pls`), 2D Sperner in `PPAD`, Smith/Thomason second Hamiltonian cycle (`thomason_second_ham_cycle`) in `PPA`, weighted `LocalMaxCut` in `PLS` (bridged to `ApproximationHardness.IsLocalOptCut` & `maxCut_half_of_local_opt`), adaptive deterministic query lower bounds (`pigeon_det_query_lb`, `eol_det_query_lb`), and 6 concrete witnesses.

---

## [1.3.0] - 2026-12-21

**81 Lean 4.33.1 modules** (**79 authored** + 2 Apache-2.0 base files), **195,196 authored LoC**, **5,979 proved theorems/lemmas**, **3,287/3,287 Lake jobs**, strict `lake --wfail build`, zero `sorry`, zero warnings, and zero custom axioms (`[propext, Classical.choice, Quot.sound]` only).

### Added — Wave 18 (+3 Authored Modules, +19,159 LoC, +495 Theorems/Lemmas)
- **`LeanComplexity/AverageCaseComplexity.lean`** (2,895 LoC, 108 theorems/lemmas) — Levin average-case complexity (`AvgP`/`InLevinTailOn`) atop `Complexity`, `ImpagliazzoHardcore`, and `TM2Subroutine`: closure under polynomial/power overhead & Levin domination, Shannon/Levin coding domination, `BoundedHalting` completeness (`levin_distNP_complete`) **relative to** `UnivClockModel` + `PolyPrefixCode` and relaxed `IsPolyComputableDist` (with concrete `FinTM2`-backed `uniform_polyPrefixCode_witness`), Impagliazzo's Five Worlds exact partition (`five_worlds_valid_iff`, `every_world_satisfiable`, `distNP_hard_iff_upper_three`, plus 5 model witnesses), and `ImpagliazzoHardcore` bridge (`not_inHeurP_of_hardcore_family`).
- **`LeanComplexity/CircuitDepthNC.lean`** (6,979 LoC, 206 theorems/lemmas) — Non-uniform depth hierarchies atop `Circuit`: formula separator lemma, Spira (1971) & Brent-style formula balancing (`spira_formula_balancing`, `spira_formula_balancing_sharp`, `brent_formula_balancing`, `spira_witness_skewed8`), `InNC`/`InAC`/`InTC` hierarchy, parallel 3-to-2 carry-save adder tree proving `TC⁰ ⊆ NC¹` (`inTC_subset_inNC_succ`), `inNC_union_eq_inAC_union`, `inNC_union_eq_inTC_union`, `inNC_union_subset_inPPoly`, 6-layer `AC⁰` carry-lookahead addition (`cla_add_bit_in_AC0`, `cla_witness_4`), and `parity_in_NC1` (with proved $O(n \log n)$ size bound).
- **`LeanComplexity/NondeterministicTimeHierarchy.lean`** (9,285 LoC, 181 theorems/lemmas) — Concrete `FinTM2` nondeterministic time hierarchy atop `Complexity` and `ZakDelayedDiagonalization`: `V2Stack` compiled to `Turing.FinTM2`, exact `Nat.pair` round-trip encoding, concrete 8-stack universal simulator `univFinTM2` (`≤ (11·|p| + 14)(t + 1) + 2` steps, `univFinTM2_sim_exact`), Žák block partition, concrete 24-stack diagonalizer `zakDiagProg k`, and unconditional **cross-model** strict hierarchy `InNTIME2BigO (n^k) ⊊ InNTIME_FinTM2BigO (n^{k+1})` (`k ≥ 1`: `zakDiagLangBigO_in_NTIME_FinTM2BigO`, `ntime_poly_strict_separation_bigO`, `ntime_poly_strict_hierarchy`) with 6 concrete witnesses.

---

## [1.2.0] - 2026-12-12

**78 Lean 4.33.1 modules** (**76 authored** + 2 Apache-2.0 base files), **176,037 authored LoC**, **5,484 proved theorems/lemmas**, **3,284/3,284 Lake jobs**, strict `lake --wfail build`, zero `sorry`, zero warnings, zero custom axioms (`[propext, Classical.choice, Quot.sound]` only), and synced companion paper (`paper/main.pdf`).

### Added — Wave 17 (+3 Authored Modules, +7,160 LoC, +313 Theorems/Lemmas)
- **`LeanComplexity/CommunicationRandomized.lean`** (2,046 LoC, 107 theorems/lemmas) — Public-coin and private-coin randomized communication complexity atop `CommunicationComplexity.lean`: one-sided error amplification, exponential separations for $\mathsf{EQ}_n$ ($O(1)$ public-coin inner-product protocol & $O(\log n)$ private-coin polynomial fingerprinting over $\mathbb{F}_p$ via Bertrand's postulate + `Polynomial.card_roots'` vs. $D(\mathsf{EQ}_n) = n + 1$), **Newman's Theorem (1991)** via Chernoff–Hoeffding union bound, **Yao's Minimax Principle** & discrepancy lower bound, **Lindsey's Lemma**, and unconditional $\Omega(n)$ randomized communication lower bound for Inner Product ($\mathsf{IP}_n$), with 9 concrete finite-$n$ witnesses.
- **`LeanComplexity/ApproximationHardness.lean`** (2,839 LoC, 104 theorems/lemmas) — Hardness of approximation & gap reductions atop `PCPTheorem.lean`: gap optimization framework, tight probabilistic upper bounds for MAX-3SAT ($7/8$) and MAX-3LIN ($1/2$), **Håstad (2001) `3-LIN → 3-SAT`** exact $7/8$ gap reduction (`3|L| + satCount`), **FGLSS (1996) conflict-graph Clique reduction** (`cliqueNum = optSatCount`) & lexicographic-product self-improvement (`cliqueNum(G^{\otimes k}) = cliqueNum(G)^k`), Gallai duality + 3-SAT → Independent Set / Vertex Cover gap reductions + maximal-matching Vertex Cover 2-approximation, MAX-CUT $1/2$-approximation (probabilistic & 1-flip local search), and General TSP $\alpha$-inapproximability via Hamiltonian Cycle (with nonnegative symmetric `GeneralTSPInst` & constructive non-vacuity witness).
- **`LeanComplexity/StreamingComplexity.lean`** (2,275 LoC, 102 theorems/lemmas) — Data-stream space lower bounds & sketching atop `CommunicationComplexity.lean`: $p$-pass deterministic streaming-to-communication reduction ($\Omega(n/p)$ bits for $\mathsf{EQ}_n$ & $\mathsf{DISJ}_n$, with tight 1-pass XOR upper bound for $\mathsf{EQ}_n$), exact 1-pass $\Omega(n)$ space lower bounds for $F_0$ and bounded-length $F_\infty$ / $F_2$ (with constructive finite-state `exactF0Alg` & `exactBoundedFreqAlg` non-vacuity witnesses), **Alon–Matias–Szegedy (1999) Tug-of-War $F_2$ Sketch** (4-wise independent sign families, exact unbiasedness $\mathbb{E}[Z^2]=F_2$, exact variance $2(F_2^2 - F_4) \le 2 F_2^2$, and rational Chebyshev concentration), **Boyer–Moore Majority**, **Misra–Gries $k$-Counter Heavy Hitters**, and **Vitter (1985) Reservoir Sampling** exact $1/m$ uniformity.

### Added — Upgraded GitHub Documentation Suite
- [`CHANGELOG.md`](CHANGELOG.md) — Full Keep-a-Changelog release history from `v0.1.0` through `v1.2.0`.
- [`CONTRIBUTING.md`](CONTRIBUTING.md) — Toolchain specification, Lean 4.33 `module` template, strict epistemic hygiene policy, zero-`sorry` / standard-axioms build gate, and 3-stage `Explore → Prove → Judge` contributor protocol.
- [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) — Complete 8-layer thematic architecture and verified module import graph across all 78 modules.
- [`docs/UPSTREAM_CONTRIBUTIONS.md`](docs/UPSTREAM_CONTRIBUTIONS.md) — Verified log of downstream/upstream ecosystem contributions across LeftToSolve (`lefttosolve2/open-math-agents`: 53 verified proofs/reductions), Google DeepMind `formal-conjectures` (24 approved PRs + `#9221`), and OpenGoat (`pequalnp.com` / `A-395`).

---

## [1.1.0] - 2026-12-07

**75 Lean 4.33.1 modules** (**73 authored** + 2 Apache-2.0 base files), **168,877 authored LoC**, **5,193 proved theorems/lemmas**, **3,280/3,280 Lake jobs**, zero warnings, zero `sorry`, standard axioms only, and synced **53-page companion paper** (`paper/main.pdf`).

### Added — Wave 16 (+2 Authored Modules, +5,938 LoC, +240 Theorems/Lemmas)
- **`LeanComplexity/PolynomialCalculusLowerBounds.lean`** (3,150 LoC, 116 theorems/lemmas):
  - General Polynomial Calculus (`PCDerives`) over arbitrary fields with the **Razborov (1998) / Mikša–Nordström (2015, Lemma 3.15) linear reduction operator criterion** (`pc_no_refutation_of_subspace`, `pc_no_refutation_of_reduction_op`, `pc_no_refutation_of_miksa_nordstrom`), closing OpenGoat `A-395` / `READING.md §5 item 4`.
  - **Sharpened degree-$2n$ (and $2n+1$) completeness** of 1-variable $\mathbb{F}_3$ PC via Lagrange indicator polynomials (`sum_lagrangeIndicator`, `pc1_complete_deg_two_mul`), closing `READING.md §7.9`.
  - **Closed-form universal degree-3 PC barrier for all triangle-free graphs** (`triangleFree_no_pc1_deg3`), kernel-certifying both the 11-vertex Grötzsch graph $M_2(C_5)$ (`grotzsch_no_pc1_deg3`) and the 22-vertex `A-395` graph $M_3(C_7)$ (`a395Graph_no_pc1_deg3`) without external solvers or `native_decide`.
  - **Unconditional Grigoriev (1998) / BGIP (2001) Tseitin PC degree lower bounds** over every field of $\mathrm{char}\neq 2$: general cut-gap theorem (`tseitin_pc_degree_lb`), linear $\Omega(n)$ expander bound (`tseitin_expander_linear_degree_lb`), explicit 4-regular 2D torus $\Omega(\sqrt{N})$ (`torus2D_tseitin_unsat_and_hard`), and explicit 6-regular 3D torus $\Omega(N^{2/3})$ (`torus3D_tseitin_unsat_and_hard`).
- **`LeanComplexity/PolynomialCalculusSizeDegree.lean`** (2,788 LoC, 124 theorems/lemmas):
  - **Impagliazzo–Pudlák–Sgall (1999) / ABRW (2002) PCR Size–Degree Trade-off** (`pcr_size_degree_tradeoff`, `pcr_exp_monomialSize_lb_of_degree_lb`) for unrestricted (possibly non-multilinear) $0/1$-PCR refutations over multilinear axioms.
  - **Degree-1 linear transfer** $x_i \mapsto \frac{1-y_i}{2},\;\bar{x}_i \mapsto \frac{1+y_i}{2}$ from $0/1$-PCR to $\pm 1$-PC over any field with $(2 : F) \neq 0$ (`pcr_refutation_transfer_pmOne`).
  - **Unconditional exponential PCR monomial-size lower bounds**: $2^{\lfloor m/4100 \rfloor} = 2^{\Omega(N^{1/3})}$ on explicit unsatisfiable 3D torus Tseitin contradictions (`torus3D_tseitin_pcr_unsat_and_exp_hard`) and $2^{\Omega(N)}$ on bounded-degree edge expanders (`expander_tseitin_pcr_exp_size_lb`).

---

## [1.0.0] - 2026-12-07

**73 Lean 4.33.1 modules** (**71 authored** + 2 Apache-2.0 base files), **162,939 authored LoC**, **5,035 proved theorems/lemmas**, **3,278/3,278 Lake jobs**, zero warnings, zero `sorry`, and synced **52-page companion paper** (`paper/main.pdf`) achieving full Woeginger archive barrier-taxonomy coverage.

### Added — Wave 15 (+4 Authored Modules, +8,594 LoC, +363 Theorems/Lemmas)
- **`LeanComplexity/TardosMonotoneGap.lean`** (1,508 LoC, 78 theorems) — Tardos (1988) exponential monotone-vs-general circuit gap atop `MonotoneCircuitClique.lean`, Lovász (1979) $\vartheta$-function sandwich ($\omega \le \bar{\vartheta} \le \chi$), product bound ($n \le \vartheta \cdot \bar{\vartheta}$), exact 3D radical umbrella $\bar{\vartheta}(C_5) = \sqrt{5}$ ($2 < \sqrt{5} < 3$), and $2^{\Omega(n^{1/8})}$ monotone lower bound for every clique-vs-coloring separator.
- **`LeanComplexity/TSPExtendedFormulation.lean`** (2,296 LoC, 111 theorems) — FMPTW (2012 §5) concrete `ATSP(K_N)` ($N = 55n^2 - 42n + 3$) and symmetric `TSP(K_{3N})` ($3N = 165n^2 - 126n + 9$) extended-formulation lower bounds ($3^n \le 2^n \cdot \mathrm{xc}$) over all Hamiltonian cycles via Karp-buffer rails and 3-vertex undirected expansion, with concrete $n = 0, 1, 2$ witnesses.
- **`LeanComplexity/CliqueHeuristicCounterexamples.lean`** (2,777 LoC, 87 theorems) — Parametric unbounded-gap counterexample families (over arbitrary tie-breaking) for max-degree Clique, min-degree/core-peeling Clique ($K_{k,k} \sqcup K_k$), min-degree MIS, connected $t$-swap local-search Clique, and Chvátal–Johnson harmonic greedy Vertex Cover, plus algebraic non-Hamiltonicity of the 3-regular girth-5 hypohamiltonian Petersen graph.
- **`LeanComplexity/PolynomialCalculusColoring.lean`** (2,013 LoC, 87 theorems) — 1-variable $\mathbb{F}_3$ Polynomial Calculus for 3-coloring: soundness, exact degree-3 $K_4$ refutation, Hajós join degree accounting + 7-vertex Moser spindle witness, kernel-checked degree-1 transfer $x_v \mapsto y_{v,1} - y_{v,2}$ to Lauria–Nordström (2023) 0/1 PC (closing OpenGoat `A-395 §5(d)`), and generalized Mycielskian non-3-colorability with the 22-vertex, 42-edge `generalizedMyc 7 3` witness.

---

## [0.9.0] - 2026-12-06

**69 Lean 4.33.1 modules** (**67 authored** + 2 base files), **154,345 authored LoC**, **4,568 proved theorems/lemmas**, **3,270/3,270 Lake jobs**, and **50-page companion paper**.

### Added — Wave 14 (+4 Authored Modules, +9,721 LoC, +349 Theorems/Lemmas)
- **`LeanComplexity/GoldwasserSipser.lean`** (2,145 LoC) — Goldwasser–Sipser (1986) Set Lower-Bound Protocol via pairwise-independent `AffineHash` Bonferroni inclusion–exclusion, genuine $r$-blind 1-round `PrivateCoinIP2` for Graph Non-Isomorphism, Orbit–Stabilizer $\mathsf{GNI} \in \mathsf{AM}$, and Babai (1985) $\mathsf{MA} \subseteq \mathsf{AM}$.
- **`LeanComplexity/WeisfeilerLemanCFI.lean`** (2,335 LoC) — 1-WL color refinement ($C_6$ vs. $K_3 \sqcup K_3$ regular-graph collapse) and Cai–Fürer–Immerman (1992) GI barrier (twist invariance, local indistinguishability, uncolored 3-regular separation, and 40-vertex $K_4$ CFI witness).
- **`LeanComplexity/SchaeferDichotomy.lean`** (3,469 LoC) — Schaefer's (1978) Boolean CSP dichotomy: all 6 polymorphism-closed polynomial-time deciders (`0`-valid, `1`-valid, Horn, Dual-Horn, Baker–Pixley 2-SAT Bijunctive, and Affine/XOR atop `XorSatClustering.lean`), plus linear-size reductions $3\text{-}\mathsf{SAT} \le_p \text{1-in-3 SAT}$ and $\mathsf{NAE\text{-}3SAT}$.
- **`LeanComplexity/FineGrainedComplexity.lean`** (1,772 LoC) — Williams (2005) Split-and-List $\mathsf{SETH} \to \mathsf{OV}$, Roditty–Vassilevska Williams (2013) sparse $\mathsf{OV} \to \text{Graph Diameter } 2 \text{ vs. } 3$, and IPZ (2001) Sparsification Tree Core.

---

## [0.8.0] - 2026-12-06

**65 Lean 4.33.1 modules** (**63 authored** + 2 base files), **144,624 authored LoC**, **4,219 proved theorems/lemmas**, and **49-page companion paper**.

### Added — Wave 13 (+3 Authored Modules, +12,871 LoC, +357 Theorems/Lemmas)
- **`LeanComplexity/YaoOWFAmplification.lean`** (7,441 LoC) — Yao (1982) weak-to-strong one-way function amplification over `FinTM2`: $t$-fold direct product `gFn`, 28-stack universal `FinTM2` poly-time compiler (`gFn_polyTime`), and rational Bernoulli hybrid security reduction (`yao_weak_to_strong_owf`).
- **`LeanComplexity/AMPerfectCompleteness.lean`** (4,943 LoC) — FGMZS (1989) $\mathsf{AM}$ perfect completeness (`fgmzs_am_perfect_completeness`) and $\mathsf{AM} \subseteq \Pi_2^p$ (`am_pi2_characterization`), with concrete `FinTM2` binary gadgets for `Nat.sqrt`, `Nat.pair`, `Nat.unpair`, and `Nat.xor`.
- **`LeanComplexity/KahnPermanentPolarization.lean`** (487 LoC) — Kahn's permanent cubic-ideal polarization over arbitrary integral domains ($\mathrm{char}=2$ and $\mathrm{char}\neq 2$) with a $2\times 2$ Hadamard witness.

---

## [0.7.0] - 2026-12-06

**62 Lean 4.33.1 modules** (**60 authored** + 2 base files), **131,753 authored LoC**, **3,862 proved theorems/lemmas**, **3,260/3,260 Lake jobs**.

### Added — Wave 12 (+4 Authored Modules, +4,706 LoC, +206 Theorems/Lemmas)
- **`LeanComplexity/SliceFunctions.lean`** (1,509 LoC) — Berkowitz (1982) / Wegener (1985) slice-function transfer (`monotone size ≤ 2s + 2n³ + 2n² + 4n + 4` on every $k$-slice).
- **`LeanComplexity/ThresholdCircuitLowerBounds.lean`** (1,261 LoC) — HMPST (1993) depth-2 threshold circuit lower bound ($\mathsf{IP}_2 \notin \mathsf{MAJ} \circ \mathsf{THR}$) atop `GoldreichLevin.lean` via Lindsey's Lemma and dyadic halfspace decomposition.
- **`LeanComplexity/ExactExponentialAlgorithms.lean`** (1,242 LoC) — Held–Karp (1962) $O(n^2 2^n)$ asymmetric TSP DP, Horowitz–Sahni (1974) $O(2^{n/2})$ Subset-Sum, and Bellman (1957) pseudo-polynomial binary bit-length trap.
- **`LeanComplexity/RelaxationGaps.lean`** (694 LoC) — SAT-LP all-$\frac{1}{2}$ integrality gap, Vertex Cover LP gap $2(n-1)/n \to 2$ on $K_n$, and Goemans–Williamson (1995) Max-Cut SDP on $C_5$ ($5(5+\sqrt{5})/8 > 4$).

---

## [0.6.0] - 2026-12-05

**58 Lean 4.33.1 modules** (**56 authored** + 2 base files), **127,047 authored LoC**, **3,656 proved theorems/lemmas**, **3,255/3,255 Lake jobs**.

### Added — Wave 11 (+6 Authored Modules, +4,798 LoC)
- **`LeanComplexity/QuantumQueryLowerBounds.lean`** (517 LoC) — BBCMW (2001) quantum query polynomial method atop `PolynomialMethod.lean` ($n \le 2T$ for bounded-error $\mathsf{PARITY}_n$ and exact $\mathsf{OR}_n$, plus 1-query Deutsch witness).
- **`LeanComplexity/StableSetExtendedFormulation.lean`** (539 LoC) — FMPTW (2012) concrete stable-set polytope barrier ($3^n \le 2^n \cdot \mathrm{xc}$ on an explicit $2n^2$-vertex graph bridged to Mathlib's `SimpleGraph.IsIndepSet`).
- **`LeanComplexity/XorSatClustering.lean`** (744 LoC) — $\mathbb{F}_2$ Gaussian elimination (`solveCost ≤ (m+1)²(n+1)`) and Hadamard $3$-XOR clustering counterexample.
- **`LeanComplexity/LocalConsistency.lean`** (484 LoC) — Atserias–Dalmau (2008) exact equivalence between $k$-consistent families and Resolution width $< k$, plus $K_4$ Tseitin barrier.
- **`LeanComplexity/PudlakProofSystemOptimal.lean`** (663 LoC) — Cook–Reckhow / Pudlák `p`-optimal proof systems under $\mathsf{P} = \mathsf{NP}$ (linked from `formal-conjectures` `#9218`).
- **`LeanComplexity/SquareRootSumReduction.lean`** (1,851 LoC) — Quadratic-time binary-squaring `FinTM2` proving `isPolyTime_squareRootSum_of_twoSided` (linked from `formal-conjectures` `#9219`).

---

## [0.5.0] - 2026-12-03

**52 Lean 4.33.1 modules** (**50 authored** + 2 base files), **122,249 authored LoC**, **3,491 proved theorems/lemmas** (per companion paper Table 1), and **46-page companion paper**.

### Added — Wave 10 (+6 Authored Modules, +40,669 LoC)
- **`LeanComplexity/CookLevin.lean`** (10,509 LoC) — Concrete Cook–Levin theorem for `FinTM2`: linear-size Tseitin reduction, concrete `SAT` and `3-SAT` verifiers, two-stage polynomial-time tableau compiler proving `IsNPComplete SAT3Lang`, `IsNPComplete SATLang`, and `P = NP ↔ SAT3Lang ∈ P`.
- **`LeanComplexity/ConcretePolynomialHierarchy.lean`** (4,660 LoC) — Concrete `FinTM2` `PolyPredClass` instantiation, concrete Sipser–Gács–Lautemann ($\mathsf{BPP} \subseteq \Sigma_2^p \cap \Pi_2^p$), concrete Karp–Lipton ($\mathsf{NP} \subseteq \mathsf{P/poly} \implies \mathsf{PH} = \Sigma_2^p$), and upward PH collapse.
- **`LeanComplexity/ValiantSharpP.lean`** (3,702 LoC) — Valiant's (1979) `#P`-completeness of the Permanent: $4 \times 4$ XOR/clause gadgets, master identity $\mathrm{perm}(M_\varphi) = 4^{3m} \cdot \mathrm{count}(\varphi)$, and $\mathbb{Z} \to \mathbb{N} \to \{0,1\}$ binary-edge reductions.
- **`LeanComplexity/TimeSpaceHierarchy.lean`** (12,139 LoC) — Concrete deterministic time and space hierarchy theorems on multi-tape `DetTM`s: $\mathsf{P}_{\mathrm{TM}} \subsetneq \mathsf{EXP}_{\mathrm{TM}}$, $\mathsf{L}_{\mathrm{TM}} \subsetneq \mathsf{PSPACE}_{\mathrm{TM}} \subsetneq \mathsf{EXPSPACE}_{\mathrm{TM}}$, and $\mathsf{L} \subseteq \mathsf{P} \subseteq \mathsf{PSPACE} \subseteq \mathsf{EXP} \subseteq \mathsf{EXPSPACE}$.
- **`LeanComplexity/FaginTheorem.lean`** (7,894 LoC) — Concrete Fagin's theorem extending `EhrenfeuchtFraisse.lean`: $\mathsf{NP} = \exists\mathsf{SO}$, $\mathsf{coNP} = \forall\mathsf{SO}$, and $\mathsf{FO} \subsetneq \exists\mathsf{SO}$.
- **`LeanComplexity/SmolenskyAC0p.lean`** (1,765 LoC) — End-to-end Razborov–Smolensky lower bound atop `PolynomialMethod.lean`: $p^{\Omega(n^{1/(2d)})}$ size bound, $\mathsf{PARITY} \notin \mathsf{AC}^0[p]$, and $\mathsf{AC}^0[2] \nsubseteq \mathsf{AC}^0[p]$ for every odd prime $p$.

---

## [0.4.0] - 2026-12-02

**46 Lean 4.33.1 modules** (**44 authored** + 2 base files), **81,580 authored LoC**, and **43-page companion paper** completing the **4-Barrier Tetrad** of $\mathsf{P}$-vs.-$\mathsf{NP}$.

### Added — Wave 9 (+4 Authored Modules)
- **`LeanComplexity/LocalityBarrier.lean`** (3,052 LoC) — CHOPRS (2020/2022) Locality Barrier and Oliveira–Santhanam (2018) Hardness Magnification atop `NaturalProofs.lean`.
- **`LeanComplexity/OracleIndependence.lean`** (1,953 LoC) — Hartmanis–Hopcroft (1976) formal oracle independence atop `RelativizationBarrier.lean`, Ladner's (1975) $\mathsf{NP}$-intermediate theorem, and Mahaney's (1982) sparse $\mathsf{NP}$-completeness theorem.
- **`LeanComplexity/HardnessVsRandomness.lean`** (5,879 LoC) — Impagliazzo–Wigderson (1997) derandomization ($\mathsf{E} \nsubseteq \mathrm{SIZE}(2^{\varepsilon n}) \implies \mathsf{BPP} = \mathsf{P}$), Yao Next-Bit Test, NW designs, Yao & Expander-Walk XOR Lemmas, and multilinear LDE self-correction.
- **`LeanComplexity/KannanAndAsymmetricLP.lean`** (2,745 LoC) — Kannan's (1982) $\Sigma_2^p \nsubseteq \mathrm{SIZE}(n^k)$ and Kaibel–Weltge / FMPTW / Rothvoß asymmetric extended-formulation lower bounds.

### Changed
- Upgraded `AlgebrizationBarrier.lean` (4,233 LoC) from prime fields to **all finite fields $\mathbb{F}_{p^e} \simeq \mathrm{AdjoinRoot}(f)$** (including explicit $\mathbb{F}_4$ coverage) following upstream `@bocowgill` peer review.
- Refactored `InteractiveProofs.lean` (`schwartz_zippel`) directly onto Mathlib's `MvPolynomial.schwartz_zippel_totalDegree`.

---

## [0.3.0] - 2026-12-02

**42 Lean 4.33.1 modules** (**40 authored** + 2 base files), **67,117 authored LoC**, **2,548/2,548 Lake jobs**, and **38-page companion paper**.

### Added — Wave 8 (+4 Authored Modules)
- **`LeanComplexity/PCPTheorem.lean`** (4,159 LoC) — BLR linearity testing & self-correction, Hadamard PCP, Spectral Expander Mixing Lemma, Dinur (2007) quantitative gap amplification, and Gap-2CSP ↔ 2-query PCP equivalence.
- **`LeanComplexity/AC0ParityLowerBound.lean`** (2,166 LoC) — Full iterated Håstad (1986) depth-$d$ switching collapse atop `SwitchingLemma.lean`, proving $\mathsf{PARITY} \notin \mathsf{AC}^0$ and $\mathsf{AC}^0 \subsetneq \mathsf{NC}^1$.
- **`LeanComplexity/AlgebraicComplexity.lean`** (3,754 LoC) — Valiant's $\mathsf{VP}$/$\mathsf{VNP}$, Strassen homogenization, Baur–Strassen (1983) partial derivative theorem, Ryser's formula, $\mathrm{perm} \in \mathsf{VNP}$, and division-free Bird $O(n^4)$ circuit proving $\det \in \mathsf{VP}$.
- **`LeanComplexity/WilliamsCircuitLowerBound.lean`** (3,473 LoC) — Ryan Williams's (2011/2014) non-relativizing algorithmic method (`Fast Circuit-SAT ⟹ NEXP ⊈ P/poly`, Nisan–Wigderson PRG, BFNW, IKW Easy Witness Lemma).

---

## [0.2.0] - 2026-12-02

**38 Lean 4.33.1 modules** (**36 authored** + 2 base files), **53,565 authored LoC**, **2,521/2,521 Lake jobs**, `CITATION.cff`, CI badges, and **36-page companion paper**.

### Added — Wave 7 (+3 Authored Modules)
- **`LeanComplexity/MonotoneCircuitClique.lean`** (2,221 LoC) — Erdős–Rado Sunflower Lemma and Razborov (1985) / Alon–Boppana (1987) approximation method proving $2^{\Omega(n^{1/8})}$ monotone circuit lower bounds for $\mathsf{CLIQUE}$.
- **`LeanComplexity/IPeqPSPACE.lean`** (2,469 LoC) — Shamir's (1992) $\mathsf{IP} = \mathsf{PSPACE}$ via QBF multilinear prenex compilation, degree-$\le 2$ linearization, Bertrand prime-field instantiation, and bounded-stack $\mathsf{IP} \subseteq \mathsf{PSPACE}$.
- **`LeanComplexity/TodaTheorem.lean`** (3,501 LoC) — Toda's (1991) $\mathsf{PH} \subseteq \mathsf{BP}\cdot\oplus\mathsf{P} \subseteq \mathsf{P}^{\#\mathsf{P}[1]}$ atop `ValiantVazirani.lean`.

---

## [0.1.0] - 2026-12-02

Initial standalone public release of **`mcmorrod-web/lean-complexity-theory`**: **35 Lean 4.33.1 modules** (**33 authored** across Waves 1–6, **45,374 authored LoC** + 2 attributed Apache-2.0 base files `BitstringEncoding.lean` & `Complexity.lean`), **2,280/2,280 Lake jobs**, GitHub Actions CI, `scripts/verify.sh`, Apache-2.0 `LICENSE` & `NOTICE`, and **35-page companion paper**.

### Added — Waves 1–6 (33 Authored Modules + 2 Base Files)
- **Foundations & Non-Uniform Circuits**: `BitstringEncoding.lean` (base), `Complexity.lean` (base), `Circuit.lean`, `PSubsetInPPoly.lean`, `CircuitLowerBound.lean`, `BPPSubsetInPPoly.lean`, `Barrington.lean`, `Catalytic.lean`, `RangeAvoidance.lean`, `NegationLimitedCircuit.lean`, `SwitchingLemma.lean`, `PolynomialMethod.lean`, `ExtendedFormulations.lean`.
- **Uniform, Query, Space, Isolation & Logic**: `TM2Subroutine.lean`, `SearchToDecision.lean`, `ZakDelayedDiagonalization.lean`, `AbstractComplexity.lean`, `KarchmerWigderson.lean`, `IsolationLemma.lean`, `ValiantVazirani.lean`, `LeftoverHashLemma.lean`, `OneTapeLowerBound.lean`, `EhrenfeuchtFraisse.lean`, `CommunicationComplexity.lean`, `DecisionTreeComplexity.lean`, `ReachabilitySpace.lean`, `ImpagliazzoHardcore.lean`, `GoldreichLevin.lean`, `LocalNC0.lean`.
- **Barriers, Proof Complexity, Interactive Proofs & PH**: `NaturalProofs.lean`, `RelativizationBarrier.lean`, `AlgebrizationBarrier.lean`, `ProofComplexity.lean`, `InteractiveProofs.lean`, `PolynomialHierarchy.lean`.
