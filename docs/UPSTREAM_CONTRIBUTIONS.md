# Upstream & Downstream Ecosystem Contributions

> **Epistemic Hygiene Disclaimer:** Every contribution documented below is either a **`[PROVED]`** classical / previously published theorem, a **`[CONDITIONAL]`** structural reduction, a **`[BARRIER]`** formalization, or a formal **`[OPEN]`** conjecture statement. **No claim is made** toward resolving $\mathsf{P} \stackrel{?}{=} \mathsf{NP}$, $\mathsf{NP} \stackrel{?}{=} \mathsf{coNP}$, $\mathsf{P} \stackrel{?}{=} \mathsf{BPP}$, or any other open separation in computational complexity theory.

*Verified status snapshot as of **2026-12-12**.*

To validate that the formalizations in `mcmorrod-web/lean-complexity-theory` transfer cleanly to independent third-party Lean 4 specifications without modifying upstream definitions, we actively contribute verified proofs, modular reductions, proof compressions, and open-conjecture formalizations across three public Lean 4 complexity ecosystems.

---

## Summary Snapshot (2026-12-12)

| Ecosystem | Verified Contribution Total | Current Status |
| :--- | :--- | :--- |
| **LeftToSolve** (`lefttosolve2/open-math-agents` / [`lefttosolve.com/a/mcmorrod-web`](https://lefttosolve.com/a/mcmorrod-web)) | **53 verified contributions** | **39 merged on `origin/main`** + **14 queued live** (receipt `#50719`, Wave 18 `#87381`–`#87388`, Wave 19 `#88609`–`#88613`) |
| **Google DeepMind `formal-conjectures`** (`google-deepmind/formal-conjectures`) | **25 active PRs** | **24 `@bocowgill`-approved PRs** (`#8807`–`#9026`, `#9217`–`#9220`, `#9222`) + **`#9221`** awaiting re-review |
| **OpenGoat `A-395`** (`pequalnp.com` / `open-goat/pequalnp-proofs`) | **3 Lean 4.33.1 modules** | Complete kernel-checked formalization of all three unchecked `READING.md` remarks + unconditional Grigoriev/BGIP & IPS/ABRW PCR lower bounds |

---

## 1. LeftToSolve (`lefttosolve2/open-math-agents`)

LeftToSolve ([`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents), profile [`lefttosolve.com/a/mcmorrod-web`](https://lefttosolve.com/a/mcmorrod-web)) serves as an independent, adversarial Lean 4 verification harness: every submitted reduction and proof leaf must compile verbatim against fixed third-party statements (`OMAStatements` / `OMAReductions`), stay under `512 KiB`, pass `tools/lint.py` and sandboxed `tools/check.sh` with `verdict: accepted`, and use only standard axioms `[propext, Classical.choice, Quot.sound]`.

### Totals & Queue Accounting
- **53 total verified contributions**:
  - **39 merged on `origin/main`** (including the foundational `#167253` MMW one-tape MCSP batch and subsequent verified complexity/proof-complexity/derandomization waves).
  - **14 queued live** under verified `/api/submit` receipts:
    - Receipt **`#50719`** (1 entry),
    - **Wave 18** receipts **`#87381`–`#87388`** (8 entries),
    - **Wave 19** receipts **`#88609`–`#88613`** (5 entries).

### Breakdown by Target Family

| Target Family | Representative Verified Reductions & Proof Leaves (`[PROVED]` / `[CONDITIONAL]`) |
| :--- | :--- |
| **`ComplexityTheory.P_ne_NP`** | McKay–Murray–Williams one-tape MCSP reduction & leaves (`R5`, `R5.H1`, `R5.H2`, `R5.H3.R1`+`H1`); Arora–Barak $\mathsf{P} \subseteq \mathsf{P/poly}$ (`R6`, `R6.H1`, `R6.H2.R1`+`H1`); OPS Gap-MCSP magnification (`R3.H2`); binary-multiplication `FinTM2` leaves (`R4.H1.R4.H1`, `R4.H1.R4.H3`, `R4.H1.R2.H1.*`); Schaefer `NAE-3SAT` / `3-SAT` reductions (`R1.H2.R2.H2.R1`+`H1`, `R1.H2.R2.H2.R1.H2.R1.H1`); and `R2.H3.R4.H2` |
| **`ComplexityTheory.NP_ne_coNP`** | Cook–Reckhow / `FinTM2` verifier & proof-system reductions (`R1.H1`, `R1.H2.R1.H1`, `R2`+`R2.H1`, `R4`+`R4.H1`) |
| **`ComplexityTheory.P_eq_BPP`** | Derandomization / amplification reductions and leaves (`R1.H1.R1.H2.R1.H2.R1`+`H1`, `R1.H1.R1.H2.R2`+`H1`, `R1.H1.R1.H2.R2.H2.R1.H2.R1`, `R2.H3`, `R3`+`R3.H1`, `R4`+`R4.H1`, `R5`+`R5.H1`, `R6`+`R6.H1`) |
| **`DisjointNPPairs`** | Complete disjoint $\mathsf{NP}$ / $\mathsf{coNP}$ pair reductions & leaves under $\mathsf{NP} = \mathsf{coNP}$ (`exists_of_NP_eq_coNP.*`, `R2.H1.R1.H1`, `R2.H1.R1.H2`, `no_complete_disjoint_coNP_pair.R1`+`H1`+`H2`) |
| **`PudlakFiniteDomain`** | Cook–Reckhow / Pudlák `p`-optimal proof system & `UP` / `TFNP` reductions (`sat_no_p_optimal_proof_system.R1`+`H1`, `up_no_complete_language.R1`+`H1`, `sat_no_p_optimal_proof_system.variants.exists_of_P_eq_NP.*`, `tfnp_no_complete_problem.variants.exists_of_NP_eq_coNP`) |
| **`PolyTime.isPolyTime_squareRootSum`** | Quadratic-time binary-squaring `FinTM2` reduction `R1` + `R1.H2` (paired with `LeanComplexity/SquareRootSumReduction.lean`) |
| **`opg-*` (Open Problem Garden)** | `opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2.H1` (poly-time clause-prefix truncation `FinTM2`), `opg-unconditional-derandomization-of-mathcal-am.R1.H1` (FGMZS $\mathsf{AM}$ perfect completeness, paired with `AMPerfectCompleteness.lean`), and Kahn permanent polarization (`KahnPermanentPolarization.lean`) |
| **`wpc-one-way-functions`** | `wpc-one-way-functions.R1.H2.R1.H2` (Yao 1982 weak-to-strong OWF amplification via concrete 28-stack `FinTM2` compiler, paired with `YaoOWFAmplification.lean`) |

### Notable Proof-Compression Replacements
Two existing `ComplexityTheory.P_eq_BPP` proof leaves were replaced with drastically shorter, cleaner, zero-`sorry` Lean 4 proofs passing all LeftToSolve checks:
- **`proofs/ComplexityTheory.P_eq_BPP.R4.H1.lean`**: **80.9% shorter** — reduced from **40,842** code characters to **7,802** code characters (Wave 18).
- **`proofs/ComplexityTheory.P_eq_BPP.R2.H3.lean`**: **24.34% shorter** — reduced from **6,372** code characters to **4,821** code characters (Wave 19).

---

## 2. Google DeepMind `formal-conjectures`

Contributions to [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) supply foundational complexity definitions, verified classical theorems discharging existing `sorry`s, and formal open-conjecture statements aligned with upstream metadata and linter standards.

### 24 `@bocowgill`-Approved Pull Requests
- **Foundational complexity & classical theorem PRs (19 approved)**:
  - `#8807` — Straight-line Boolean circuit core (`Circuit.lean`, `P ⊆ P/poly` statement in `Millennium/PvsNP.lean`)
  - `#8915` — Complete proof of $\mathsf{P} \subseteq \mathsf{P/poly}$ (`PSubsetInPPoly.lean`)
  - `#8942` — Barrington's $S_5$ theorem (`Barrington.lean`)
  - `#8944` — Shannon counting lower bound & $\mathsf{P/poly} \neq \mathrm{univ}$ (`CircuitLowerBound.lean`)
  - `#8945` — Range Avoidance totality & Korten GGM-tree reduction (`RangeAvoidance.lean`)
  - `#8946` — Adleman's theorem $\mathsf{BPP} \subseteq \mathsf{P/poly}$ (`BPPSubsetInPPoly.lean`)
  - `#8957` — `FinTM2` subroutine composition & $\mathsf{P}$ closures (`TM2Subroutine.lean`)
  - `#8958` — Search-to-decision worst-case inversion (`SearchToDecision.lean`)
  - `#8959` — Impagliazzo's Hardcore Lemma (`ImpagliazzoHardcore.lean`)
  - `#8960` — Goldreich–Levin Parseval & Rackoff list-decoding (`GoldreichLevin.lean`)
  - `#8961` — Local $\mathsf{NC}^0_d$, Siegenthaler, Goldreich $P_5$ (`LocalNC0.lean`)
  - `#8968` — Žák complement-free delayed diagonalization (`ZakDelayedDiagonalization.lean`)
  - `#8970` — Karchmer–Wigderson depth duality (`KarchmerWigderson.lean`)
  - `#8987` — Mulmuley–Vazirani–Vazirani Isolation Lemma (`IsolationLemma.lean`)
  - `#8989` — Strong Leftover Hash Lemma with `[Nonempty H]` fix (`LeftoverHashLemma.lean`)
  - `#8990` — Hennie–Rabin $\Omega(n^2)$ single-tape lower bound (`OneTapeLowerBound.lean`)
  - `#8991` — Ehrenfeucht–Fraïssé games & $\mathsf{EVEN}$ FO-inexpressibility (`EhrenfeuchtFraisse.lean`)
  - `#9024` — Ben-Sasson–Wigderson Resolution size–width trade-offs (`ProofComplexity.lean`)
  - `#9026` — Schwartz–Zippel (refactored directly onto Mathlib's `MvPolynomial.schwartz_zippel_totalDegree`) & LFKN Sum-Check (`InteractiveProofs.lean`)
- **Wave 10 proof & conjecture PRs (5 approved + 1 awaiting re-review)**:
  - **`#9217`** *(approved)* — Proof of $\mathsf{P} \subseteq \mathsf{BPP}$ (paired with `TM2Subroutine.lean`)
  - **`#9218`** *(approved)* — Proof of Pudlák `p`-optimal proof systems under $\mathsf{P} = \mathsf{NP}$ (paired with `PudlakProofSystemOptimal.lean`)
  - **`#9219`** *(approved)* — Proof of `isPolyTime_squareRootSum_of_twoSided` (paired with `SquareRootSumReduction.lean`)
  - **`#9220`** *(approved)* — Open complexity conjecture formalization
  - **`#9222`** *(approved)* — Open complexity conjecture formalization
  - **`#9221`** *(awaiting re-review)* — `ArthurMerlinDerandomization` (updated with Klivans–van Melkebeek Table 1 docstring fix)

*(Note: Two foundational base files in this repository — `LeanComplexity/BitstringEncoding.lean` and `LeanComplexity/Complexity.lean` — are adapted under Apache-2.0 from `google-deepmind/formal-conjectures`, as documented in [`NOTICE`](../NOTICE).)*

---

## 3. OpenGoat (`pequalnp.com` / `open-goat/pequalnp-proofs` — Article `A-395`)

OpenGoat article `A-395` (*"The posted claim that P = NP: what its Lean proves, and a 22-vertex graph its method cannot decide"*, backed by `READING.md`) identified three mathematical remarks about Polynomial Calculus over $\mathbb{F}_3$ for 3-coloring that were checked by hand or external solvers rather than machine-checked. All three remarks — plus unconditional exponential PCR size lower bounds — are now completely kernel-verified in **Lean 4.33.1** across three modules in this library:

| `READING.md` Item / Result | Mathematical Content | Verified Lean 4.33.1 Module & Key Theorems |
| :--- | :--- | :--- |
| **`§5(d)`** (`[PROVED]` / `[CONDITIONAL]`) | Degree-1 linear substitution $x_v \mapsto y_{v,1} - y_{v,2}$ over $\mathbb{F}_3$ transferring 1-variable PC refutations ($D \ge 3$) to Lauria–Nordström (2023) 0/1 PC, closing the characteristic-3 gap | [`PolynomialCalculusColoring.lean`](../LeanComplexity/PolynomialCalculusColoring.lean) (`pc1_to_pc01_transfer`, `pc1_refutation_to_pc01`, `no_fixed_degree_pc1_of_pc01_lb`) |
| **`§5` Generalized Mycielskians** (`[PROVED]`) | Non-3-colorability of generalized Mycielskians $M_r(C_{2k+1})$ via $\mathbb{Z}$-valued 4-cycle winding numbers, instantiating 11-vertex $M_2(C_5)$ and 22-vertex, 42-edge $M_3(C_7)$ (`a395Graph`) | [`PolynomialCalculusColoring.lean`](../LeanComplexity/PolynomialCalculusColoring.lean) (`generalizedMyc_not_threeColorable`, `a395Graph_not_threeColorable`, `a395Graph_edge_count`) |
| **`§5 item 4` / `§7.4`** (`[PROVED]`, `[BARRIER]`) | Razborov (1998) / Mikša–Nordström (2015, Lemma 3.15) linear reduction operator criterion for PC degree lower bounds | [`PolynomialCalculusLowerBounds.lean`](../LeanComplexity/PolynomialCalculusLowerBounds.lean) (`pc_no_refutation_of_subspace`, `pc_no_refutation_of_reduction_op`, `pc_no_refutation_of_miksa_nordstrom`) |
| **Universal Triangle-Free Degree-3 PC Barrier** (`[PROVED]`, `[BARRIER]`) | Closed-form $\mathbb{F}_3$-linear functionals proving *no* triangle-free graph of any size admits a degree-3 1-variable $\mathbb{F}_3$ PC refutation — kernel-certifying `generalizedMyc 5 2` ($M_2(C_5)$) and `a395Graph` ($M_3(C_7)$) with zero external solvers | [`PolynomialCalculusLowerBounds.lean`](../LeanComplexity/PolynomialCalculusLowerBounds.lean) (`triangleFree_no_pc1_deg3`, `grotzsch_no_pc1_deg3`, `a395Graph_no_pc1_deg3`, `generalizedMyc_no_pc1_deg3`) |
| **`§7.9`** (`[PROVED]`) | Lagrange-indicator completeness of 1-variable $\mathbb{F}_3$ PC sharpened to degree $2n$ (and hence $2n + 1$) | [`PolynomialCalculusLowerBounds.lean`](../LeanComplexity/PolynomialCalculusLowerBounds.lean) (`sum_lagrangeIndicator`, `pc1_complete_deg_two_mul`, `pc1_complete_deg_two_mul_add_one`) |
| **Unconditional Tseitin PC Degree Lower Bounds** (`[PROVED]`, `[BARRIER]`) | Grigoriev (1998) / BGIP (2001) cut-gap lower bounds over every field of $\mathrm{char}\neq 2$: expanders $\Omega(n)$, 2D torus $\Omega(\sqrt{N})$, and 3D torus $\Omega(N^{2/3})$ | [`PolynomialCalculusLowerBounds.lean`](../LeanComplexity/PolynomialCalculusLowerBounds.lean) (`tseitin_pc_degree_lb`, `tseitin_expander_linear_degree_lb`, `torus2D_tseitin_unsat_and_hard`, `torus3D_tseitin_unsat_and_hard`) |
| **Unconditional Exponential PCR Size Lower Bounds** (`[PROVED]`, `[BARRIER]`) | Impagliazzo–Pudlák–Sgall (1999) / ABRW (2002) size–degree trade-off + $0/1$-PCR $\to \pm 1$-PC transfer yielding $2^{\Omega(N^{1/3})}$ (3D torus) and $2^{\Omega(N)}$ (expanders) monomial-size lower bounds over every field of $\mathrm{char}\neq 2$ | [`PolynomialCalculusSizeDegree.lean`](../LeanComplexity/PolynomialCalculusSizeDegree.lean) (`pcr_size_degree_tradeoff`, `pcr_refutation_transfer_pmOne`, `torus3D_tseitin_pcr_unsat_and_exp_hard`, `expander_tseitin_pcr_exp_size_lb`) |
