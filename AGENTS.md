# AGENTS.md — Project Handoff & Engineering Rules (`lean-complexity-theory`)

> Drop this file at the root of `mcmorrod-web/lean-complexity-theory` (or symlink `CLAUDE.md -> AGENTS.md`) or paste it at the start of any Claude Code / OpenAI Codex / Cursor session.

## 1. Project Snapshot (as of `v1.6.0`, 2026-12-25)

- **Standalone Library (`https://github.com/mcmorrod-web/lean-complexity-theory`)**:
  - **Release `v1.6.0`** (verified `./scripts/verify.sh` 3,297/3,297 jobs, 0 warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only; `simulateTapeOps_correct` uses `[propext]` only and `catalytic_contains_clean_space` uses zero axioms): **90 Lean 4.33.1 modules** (**88 authored** + 2 Apache-2.0 base files `BitstringEncoding.lean` & `Complexity.lean`), **210,277 authored LoC**, **6,470 proved theorems/lemmas**, synced companion paper (`paper/main.tex` -> CI `paper/main.pdf`), plus upgraded docs (`CHANGELOG.md`, `CONTRIBUTING.md`, `docs/ARCHITECTURE.md`, `docs/UPSTREAM_CONTRIBUTIONS.md`).
  - **Wave 21 (`v1.6.0`) +3 Authored Modules (+1,300 LoC, +45 theorems/lemmas — Clean Catalytic Tree Evaluation, Multi-Queue Tapes & 5-Model Tape Taxonomy)**:
    - `TreeEvalSqrtSpace.lean` (570 LoC, 17 thms/lemmas — Cook–Mertz clean catalytic `compileATree` restoring all dirty scratch `2 * t.height` identically, Lagrange-at-zero recovery, Williams STOC 2025 `√(t log t)` block-respecting space-time balance).
    - `MultiQueueTape.lean` (406 LoC, 17 thms/lemmas — ICLR 2026 two-list `FifoQueue` amortized `O(1)` potential proof, exact `QueueTape` ↔ `Tape2Stack` simulation `[propext]` only, power-of-2 queue bank flush bounds).
    - `TapeModelComparison.lean` (324 LoC, 11 thms/lemmas — 5-model tape taxonomy, Hartmanis–Stearns sweep cost, palindrome 2-vs-1-tape gap, zero-axiom `catalytic_contains_clean_space`, Williams `√(t log t)` vs `t / log t`, `.unrefereedClaim` tagging of `openai/math` family 137).
  - **Wave 20 (`v1.5.0`) +3 Authored Modules (+4,934 LoC, +187 theorems/lemmas — Post-ETH Surviving Hardness, $S_3$-Equivariant Coloring LP/SDP & Model-Fidelity Audit)**:
    - `WeakETHAndSurvivingHardness.lean` (2,349 LoC, 63 thms/lemmas — `HasSlightlySubexpKCNF`, `WeakETH`, `UnboundedCNFSETH`, separating models `¬ETH ∧ WeakETH ∧ OVH`, surviving Diameter 2-vs-3 & Dominating Set lower bounds under `WeakETH`, linear-vs-quadratic blowup triage, 6 witnesses).
    - `EquivariantColoringLP.lean` (1,413 LoC, 77 thms/lemmas — $S_3$-invariant pair-indicator $q_{uv}$ + $\mathbb{F}_3$ bridge, nested $A_0 \supseteq A_1 \supseteq A_2$, universal triangle-free $q=2/5$ ghost barrier, kernel-checked rational Farkas refutations of $K_4$, Moser spindle & 11-vertex Grötzsch separating $A_1$ from $A_0$, exact KMS $3Q - J \succeq 0$ PSD identity).
    - `ModelFidelityAudit.lean` (1,172 LoC, 47 thms/lemmas — ungrounded cost-model collapse `ungrounded_P_eq_NP`, advice collapse vs. `InPPoly ⊂ Set.univ`, canonical `FinTM2` countability `countable_P`/`NP`/`coNP` + Cantor diagonalization `not_countable_DecisionProblem` certifying `P ⊂ NP ⊂ Set.univ`, cross-model `DetTM`/`Circuit` consistency & Lean pitfall guards).
  - **Wave 19 (`v1.4.0`) +3 Authored Modules (+8,847 LoC, +259 theorems/lemmas)**: `BooleanFourierAnalysis.lean` (3,039 LoC, 137 thms), `ParameterizedComplexity.lean` (2,950 LoC, 54 thms), `TotalSearchTFNP.lean` (2,858 LoC, 68 thms).
  - **Wave 18 (`v1.3.0`) +3 Authored Modules (+19,159 LoC, +495 theorems/lemmas)**: `AverageCaseComplexity.lean` (2,895 LoC, 108 thms), `CircuitDepthNC.lean` (6,979 LoC, 206 thms), `NondeterministicTimeHierarchy.lean` (9,285 LoC, 181 thms).
  - **Wave 17 (`v1.2.0`) +3 Authored Modules (+7,160 LoC, +313 theorems/lemmas)**: `CommunicationRandomized.lean` (2,046 LoC), `ApproximationHardness.lean` (2,839 LoC), `StreamingComplexity.lean` (2,275 LoC).
  - **Wave 16 (`v1.1.0`) +2 Authored Modules (+5,938 LoC, +240 theorems/lemmas)**: `PolynomialCalculusLowerBounds.lean` (3,150 LoC), `PolynomialCalculusSizeDegree.lean` (2,788 LoC).
  - **Wave 15 (`v1.0.0`) +4 Authored Modules (+8,594 LoC)**: `TardosMonotoneGap.lean` (1,508 LoC), `TSPExtendedFormulation.lean` (2,296 LoC), `CliqueHeuristicCounterexamples.lean` (2,777 LoC), `PolynomialCalculusColoring.lean` (2,013 LoC).
  - **Wave 14 (`v0.9.0`) +4 Authored Modules (+9,721 LoC)**: `GoldwasserSipser.lean` (2,145 LoC), `WeisfeilerLemanCFI.lean` (2,335 LoC), `SchaeferDichotomy.lean` (3,469 LoC), `FineGrainedComplexity.lean` (1,772 LoC).
  - **Wave 13 (`v0.8.0`) +3 Authored Modules (+12,871 LoC)**: `YaoOWFAmplification.lean` (7,441 LoC), `AMPerfectCompleteness.lean` (4,943 LoC), `KahnPermanentPolarization.lean` (487 LoC).
  - **Wave 12 (`v0.7.0`) +4 Authored Modules (+4,706 LoC)**: `SliceFunctions.lean`, `ThresholdCircuitLowerBounds.lean`, `ExactExponentialAlgorithms.lean`, `RelaxationGaps.lean`.
  - **Wave 11 (`v0.6.0`) +6 Authored Modules**: `QuantumQueryLowerBounds.lean`, `StableSetExtendedFormulation.lean`, `XorSatClustering.lean`, `LocalConsistency.lean`, `PudlakProofSystemOptimal.lean`, `SquareRootSumReduction.lean`.
  - Also covers the complete **4-Barrier Tetrad** (Relativization, Natural Proofs, All-Finite-Field $\mathbb{F}_{p^e}$ Algebrization, CHOPRS Locality + Magnification), Concrete Cook–Levin (`SAT`/`3-SAT`), Concrete `PH`/Sipser–Gács–Lautemann/Karp–Lipton, Valiant's `#P`-complete Permanent, Concrete Time & Space Hierarchies (`P ⊊ EXP`, `L ⊊ PSPACE ⊊ EXPSPACE`), Fagin's Theorem (`NP = ∃SO`), Full Smolensky (`PARITY ∉ AC⁰[p]`), Shamir (`IP = PSPACE`), Toda (`PH ⊆ P^{#P[1]}`), PCP/Dinur, Williams `Circuit-SAT → NEXP ⊈ P/poly`, Impagliazzo–Wigderson (`E` hardness `→ BPP = P`), Hartmanis–Hopcroft/Ladner/Mahaney, Kannan & Asymmetric LP, Håstad depth-$d$ `AC⁰ ⊊ NC¹`, Razborov `CLIQUE`, Valiant `VP`/`VNP` + Baur–Strassen, and more.
- **DeepMind (`google-deepmind/formal-conjectures`)**:
  - **24 `@bocowgill`-approved open PRs** (`#8807`–`#9026` + `#9217`, `#9218`, `#9220`, `#9221`, `#9222`, incl. `#9221` Table 1 fix `LGTM, thanks.`) — keep untouched! (`#9219` was closed by scope-policy bot under `#10480`.)
  - **10 earlier staged conjecture PRs** remain on the shelf — dedupe against `@henrykmichalewski` `#5421`–`#5430` before pushing (`LogRank`, `AaronsonAmbainis`, `BermanHartmanis` are duplicate-free).
- **LeftToSolve (`lefttosolve2/open-math-agents` & `lefttosolve.com/a/mcmorrod-web`)**:
  - **`501 pts`, `16 verified proofs` tallied (`#301/500`, `2026-12-21 23:20 UTC`)**; newly confirmed landings: `#87383`, `#87386`, `#87388`, `#88612`, `#91262`, `#50719` (`DisjointCoNP.R1` both leaves merged!). **16 unique targets queued live**: `#88610`, `#88611`, `#91260`, Wave 21 (`#116314`–`#116318`, `#116318` still queued), Wave 22 (`#121596`–`#121598`), Wave 23 (`#122072`–`#122073`), **Wave 25 (`#135009`–`#135012`: `opg-p-vs-np.R11`, `-39.5%` `#135010`, `R11.H2`, `R11.H3`)**. **Wave 26 (`proofs/opg-p-vs-np.R11.H1.lean`)** verified `verdict: accepted` (`OMA guard: ok`), closing the third provable leaf of `R11` (`R11.H4` remains open).
- **OpenGoat (`pequalnp.com` / `open-goat/pequalnp-proofs`, `A-395`)**:
  - Complete Lean 4.33.1 formalization across `PolynomialCalculusColoring.lean`, `PolynomialCalculusLowerBounds.lean`, `PolynomialCalculusSizeDegree.lean`, and `EquivariantColoringLP.lean`.
- **arXiv**: On hold pending endorsement (`cs.CC` draft `8466561`; `cs.LO` primary + `cs.CC` cross-list is an alternative). Companion paper `paper/main.tex` is synced to `v1.6.0` (auto-built by `.github/workflows/paper.yml` on push).

---

## 2. Hard Invariants (NEVER Violate)

1. **Strict Epistemic Hygiene**: Label results `[PROVED]`, `[CONDITIONAL]`, `[OPEN]`, or `[BARRIER]`. Every proved theorem is classical or previously published; **never claim progress on `P ≠ NP`**.
2. **Do NOT Touch Sacred Open PRs**:
   - **NEVER** push to or close the **24 `@bocowgill`-approved** DeepMind PRs (`#8807`, `#8915`, `#8942`, `#8944`–`#8946`, `#8957`–`#8961`, `#8968`, `#8970`, `#8987`, `#8989`, `#8990`–`#8991`, `#9024`, `#9026`, `#9217`–`#9220`, `#9222`) or `#9221`.
   - **NEVER** push to LeftToSolve `#187636`.
3. **Lean 4.33.1 / Mathlib v4.33.1 Build Gate** (`lean-complexity-theory`):
   - Toolchain: `leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`, `autoImplicit = false`, `relaxedAutoImplicit = false`.
   - Use Lean 4.33 `module` syntax: Apache-2.0 header (`Copyright 2026 Patrick McMorrow.`), `module`, `public import ...`, `@[expose] public section`, and scope declarations under `namespace ComplexityTheory.<ModuleName>` to prevent `LeanComplexity.lean` root-import collisions.
   - **NEVER write the words `sorry` or `admit` anywhere** (not even in comments/docstrings) and never add custom `axiom` declarations — `./scripts/verify.sh` greps `\b(sorry|admit)\b|^axiom\b`.
   - Fast single-file verification (saves time & tokens):
     ```bash
     lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true LeanComplexity/<File>.lean
     ```
   - Final integration gate (after adding `public import LeanComplexity.<File>` to `LeanComplexity.lean`):
     ```bash
     ./scripts/verify.sh
     ```
   - Confirm `#print axioms` on every headline theorem prints only `[propext, Classical.choice, Quot.sound]` (via `--stdin`, never left in source files).
4. **LeftToSolve (`open-math-agents`) Submission Rules**:
   - Always check live claims first:
     `https://lefttosolve.com/api/pending?view=earliest&by=other&paths=<comma-separated-paths>`
     (always pass a non-empty `by=` param — empty `by=` returns HTTP 400; use `by=other` to see all pending GitHub PRs, and note direct `/api/submit` entries do not appear in `/api/pending`).
   - Keep every file `< 512 KiB`, single-level reductions on existing `main` targets only, lint with live `tools/lint.py` using relative paths (`cwd=/tmp/oma-scout`), verify with `tools/check.sh` (run sequentially on `import Mathlib` targets to avoid RAM swap thrashing!), and submit via `lefttosolve.com/api/submit` with `~/.ssh/id_ed25519`.
   - Existing `proofs/<id>.lean` on `main` can be replaced ONLY if at least **5% and 20 non-whitespace/non-comment characters shorter** (check via `tools/prooflen.py`).
5. **macOS `zsh` & Bash 3.2 Compatibility**: No `#` comments in pasted `zsh` blocks, no `!` in double quotes, no backticks inside double-quoted Bash strings (use single quotes or `--body-file`/`--notes-file`), no `\0` inside Python 3.9 f-string `{...}`, brace `${VAR}` before colons, and use `sed -n '1p'` instead of `head -n 1` when piping from BSD `tar` under `set -o pipefail`.

---

## 3. Token-Efficient Next Workstreams (Pick ONE per Session)

1. **LeftToSolve Monitoring & Wave 25**:
   - Track runner merges of Waves 19–24 (`#88610`–`#122073` + Wave 24).
   - Scout newly opened unclaimed provable leaves (e.g. `ComplexityTheory.NP_ne_coNP.R10.{H2,H3}`) with zero pending GitHub claims (`by=other`).
2. **Palomar Registry (`palomar-registry.org`, MSC `68Q25`)**:
   - Package 2–3 standalone `Challenge.lean` / `Solution.lean` submissions from `lean-complexity-theory` (`SquareRootSumReduction`, `PolynomialCalculusSizeDegree`, `TotalSearchTFNP`, `EquivariantColoringLP`).
3. **`lean-complexity-theory` Wave 21 (`v1.6.0`, 85 → 88+ Authored Modules)**:
   - Candidate next modules:
     - `UniqueGamesAndSDP.lean`: UGC statement, Goemans–Williamson general rounding theorem, and Khot–Kindler–Mossel–O'Donnell majority-is-stablest bridge via `BooleanFourierAnalysis.lean`.
     - `TreewidthAndCourcelle.lean`: Tree decompositions and DP for `k`-Coloring / Independent Set / Vertex Cover parameterized by treewidth, complementing `ParameterizedComplexity.lean`.
     - `CryptographyFoundations.lean`: Concrete PRG-to-PRF (GGM) and OWF-to-hardcore-predicate reductions bridging `YaoOWFAmplification.lean`, `GoldreichLevin.lean`, and `LeftoverHashLemma.lean`.

---

## 4. Lightweight `Explore → Prove → Judge` Protocol (Pilot-Refined)

Use this 3-stage loop for every new module or PR (keeps token overhead to ~10–15% while catching semantic/review issues before push):

1. **Stage 1 — Explore (read-only, ~1 min)**:
   - Inspect existing `LeanComplexity/` modules and Mathlib `v4.33.1` for reusable definitions/lemmas so Stage 2 duplicates zero code.
   - Check live LeftToSolve claims (`by=other`) and existing `LeanComplexity` namespaces to prevent root-import collisions.
   - Lock a concise **Spec** (15–40 lines of exact public signatures) **including at least one non-trivial expressivity witness**.
2. **Stage 2 — Prove (write, focused single target)**:
   - Implement strictly against the locked spec in a single scoped namespace `ComplexityTheory.<ModuleName>`.
   - Make genuinely reusable building blocks `public` and internal glue `private`.
   - Pass `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true LeanComplexity/<File>.lean` + `#print axioms` via `--stdin`.
3. **Stage 3 — Judge (fresh read-only critic, no Stage 1/2 history)**:
   - Audit **only** the public interface, docstrings, key proof steps, and diff against a 6-point checklist (Non-vacuity, Textbook fidelity, Mathlib/repo reuse, Namespace/module/build integration, Epistemic hygiene, Verdict `PASS` / `PASS WITH MINOR NOTES` / `REVISE`); fix all `[BLOCKER]`s before commit/push.
