# AGENTS.md — Project Handoff & Engineering Rules (`lean-complexity-theory`)

> Drop this file at the root of `mcmorrod-web/lean-complexity-theory` (or symlink `CLAUDE.md -> AGENTS.md`) or paste it at the start of any Claude Code / OpenAI Codex / Cursor session.

## 1. Project Snapshot (as of `v1.0.0`, 2026-12-07)

- **Standalone Library (`https://github.com/mcmorrod-web/lean-complexity-theory`)**:
  - **Release `v1.0.0`** (staged & verified `./scripts/verify.sh` 3,278/3,278 jobs, 0 warnings, standard axioms only, all 4 Wave 15 modules passed Stage-3 Judge with 0 blockers; `v0.8.0` `c94b07ab` live on `main` with `passing` CI badge): **73 Lean 4.33.1 modules** (**71 authored** + 2 Apache-2.0 base files `BitstringEncoding.lean` & `Complexity.lean`), **162,939 authored LoC**, **5,035 proved theorems/lemmas**, **52-page companion paper** (`paper/main.pdf`, fully synced to 71 authored modules).
  - **Wave 15 (`v1.0.0`) +4 Authored Modules (+8,594 LoC, +363 theorems — 100% Woeginger Archive Coverage + OpenGoat `A-395`)**:
    - `TardosMonotoneGap.lean` (1,508 LoC, 78 theorems — Tardos 1988 exponential monotone-vs-general circuit gap atop `MonotoneCircuitClique.lean`, Lovász $\vartheta$ sandwich `ω ≤ θ̄ ≤ χ`, product bound `n ≤ ϑ · θ̄`, exact 3D umbrella `θ̄(C₅) = √5` with `2 < √5 < 3`, and `2 ^ Ω(n ^ (1/8))` monotone lower bound for all clique-vs-coloring separators).
    - `TSPExtendedFormulation.lean` (2,296 LoC, 111 theorems — FMPTW 2012 §5 concrete `ATSP(K_N)` & symmetric `TSP(K_{3N})` extended-formulation lower bounds `3^n ≤ 2^n * xc` over *all* Hamiltonian cycles of $K_N$ / $K_{3N}$ via Karp-buffer rails $N = 55n^2 - 42n + 3$ & 3-vertex undirected expansion $3N = 165n^2 - 126n + 9$, plus `n = 0, 1, 2` witnesses).
    - `CliqueHeuristicCounterexamples.lean` (2,777 LoC, 87 theorems — parametric unbounded-gap counterexample families over arbitrary tie-breaking for max-degree Clique, min-degree/core-peeling Clique $K_{k,k} \sqcup K_k$, min-degree MIS, connected $t$-swap local-search Clique, Chvátal–Johnson harmonic greedy Vertex Cover, plus algebraic non-Hamiltonicity of the 3-regular girth-5 2-factor hypohamiltonian Petersen graph).
    - `PolynomialCalculusColoring.lean` (2,013 LoC, 87 theorems — $\mathbb{F}_3$ Polynomial Calculus for 3-coloring: soundness, exact degree-3 $K_4$ refutation, Hajós join degree accounting + 7-vertex Moser spindle, kernel-checked OpenGoat `A-395 §5(d)` degree-1 transfer $x_v \mapsto y_{v,1} - y_{v,2}$ to Lauria–Nordström 2023 0/1 PC closing the char-3 gap, and generalized Mycielskian non-3-colorability with the exact 22-vertex, 42-edge `generalizedMyc 7 3` witness).
  - **Wave 14 (`v0.9.0`) +4 Authored Modules (+9,721 LoC, +349 theorems)**: `GoldwasserSipser.lean` (2,145 LoC), `WeisfeilerLemanCFI.lean` (2,335 LoC), `SchaeferDichotomy.lean` (3,469 LoC), `FineGrainedComplexity.lean` (1,772 LoC).
  - **Wave 13 (`v0.8.0`) +3 Authored Modules (+12,871 LoC, +357 theorems)**: `YaoOWFAmplification.lean` (7,441 LoC), `AMPerfectCompleteness.lean` (4,943 LoC), `KahnPermanentPolarization.lean` (487 LoC).
  - **Wave 12 (`v0.7.0`) +4 Authored Modules (+4,706 LoC)**: `SliceFunctions.lean`, `ThresholdCircuitLowerBounds.lean`, `ExactExponentialAlgorithms.lean`, `RelaxationGaps.lean`.
  - **Wave 11 (`v0.6.0`) +6 Authored Modules**: `QuantumQueryLowerBounds.lean`, `StableSetExtendedFormulation.lean`, `XorSatClustering.lean`, `LocalConsistency.lean`, `PudlakProofSystemOptimal.lean`, `SquareRootSumReduction.lean`.
  - Also covers the complete **4-Barrier Tetrad** (Relativization, Natural Proofs, All-Finite-Field $\mathbb{F}_{p^e}$ Algebrization, CHOPRS Locality + Magnification), Concrete Cook–Levin (`SAT`/`3-SAT`), Concrete `PH`/Sipser–Gács–Lautemann/Karp–Lipton, Valiant's `#P`-complete Permanent, Concrete Time & Space Hierarchies (`P ⊊ EXP`, `L ⊊ PSPACE ⊊ EXPSPACE`), Fagin's Theorem (`NP = ∃SO`), Full Smolensky (`PARITY ∉ AC⁰[p]`), Shamir (`IP = PSPACE`), Toda (`PH ⊆ P^{#P[1]}`), PCP/Dinur, Williams `Circuit-SAT → NEXP ⊈ P/poly`, Impagliazzo–Wigderson (`E` hardness `→ BPP = P`), Hartmanis–Hopcroft/Ladner/Mahaney, Kannan & Asymmetric LP, Håstad depth-$d$ `AC⁰ ⊊ NC¹`, Razborov `CLIQUE`, Valiant `VP`/`VNP` + Baur–Strassen, and more.
- **DeepMind (`google-deepmind/formal-conjectures`)**:
  - **24 `@bocowgill`-approved PRs** (`19` original `#8807`–`#9026` + **5 newly approved** `#9217`, `#9218`, `#9219`, `#9220`, `#9222`) — keep untouched!
  - **PR `#9221`**: 2-line Klivans–van Melkebeek Table 1 docstring fix scripted in `fix_fc_pr9221.sh`.
  - **10 earlier staged conjecture PRs** remain on the shelf — dedupe against `@henrykmichalewski` `#5421`–`#5430` before pushing (`LogRank`, `AaronsonAmbainis`, `BermanHartmanis` are duplicate-free).
- **LeftToSolve (`lefttosolve2/open-math-agents` & `lefttosolve.com`)**:
  - **Merged**: `#167253` (`ComplexityTheory.P_ne_NP.R5` + `H1` + `H2`, 3 files).
  - **Wave 10 (`#185134`)**: 11 open uncontested files.
  - **Wave 11 (`#187636`, 16 files, 603 pts)**: **LIVE RECEIPTED** (`#32513`–`#32528`, `0` competing PRs).
  - **Wave 12**: **LIVE RECEIPTED** — `proofs/ComplexityTheory.NP_ne_coNP.R1.H2.R1.H1.lean` (4,479 LoC, receipt `#46807`, `0` competing PRs).
  - **Wave 13 Clean 5**: `oma_wave13_CLEAN5_submit.tar.xz` (5/5 uncontested).
  - **Wave 15**: **4/4 `verdict: accepted`**, `0` competing PRs (`P_ne_NP.R6.H1`, `P_ne_NP.R6.H2.R1`+`H1`, `DisjointNPPairs...R2.H1.R1.H2`), packaged in `.zip`, `.tar.xz`, and `submit_wave15_all_in_one.py`.
  - **Wave 16**: Cook–Reckhow `NP_ne_coNP.R2`+`H1` (`util=100`) and Schaefer `NAE-3SAT ≤_p 3-SAT` `P_ne_NP.R1.H2.R2.H2.R1`+`H1` (`util=100`).
- **arXiv**: On hold pending endorsement (`cs.CC` draft `8466561`; `cs.LO` primary + `cs.CC` cross-list is an alternative). Companion paper `paper/main.pdf` (52 pages) is synced to `v1.0.0`.

---

## 2. Hard Invariants (NEVER Violate)

1. **Strict Epistemic Hygiene**: Label results `[PROVED]`, `[CONDITIONAL]`, `[OPEN]`, or `[BARRIER]`. Every proved theorem is classical or previously published; **never claim progress on `P ≠ NP`**.
2. **Do NOT Touch Sacred Open PRs**:
   - **NEVER** push to or close the **19 `@bocowgill`-approved** DeepMind PRs (`#8807`, `#8915`, `#8942`, `#8944`–`#8946`, `#8957`–`#8961`, `#8968`, `#8970`, `#8987`, `#8989`, `#8990`–`#8991`, `#9024`, `#9026`).
   - **NEVER** push to LeftToSolve `#185134` or `#187636` while they sit in the merge queue.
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
5. **macOS `zsh` & Bash 3.2 Compatibility**: No `#` comments in pasted `zsh` blocks, no `!` in double quotes, no backticks inside double-quoted Bash strings (use single quotes or `--body-file`/`--notes-file`), no `\0` inside Python 3.9 f-string `{...}`, brace `${VAR}` before colons, and use `sed -n '1p'` instead of `head -n 1` when piping from BSD `tar` under `set -o pipefail`.

---

## 3. Token-Efficient Next Workstreams (Pick ONE per Session)

1. **LeftToSolve Submission & Monitoring**:
   - Submit Wave 15 (`oma_wave15_submit.tar.xz`) via `lefttosolve.com/api/submit`, and monitor merge progress on `#185134`, `#187636`, receipt `#46807`, Wave 13 Clean 6, and Wave 15.
2. **DeepMind `formal-conjectures` Review Queue**:
   - Monitor `@bocowgill` merges on the 19 approved PRs + 6 updated Wave 10 PRs (`#9217`–`#9222`).
   - Push the deduped shelf conjectures (`LogRank`, `AaronsonAmbainis`, `BermanHartmanis`, etc.) in batches of 3–5 once the queue clears.
3. **`lean-complexity-theory` Wave 15 (67 → 70+ Authored Modules, `v1.0.0`)**:
   - High-impact self-contained next modules toward `v1.0.0`:
     - `TardosMonotoneGap.lean`: Tardos (1988) exponential gap between monotone and general circuits (Lovász $\vartheta$ / matching / Razborov contrast).
     - `NondeterministicTimeHierarchy.lean`: Concrete Cook (1973) / Seiferas–Fischer–Meyer / Žák concrete `FinTM2` nondeterministic time hierarchy (`NTIME(n^k) ⊊ NTIME(n^{k+1})`).
     - `CommunicationRandomized.lean`: Randomized communication complexity (`R(EQ) = O(log n)` via fingerprinting vs. `D(EQ) = n + 1` and `R(DISJ) = Ω(n)` / Razborov–Kalyanasundaram–Schnitger).
     - `ApproximationHardness.lean`: PCP-to-MAX-3SAT (`7/8 + ε`), Clique, Set Cover, and Vertex Cover inapproximability reductions atop `PCPTheorem.lean`.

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
