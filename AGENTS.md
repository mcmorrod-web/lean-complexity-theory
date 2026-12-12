# AGENTS.md — Project Handoff & Engineering Rules (`lean-complexity-theory`)

> Drop this file at the root of `mcmorrod-web/lean-complexity-theory` (or symlink `CLAUDE.md -> AGENTS.md`) or paste it at the start of any Claude Code / OpenAI Codex / Cursor session.

## 1. Project Snapshot (as of `v1.2.0`, 2026-12-12)

- **Standalone Library (`https://github.com/mcmorrod-web/lean-complexity-theory`)**:
  - **Release `v1.2.0`** (staged & verified `./scripts/verify.sh` 3,284/3,284 jobs, 0 warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only, all 3 Wave 17 modules passed Stage-3 Judge with 0 remaining blockers; `v1.1.0` `e81891ca` live on `main` with passing CI): **78 Lean 4.33.1 modules** (**76 authored** + 2 Apache-2.0 base files `BitstringEncoding.lean` & `Complexity.lean`), **176,037 authored LoC**, **5,484 proved theorems/lemmas**, synced companion paper (`paper/main.pdf`), plus upgraded docs (`CHANGELOG.md`, `CONTRIBUTING.md`, `docs/ARCHITECTURE.md`, `docs/UPSTREAM_CONTRIBUTIONS.md`).
  - **Wave 17 (`v1.2.0`) +3 Authored Modules (+7,160 LoC, +313 theorems/lemmas — Randomized Communication, Approximation Hardness & Streaming Complexity)**:
    - `CommunicationRandomized.lean` (2,046 LoC, 107 theorems/lemmas — public/private-coin protocols, one-sided amplification, $O(1)$ public-coin inner-product & $O(\log n)$ private-coin polynomial fingerprinting over $\mathbb{F}_p$ vs. $D(\mathrm{EQ}_n) = n + 1$, Newman's Theorem 1991, Yao's minimax & discrepancy method, Lindsey's lemma, and unconditional $\Omega(n)$ randomized lower bound for $\mathrm{IP}_n$, with 9 finite-$n$ witnesses).
    - `ApproximationHardness.lean` (2,839 LoC, 104 theorems/lemmas — gap optimization framework atop `PCPTheorem.lean`, MAX-3SAT $7/8$ & MAX-3LIN $1/2$ upper bounds, Håstad 2001 `3-LIN → 3-SAT` exact $7/8$ gap reduction, FGLSS 1996 Clique reduction & lexicographic-product gap amplification, Gallai duality + 3-SAT → IS/VC reductions + maximal-matching Vertex Cover 2-approximation, MAX-CUT $1/2$, and General TSP $\alpha$-inapproximability with nonnegative symmetric `GeneralTSPInst` & constructive non-vacuity witness).
    - `StreamingComplexity.lean` (2,275 LoC, 102 theorems/lemmas — multi-pass deterministic streaming-to-communication reduction yielding $\Omega(n/p)$ for `EQ`/`DISJ` + tight 1-pass XOR upper bound, exact 1-pass $\Omega(n)$ lower bounds for $F_0$ and bounded-length $F_\infty$/$F_2$ with constructive finite-state witnesses, Alon–Matias–Szegedy 1999 Tug-of-War $F_2$ sketch with exact variance $2(F_2^2 - F_4) \le 2 F_2^2$ & Chebyshev concentration, Boyer–Moore majority, Misra–Gries heavy hitters, and Vitter 1985 reservoir sampling).
  - **Wave 16 (`v1.1.0`) +2 Authored Modules (+5,938 LoC, +240 theorems/lemmas)**: `PolynomialCalculusLowerBounds.lean` (3,150 LoC), `PolynomialCalculusSizeDegree.lean` (2,788 LoC).
  - **Wave 15 (`v1.0.0`) +4 Authored Modules (+8,594 LoC)**: `TardosMonotoneGap.lean` (1,508 LoC), `TSPExtendedFormulation.lean` (2,296 LoC), `CliqueHeuristicCounterexamples.lean` (2,777 LoC), `PolynomialCalculusColoring.lean` (2,013 LoC).
  - **Wave 14 (`v0.9.0`) +4 Authored Modules (+9,721 LoC)**: `GoldwasserSipser.lean` (2,145 LoC), `WeisfeilerLemanCFI.lean` (2,335 LoC), `SchaeferDichotomy.lean` (3,469 LoC), `FineGrainedComplexity.lean` (1,772 LoC).
  - **Wave 13 (`v0.8.0`) +3 Authored Modules (+12,871 LoC)**: `YaoOWFAmplification.lean` (7,441 LoC), `AMPerfectCompleteness.lean` (4,943 LoC), `KahnPermanentPolarization.lean` (487 LoC).
  - **Wave 12 (`v0.7.0`) +4 Authored Modules (+4,706 LoC)**: `SliceFunctions.lean`, `ThresholdCircuitLowerBounds.lean`, `ExactExponentialAlgorithms.lean`, `RelaxationGaps.lean`.
  - **Wave 11 (`v0.6.0`) +6 Authored Modules**: `QuantumQueryLowerBounds.lean`, `StableSetExtendedFormulation.lean`, `XorSatClustering.lean`, `LocalConsistency.lean`, `PudlakProofSystemOptimal.lean`, `SquareRootSumReduction.lean`.
  - Also covers the complete **4-Barrier Tetrad** (Relativization, Natural Proofs, All-Finite-Field $\mathbb{F}_{p^e}$ Algebrization, CHOPRS Locality + Magnification), Concrete Cook–Levin (`SAT`/`3-SAT`), Concrete `PH`/Sipser–Gács–Lautemann/Karp–Lipton, Valiant's `#P`-complete Permanent, Concrete Time & Space Hierarchies (`P ⊊ EXP`, `L ⊊ PSPACE ⊊ EXPSPACE`), Fagin's Theorem (`NP = ∃SO`), Full Smolensky (`PARITY ∉ AC⁰[p]`), Shamir (`IP = PSPACE`), Toda (`PH ⊆ P^{#P[1]}`), PCP/Dinur, Williams `Circuit-SAT → NEXP ⊈ P/poly`, Impagliazzo–Wigderson (`E` hardness `→ BPP = P`), Hartmanis–Hopcroft/Ladner/Mahaney, Kannan & Asymmetric LP, Håstad depth-$d$ `AC⁰ ⊊ NC¹`, Razborov `CLIQUE`, Valiant `VP`/`VNP` + Baur–Strassen, and more.
- **DeepMind (`google-deepmind/formal-conjectures`)**:
  - **24 `@bocowgill`-approved PRs** (`#8807`–`#9026` + `#9217`, `#9218`, `#9219`, `#9220`, `#9222`) + **`#9221`** (KvM Table 1 fix live on branch, awaiting re-review) — keep untouched!
  - **10 earlier staged conjecture PRs** remain on the shelf — dedupe against `@henrykmichalewski` `#5421`–`#5430` before pushing (`LogRank`, `AaronsonAmbainis`, `BermanHartmanis` are duplicate-free).
- **LeftToSolve (`lefttosolve2/open-math-agents` & `lefttosolve.com/a/mcmorrod-web`)**:
  - **53 total verified contributions**: **39 merged on `origin/main`** (`#167253`, Unlanded 14, Wave 11, Wave 15, Wave 16, Wave 17 `P_eq_BPP`) + **14 queued live** (`#50719` FGMSZ `AM` perfect completeness, Wave 18 `#87381`–`#87388` including 80.9%-shorter `P_eq_BPP.R4.H1`, and Wave 19 `#88609`–`#88613` including 24.34%-shorter `P_eq_BPP.R2.H3`, Karp 3-Coloring→NAE-3SAT, streaming compilation, `DisjointNP R2.H1.R1` closure, and IW97 split).
- **OpenGoat (`pequalnp.com` / `open-goat/pequalnp-proofs`, `A-395`)**:
  - Complete Lean 4.33.1 formalization across `PolynomialCalculusColoring.lean`, `PolynomialCalculusLowerBounds.lean`, and `PolynomialCalculusSizeDegree.lean`.
- **arXiv**: On hold pending endorsement (`cs.CC` draft `8466561`; `cs.LO` primary + `cs.CC` cross-list is an alternative). Companion paper `paper/main.pdf` is synced to `v1.2.0`.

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

1. **LeftToSolve Monitoring & Wave 20**:
   - Track runner merges of `#50719`, Wave 18 (`#87381`–`#87388`), and Wave 19 (`#88609`–`#88613`).
   - Target newly opened leaves under our IW97 split (`P_eq_BPP.R1.H1.R1.H2.R2.H2.R1.H2.R1.{H1,H2}`) or remaining uncontested `DisjointCoNP.R1.H1` / `P_ne_NP` leaves.
2. **DeepMind `formal-conjectures` Review Queue**:
   - Monitor merges on the 24 approved PRs + re-review of `#9221`.
   - Push the 3 duplicate-free shelf conjectures (`LogRank`, `AaronsonAmbainis`, `BermanHartmanis`) once the queue clears.
3. **`lean-complexity-theory` Wave 18 (`v1.3.0`, 76 → 79+ Authored Modules)**:
   - High-impact next modules:
     - `AverageCaseComplexity.lean`: Levin's `DistNP` / `AvgP` completeness + Impagliazzo's Five Worlds formal hierarchy.
     - `CircuitDepthNC.lean`: Spira (1971) / Brent formula balancing, `NC^k` / `AC^k` / `TC^k` hierarchy, carry-lookahead addition in `AC^0`.
     - `NondeterministicTimeHierarchy.lean`: Concrete Cook (1973) / Seiferas–Fischer–Meyer / Žák concrete `FinTM2` nondeterministic time hierarchy (`NTIME(n^k) ⊊ NTIME(n^{k+1})`).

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
