# AGENTS.md — Project Handoff & Engineering Rules (`lean-complexity-theory`)

> Drop this file at the root of `mcmorrod-web/lean-complexity-theory` (or symlink `CLAUDE.md -> AGENTS.md`) or paste it at the start of any Claude Code / OpenAI Codex / Cursor session.

## 1. Project Snapshot (as of `v0.6.0`, 2026-12-05)

- **Standalone Library (`https://github.com/mcmorrod-web/lean-complexity-theory`)**:
  - **Release `v0.6.0`** (staged & verified `./scripts/verify.sh` 3,255/3,255 jobs, 0 warnings, standard axioms only): **58 Lean 4.33.1 modules** (**56 authored** + 2 Apache-2.0 base files `BitstringEncoding.lean` & `Complexity.lean`), **127,047 authored LoC**, **3,656 proved theorems/lemmas**, **46-page companion paper** (`paper/main.pdf`, 0 LaTeX warnings).
  - **Wave 11 (`v0.6.0`) +6 Authored Modules**: `QuantumQueryLowerBounds.lean` (517 LoC, BBCMW polynomial method + Deutsch witness), `StableSetExtendedFormulation.lean` (539 LoC, FMPTW concrete $2n^2$-vertex stable-set polytope barrier), `XorSatClustering.lean` (744 LoC, $\mathbb{F}_2$ Gaussian elimination + Hadamard 3-XOR clustering counterexample to Deolalikar), `LocalConsistency.lean` (503 LoC, Atserias–Dalmau $k$-consistency ↔ Resolution width + $K_4$ Tseitin barrier), `PudlakProofSystemOptimal.lean` (663 LoC, external proof for `formal-conjectures` `#9218`), and `SquareRootSumReduction.lean` (1,851 LoC, external proof for `formal-conjectures` `#9219`).
  - Also covers the complete **4-Barrier Tetrad** (Relativization, Natural Proofs, All-Finite-Field $\mathbb{F}_{p^e}$ Algebrization, CHOPRS Locality + Magnification), Concrete Cook–Levin (`SAT`/`3-SAT`), Concrete `PH`/Sipser–Gács–Lautemann/Karp–Lipton, Valiant's `#P`-complete Permanent, Concrete Time & Space Hierarchies (`P ⊊ EXP`, `L ⊊ PSPACE ⊊ EXPSPACE`), Fagin's Theorem (`NP = ∃SO`), Full Smolensky (`PARITY ∉ AC⁰[p]`), Shamir (`IP = PSPACE`), Toda (`PH ⊆ P^{#P[1]}`), PCP/Dinur, Williams `Circuit-SAT → NEXP ⊈ P/poly`, Impagliazzo–Wigderson (`E` hardness `→ BPP = P`), Hartmanis–Hopcroft/Ladner/Mahaney, Kannan & Asymmetric LP, Håstad depth-$d$ `AC⁰ ⊊ NC¹`, Razborov `CLIQUE`, Valiant `VP`/`VNP` + Baur–Strassen, and more.
- **DeepMind (`google-deepmind/formal-conjectures`)**:
  - **19 `@bocowgill`-approved PRs** (`#8807`–`#9026`) — keep untouched.
  - **6 Wave 10 PRs (`#9217`–`#9222`)**: `@bocowgill` reviewed all 6 on 2026-12-04 and requested keeping all 6 (`#9217`–`#9219` as pinned `formal_proof` links to `lean-complexity-theory@v0.6.0`; `#9220`–`#9222` with source/metadata alignment). All 6 updated, verified under `lake --wfail build`, and packaged in `fc_wave10_all6_reviews_bundle.tar.xz` (which also politely withdraws the 4 standalone `ForMathlib` PRs `#8969`, `#8992`, `#9023`, `#9027` with links to `lean-complexity-theory`).
  - **10 earlier staged conjecture PRs** remain on the shelf — dedupe against `@henrykmichalewski` `#5421`–`#5430` before pushing (`LogRank`, `AaronsonAmbainis`, `BermanHartmanis` are duplicate-free).
- **LeftToSolve (`lefttosolve2/open-math-agents` & `lefttosolve.com`)**:
  - **Merged**: `#167253` (`ComplexityTheory.P_ne_NP.R5` + `H1` + `H2`, 3 files).
  - **Wave 11 (`#187636`, 16 files, 603 pts, `0/16` competing claims)**: **LIVE RECEIPTED** via `lefttosolve.com/api/submit` (`submission a4242388768281378308aff5`, receipts `#32513`–`#32528`, `0 rejected`). SSH key is live on `github.com/mcmorrod-web.keys`.
  - **Wave 10 (`#185134`, 18 files)**: 4 files landed on `main` via other authors; remaining **14 open files** packaged in `oma_wave10_unclaimed_submit.tar.xz` for direct site submission.
- **arXiv**: On hold pending endorsement (`cs.CC` draft `8466561`; `cs.LO` primary + `cs.CC` cross-list is an alternative).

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
     (pass `by=other` so your own PRs aren't hidden).
   - Keep every file `< 512 KiB`, single-level reductions on existing `main` targets only, lint with live `tools/lint.py` (include `data/extra.json` + `data/extra2.json` for `wpc-*`/`opg-*`), shallow clone with `--depth=1 --single-branch --branch main` (never `--filter=blob:none`), explicit `git add -- <files>` (never `*.lean` glob over 30k+ `proofs/`), and retry `git push` / `POST /pulls` on transient `commit_refs_rules` / HTTP 502 (or submit via `lefttosolve.com/api/submit` once an SSH key is on GitHub).
5. **macOS `zsh` & Bash 3.2 Compatibility**: No `!` in double quotes, no backticks inside double-quoted Bash strings (use single quotes or `--body-file`), brace `${VAR}` before colons, and use `sed -n '1p'` instead of `head -n 1` when piping from BSD `tar` under `set -o pipefail`.

---

## 3. Token-Efficient Next Workstreams (Pick ONE per Session)

1. **LeftToSolve Maintenance & Next Targets**:
   - Monitor `#185134` and `#187636` in the merge queue; add `~/.ssh/id_ed25519.pub` to GitHub for direct `lefttosolve.com/api/submit` submissions on future waves.
   - Pick 1–2 untouched (`0` claims) complexity/automata/algorithms problems per session.
2. **DeepMind `formal-conjectures` Review Queue**:
   - Check for `@bocowgill` final approvals on `#8943`, `#8969`, `#8992`, `#9023`, `#9027` (19 → 24/24).
   - Once the 24 open PRs merge, run `bash push_wave10_fc_prs.sh --tier1` (3 direct proofs) first, then `--tier2` (3 open conjectures), then the 10 earlier staged conjectures in batches of 3–5.
3. **`lean-complexity-theory` Wave 11 (51 → 55+ Authored Modules, next release `v0.6.0`)**:
   - Good self-contained next modules (1 per session, building on local Module 51 `QuantumQueryLowerBounds.lean`):
     - `GoldwasserSipser.lean`: Private-to-public coins (`IP[k] ⊆ AM[k+2]`, `AM[2] = AM`, Babai's `AM`/`MA` hierarchy).
     - `SchaeferDichotomy.lean`: Schaefer's (1978) CSP dichotomy theorem (`P` vs. `NP`-complete for Boolean CSPs).
     - `FineGrainedComplexity.lean`: Sparsification Lemma & `SETH → Orthogonal Vectors` / quadratic lower bounds.
     - `ParallelRepetition.lean`: Raz's / Holenstein's parallel repetition theorem for 2-prover games.
   - After adding modules, run `./scripts/verify.sh`, update `README.md`, `CITATION.cff`, and `paper/main.tex` → `paper/main.pdf`, and publish the next GitHub release.

---

## 4. Lightweight `Explore → Prove → Judge` Protocol (Pilot-Refined)

Use this 3-stage loop for every new module or PR (keeps token overhead to ~10–15% while catching semantic/review issues before push):

1. **Stage 1 — Explore (read-only, ~1 min)**:
   - Inspect existing `LeanComplexity/` modules and Mathlib `v4.33.1` for reusable definitions/lemmas (e.g., `PolynomialMethod`, `descPochhammer`, `schwartz_zippel_totalDegree`) so Stage 2 duplicates zero code.
   - Check live LeftToSolve claims (`by=other`) and existing `LeanComplexity` namespaces to prevent root-import collisions.
   - Lock a concise **Spec** (15–40 lines of exact public signatures) **including at least one non-trivial expressivity witness** (e.g., Deutsch's 1-query algorithm for `QuantumQueryAlg`, not just a trivial constant-0 witness).
2. **Stage 2 — Prove (write, focused single target)**:
   - Implement strictly against the locked spec in a single scoped namespace `ComplexityTheory.<ModuleName>`.
   - Make genuinely reusable building blocks (e.g., Minsky–Papert `symPoly`) `public` and internal glue `private`.
   - Pass `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true LeanComplexity/<File>.lean` + `#print axioms` via `--stdin`.
3. **Stage 3 — Judge (fresh read-only critic, no Stage 1/2 history)**:
   - Audit **only** the public interface, docstrings, key proof steps, and diff against a 6-point checklist:
     1. **Non-vacuity & expressivity**: Test a concrete non-trivial witness + edge cases (`0`, empty types, boundary `ε`).
     2. **Textbook fidelity**: Confirm the Lean model matches the classical statement (concrete vs. abstract, all finite fields vs. prime fields, exact vs. bounded-error).
     3. **Mathlib / repo reuse**: Flag any unnecessary re-formalization of existing Mathlib lemmas.
     4. **Namespace, module & build integration**: Scoped namespace, zero `sorry`/`admit`/`axiom` strings, wired into `LeanComplexity.lean` (`./scripts/verify.sh`).
     5. **Epistemic hygiene**: Docstrings match exact proved scope with zero overclaiming.
     6. **Verdict**: Output `PASS`, `PASS WITH MINOR NOTES`, or `REVISE` with explicit `[BLOCKER]` vs `[SUGGESTION]` line numbers; fix all `[BLOCKER]`s before commit/push.

