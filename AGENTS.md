# AGENTS.md — Project Handoff & Engineering Rules (`lean-complexity-theory`)

> Drop this file at the root of `mcmorrod-web/lean-complexity-theory` (or symlink `CLAUDE.md -> AGENTS.md`) or paste it at the start of any Claude Code / OpenAI Codex / Cursor session.

## 1. Project Snapshot (as of `v0.7.0`, 2026-12-06)

- **Standalone Library (`https://github.com/mcmorrod-web/lean-complexity-theory`)**:
  - **Release `v0.7.0`** (staged & verified `./scripts/verify.sh` 3,260/3,260 jobs, 0 warnings, standard axioms only; `v0.6.0` live on `main` `a363f2a` with green CI Run `#7`): **62 Lean 4.33.1 modules** (**60 authored** + 2 Apache-2.0 base files `BitstringEncoding.lean` & `Complexity.lean`), **131,753 authored LoC**, **3,862 proved theorems/lemmas**, **46-page companion paper** (`paper/main.pdf`, 0 LaTeX warnings).
  - **Wave 12 (`v0.7.0`) +4 Authored Modules (+4,706 LoC)**:
    - `SliceFunctions.lean` (1,509 LoC, 79 theorems — Berkowitz 1982 / Wegener 1985 monotone slice-function transfer `≤ 2s + 2n³ + 2n² + 4n + 4` + `n = 3, k = 1` witness).
    - `ThresholdCircuitLowerBounds.lean` (1,261 LoC, 38 theorems — HMPST 1993 `IP₂ ∉ THR_int ∘ THR_real` / `MAJ ∘ THR` via Lindsey's Lemma & dyadic halfspace decomposition atop `GoldreichLevin.lean` + `n = 1` witness).
    - `ExactExponentialAlgorithms.lean` (1,242 LoC, 48 theorems — Held–Karp $O(n^2 2^n)$ asymmetric TSP DP, Horowitz–Sahni $O(2^{n/2})$ Subset-Sum, and Bellman binary bit-length trap).
    - `RelaxationGaps.lean` (694 LoC, 42 theorems — SAT-LP all-$\frac{1}{2}$ feasibility, Vertex Cover LP exact optimum $n/2$ vs. $n-1$ on $K_n$, and Goemans–Williamson $C_5$ SDP $5(5+\sqrt{5})/8 > 4.52 > 4$).
  - **Wave 11 (`v0.6.0`) +6 Authored Modules**: `QuantumQueryLowerBounds.lean`, `StableSetExtendedFormulation.lean`, `XorSatClustering.lean`, `LocalConsistency.lean`, `PudlakProofSystemOptimal.lean`, and `SquareRootSumReduction.lean`.
  - Also covers the complete **4-Barrier Tetrad** (Relativization, Natural Proofs, All-Finite-Field $\mathbb{F}_{p^e}$ Algebrization, CHOPRS Locality + Magnification), Concrete Cook–Levin (`SAT`/`3-SAT`), Concrete `PH`/Sipser–Gács–Lautemann/Karp–Lipton, Valiant's `#P`-complete Permanent, Concrete Time & Space Hierarchies (`P ⊊ EXP`, `L ⊊ PSPACE ⊊ EXPSPACE`), Fagin's Theorem (`NP = ∃SO`), Full Smolensky (`PARITY ∉ AC⁰[p]`), Shamir (`IP = PSPACE`), Toda (`PH ⊆ P^{#P[1]}`), PCP/Dinur, Williams `Circuit-SAT → NEXP ⊈ P/poly`, Impagliazzo–Wigderson (`E` hardness `→ BPP = P`), Hartmanis–Hopcroft/Ladner/Mahaney, Kannan & Asymmetric LP, Håstad depth-$d$ `AC⁰ ⊊ NC¹`, Razborov `CLIQUE`, Valiant `VP`/`VNP` + Baur–Strassen, and more.
- **DeepMind (`google-deepmind/formal-conjectures`)**:
  - **19 `@bocowgill`-approved PRs** (`#8807`–`#9026`) — keep untouched.
  - **6 Wave 10 PRs (`#9217`–`#9222`)**: All 6 updated, force-pushed & replied (`#9217`–`#9219` linked to `lean-complexity-theory@v0.6.0` with HTTP-200 verified URLs; `#9220`–`#9222` aligned with source/metadata). The 4 standalone `ForMathlib` PRs (`#8969`, `#8992`, `#9023`, `#9027`) were politely withdrawn with links to `lean-complexity-theory`.
  - **10 earlier staged conjecture PRs** remain on the shelf — dedupe against `@henrykmichalewski` `#5421`–`#5430` before pushing (`LogRank`, `AaronsonAmbainis`, `BermanHartmanis` are duplicate-free).
- **LeftToSolve (`lefttosolve2/open-math-agents` & `lefttosolve.com`)**:
  - **Merged**: `#167253` (`ComplexityTheory.P_ne_NP.R5` + `H1` + `H2`, 3 files).
  - **Wave 11 (`#187636`, 16 files, 603 pts)**: **LIVE RECEIPTED** via `lefttosolve.com/api/submit` (`submission a4242388768281378308aff5`, receipts `#32513`–`#32528`, `0 rejected`; note `wpc-separating-words` was disproved on `main` via `#201892`, other 7/8 pairs untouched). SSH key is live on `github.com/mcmorrod-web.keys`.
  - **Wave 10 (`#185134`, 18 files)**: 4 files landed via other authors; remaining **14 open files** submitted via `oma_wave10_unclaimed_submit.tar.xz`.
  - **Wave 12 (NEW, READY TO SUBMIT)**: `proofs/ComplexityTheory.NP_ne_coNP.R1.H2.R1.H1.lean` (4,479 LoC, 209.4 KiB, `0` competing claims, live `tools/lint.py` + `tools/check.sh` `verdict: accepted`) packaged in `oma_wave12_np_conp_h1_submit.tar.xz`.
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
   - Keep every file `< 512 KiB`, single-level reductions on existing `main` targets only, lint with live `tools/lint.py` (include `data/extra.json` + `data/extra2.json` for `wpc-*`/`opg-*`), shallow clone with `--depth=1 --single-branch --branch main` (never `--filter=blob:none`), explicit `git add -- <files>` (never `*.lean` glob over 30k+ `proofs/`), and submit via `lefttosolve.com/api/submit` with `~/.ssh/id_ed25519`.
5. **macOS `zsh` & Bash 3.2 Compatibility**: No `#` comments in pasted `zsh` blocks, no `!` in double quotes, no backticks inside double-quoted Bash strings (use single quotes or `--body-file`/`--notes-file`), no `\0` inside Python 3.9 f-string `{...}`, brace `${VAR}` before colons, and use `sed -n '1p'` instead of `head -n 1` when piping from BSD `tar` under `set -o pipefail`.

---

## 3. Token-Efficient Next Workstreams (Pick ONE per Session)

1. **LeftToSolve Next Classical Target (0 claims)**:
   - **`ComplexityTheory.P_ne_NP.R4.H1.R2.H2`** (Yao 1982 weak-to-strong one-way function amplification — classical, `0` claims on `main` as of `2026-12-06`).
   - Also monitor `#185134`, `#187636`, and the Wave 12 `NP_ne_coNP.R1.H2.R1.H1` direct submission.
2. **DeepMind `formal-conjectures` Review Queue**:
   - Monitor `@bocowgill` merges on the 19 approved PRs + 6 updated Wave 10 PRs (`#9217`–`#9222`).
   - Push the deduped shelf conjectures (`LogRank`, `AaronsonAmbainis`, `BermanHartmanis`, etc.) in batches of 3–5 once the queue clears.
3. **`lean-complexity-theory` Wave 13 (60 → 64+ Authored Modules, `v0.8.0`) & Companion Paper Sync**:
   - High-impact self-contained next modules:
     - `TardosMonotoneGap.lean`: Tardos (1988) exponential gap between monotone and general circuits (Lovász $\vartheta$ / matching / Razborov contrast).
     - `WeisfeilerLemanCFI.lean`: 1-WL color-refinement failure on regular graphs / Cai–Fürer–Immerman barrier (Woeginger `#39` Graph Isomorphism).
     - `GoldwasserSipser.lean`: Private-to-public coins (`IP[k] ⊆ AM[k+2]`, `AM[2] = AM`, Babai's `AM`/`MA` hierarchy).
     - `SchaeferDichotomy.lean`: Schaefer's (1978) CSP dichotomy theorem (`P` vs. `NP`-complete for Boolean CSPs).
     - `FineGrainedComplexity.lean`: Sparsification Lemma & `SETH → Orthogonal Vectors` / quadratic lower bounds.
   - Sync `paper/main.tex` → `paper/main.pdf` to include the 60 authored modules (Wave 11 + Wave 12) for the next arXiv / release refresh.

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

