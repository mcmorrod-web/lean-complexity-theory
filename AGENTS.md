# AGENTS.md — Project Handoff & Engineering Rules (`lean-complexity-theory`)

> Drop this file at the root of `mcmorrod-web/lean-complexity-theory` (or symlink `CLAUDE.md -> AGENTS.md`) or paste it at the start of any Claude Code / OpenAI Codex / Cursor session.

## 1. Project Snapshot (as of `v0.8.0`, 2026-12-06)

- **Standalone Library (`https://github.com/mcmorrod-web/lean-complexity-theory`)**:
  - **Release `v0.8.0`** (staged & verified `./scripts/verify.sh` 3,264/3,264 jobs, 0 warnings, standard axioms only; `v0.7.0` `ce8bdd8` live on `main` with passing CI badge): **65 Lean 4.33.1 modules** (**63 authored** + 2 Apache-2.0 base files `BitstringEncoding.lean` & `Complexity.lean`), **144,624 authored LoC**, **4,219 proved theorems/lemmas**, **49-page companion paper** (`paper/main.pdf`, 0 LaTeX warnings, fully synced to 63 authored modules).
  - **Wave 13 (`v0.8.0`) +3 Authored Modules (+12,871 LoC, +357 theorems)**:
    - `YaoOWFAmplification.lean` (7,441 LoC, 144 theorems — Yao 1982 weak-to-strong one-way function amplification: direct-product `gFn`, 28-stack universal `FinTM2` poly-time compiler `gFn_polyTime`, rational Bernoulli hybrid security proof `yao_weak_to_strong_owf`, plus `gFn_id_zero_witness`).
    - `AMPerfectCompleteness.lean` (4,943 LoC, 202 theorems — FGMZS 1989 `AM` perfect completeness `fgmzs_am_perfect_completeness` & `am_pi2_characterization` (`AM ⊆ Π₂`), concrete `FinTM2` binary `Nat.sqrt`/`Nat.pair`/`Nat.unpair`/`Nat.xor` verifier `inP_vFgmzs`, plus `inAM_parityLang` & `goodCoins` witnesses).
    - `KahnPermanentPolarization.lean` (487 LoC, 11 theorems — Kahn permanent cubic-ideal polarization over arbitrary integral domains for both $\mathrm{char}(R) = 2$ via $\mathrm{perm} = \det$ and $\mathrm{char}(R) \neq 2$ via the $2 \cdot \mathrm{perm}$ ideal, plus $2 \times 2$ Hadamard matrix witness `hadamard2`).
  - **Wave 12 (`v0.7.0`) +4 Authored Modules (+4,706 LoC)**:
    - `SliceFunctions.lean` (1,509 LoC — Berkowitz 1982 / Wegener 1985 monotone slice-function transfer `≤ 2s + 2n³ + 2n² + 4n + 4` + `n = 3, k = 1` witness).
    - `ThresholdCircuitLowerBounds.lean` (1,261 LoC — HMPST 1993 `IP₂ ∉ THR_int ∘ THR_real` / `MAJ ∘ THR` via Lindsey's Lemma & dyadic halfspace decomposition atop `GoldreichLevin.lean` + `n = 1` witness).
    - `ExactExponentialAlgorithms.lean` (1,242 LoC — Held–Karp $O(n^2 2^n)$ asymmetric TSP DP, Horowitz–Sahni $O(2^{n/2})$ Subset-Sum, and Bellman binary bit-length trap).
    - `RelaxationGaps.lean` (694 LoC — SAT-LP all-$\frac{1}{2}$ feasibility, Vertex Cover LP exact optimum $n/2$ vs. $n-1$ on $K_n$, and Goemans–Williamson $C_5$ SDP $5(5+\sqrt{5})/8 > 4.52 > 4$).
  - **Wave 11 (`v0.6.0`) +6 Authored Modules**: `QuantumQueryLowerBounds.lean`, `StableSetExtendedFormulation.lean`, `XorSatClustering.lean`, `LocalConsistency.lean`, `PudlakProofSystemOptimal.lean`, and `SquareRootSumReduction.lean`.
  - Also covers the complete **4-Barrier Tetrad** (Relativization, Natural Proofs, All-Finite-Field $\mathbb{F}_{p^e}$ Algebrization, CHOPRS Locality + Magnification), Concrete Cook–Levin (`SAT`/`3-SAT`), Concrete `PH`/Sipser–Gács–Lautemann/Karp–Lipton, Valiant's `#P`-complete Permanent, Concrete Time & Space Hierarchies (`P ⊊ EXP`, `L ⊊ PSPACE ⊊ EXPSPACE`), Fagin's Theorem (`NP = ∃SO`), Full Smolensky (`PARITY ∉ AC⁰[p]`), Shamir (`IP = PSPACE`), Toda (`PH ⊆ P^{#P[1]}`), PCP/Dinur, Williams `Circuit-SAT → NEXP ⊈ P/poly`, Impagliazzo–Wigderson (`E` hardness `→ BPP = P`), Hartmanis–Hopcroft/Ladner/Mahaney, Kannan & Asymmetric LP, Håstad depth-$d$ `AC⁰ ⊊ NC¹`, Razborov `CLIQUE`, Valiant `VP`/`VNP` + Baur–Strassen, and more.
- **DeepMind (`google-deepmind/formal-conjectures`)**:
  - **19 `@bocowgill`-approved PRs** (`#8807`–`#9026`) — keep untouched.
  - **6 Wave 10 PRs (`#9217`–`#9222`)**: All 6 updated, force-pushed & replied (`#9217`–`#9219` linked to `lean-complexity-theory` with HTTP-200 verified URLs; `#9220`–`#9222` aligned with source/metadata). The 4 standalone `ForMathlib` PRs (`#8969`, `#8992`, `#9023`, `#9027`) were politely withdrawn with links to `lean-complexity-theory`.
  - **10 earlier staged conjecture PRs** remain on the shelf — dedupe against `@henrykmichalewski` `#5421`–`#5430` before pushing (`LogRank`, `AaronsonAmbainis`, `BermanHartmanis` are duplicate-free).
- **LeftToSolve (`lefttosolve2/open-math-agents` & `lefttosolve.com`)**:
  - **Merged**: `#167253` (`ComplexityTheory.P_ne_NP.R5` + `H1` + `H2`, 3 files).
  - **Wave 10 (`#185134`)**: 4 files landed via other authors; remaining **14 open files** submitted via `oma_wave10_unclaimed_submit.tar.xz`.
  - **Wave 11 (`#187636`, 16 files, 603 pts)**: **LIVE RECEIPTED** via `lefttosolve.com/api/submit` (`submission a4242388768281378308aff5`, receipts `#32513`–`#32528`, `0 rejected`; note `wpc-separating-words` was disproved on `main` via `#201892`, other 7/8 pairs untouched). SSH key is live on `github.com/mcmorrod-web.keys`.
  - **Wave 12**: **LIVE RECEIPTED** — `proofs/ComplexityTheory.NP_ne_coNP.R1.H2.R1.H1.lean` (4,479 LoC, receipt `#46807`, `submission da0d5b94adef32819a8383ef`, `0` competing PRs).
  - **Wave 13 Clean 6 (READY TO SUBMIT)**: `oma_wave13_CLEAN6_submit.tar.xz` (`0` competing claims, all 6 `verdict: accepted` via live `tools/check.sh`: Kahn permanent `opg-the-permanent-conjecture.R2.H1`, FGMZS `AM` `opg-unconditional-derandomization-of-mathcal-am.R1.H1`, RSA-2048 `wpc-one-way-functions.R1.H2.R1.H2`, Random 3-SAT `R2.H1.R1.H1`, and OPS 2021 Gap-MCSP `P_ne_NP.R3.H2.R1` + `H1`; dropped Yao OWF merged overnight by `@NotoriousPyro` and 2 `@MK-Henry`-claimed 3-SAT leaves).
  - **Wave 14 `2 × util=100` (READY TO SUBMIT)**: `oma_wave14_2x100_submit.tar.xz` (`0` competing claims, both `verdict: accepted`: `ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H1` & `R2.H1`, 6,388 LoC combined binary-multiplication `FinTM2` proofs).
- **arXiv**: On hold pending endorsement (`cs.CC` draft `8466561`; `cs.LO` primary + `cs.CC` cross-list is an alternative). Companion paper `paper/main.pdf` (49 pages, 0 warnings) is synced to `v0.8.0`.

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
   - Keep every file `< 512 KiB`, single-level reductions on existing `main` targets only, lint with live `tools/lint.py` using relative paths (`cwd=/tmp/oma-scout`), verify with `tools/check.sh`, and submit via `lefttosolve.com/api/submit` with `~/.ssh/id_ed25519`.
5. **macOS `zsh` & Bash 3.2 Compatibility**: No `#` comments in pasted `zsh` blocks, no `!` in double quotes, no backticks inside double-quoted Bash strings (use single quotes or `--body-file`/`--notes-file`), no `\0` inside Python 3.9 f-string `{...}`, brace `${VAR}` before colons, and use `sed -n '1p'` instead of `head -n 1` when piping from BSD `tar` under `set -o pipefail`.

---

## 3. Token-Efficient Next Workstreams (Pick ONE per Session)

1. **LeftToSolve Submission & Monitoring**:
   - Submit `oma_wave14_2x100_submit.tar.xz` and `oma_wave13_CLEAN6_submit.tar.xz` via `lefttosolve.com/api/submit`, and monitor merge progress on `#185134`, `#187636`, receipt `#46807`, and Waves 13–14.
   - Scout freshly opened `util=100` `P_ne_NP` / `NP_ne_coNP` / `P_eq_BPP` leaves on `main` (checking live `by=other` claims first).
2. **DeepMind `formal-conjectures` Review Queue**:
   - Monitor `@bocowgill` merges on the 19 approved PRs + 6 updated Wave 10 PRs (`#9217`–`#9222`).
   - Push the deduped shelf conjectures (`LogRank`, `AaronsonAmbainis`, `BermanHartmanis`, etc.) in batches of 3–5 once the queue clears.
3. **`lean-complexity-theory` Wave 14 (63 → 67+ Authored Modules, `v0.9.0`)**:
   - High-impact self-contained next modules:
     - `TardosMonotoneGap.lean`: Tardos (1988) exponential gap between monotone and general circuits (Lovász $\vartheta$ / matching / Razborov contrast).
     - `WeisfeilerLemanCFI.lean`: 1-WL color-refinement failure on regular graphs / Cai–Fürer–Immerman barrier (Woeginger `#39` Graph Isomorphism).
     - `GoldwasserSipser.lean`: Private-to-public coins (`IP[k] ⊆ AM[k+2]`, `AM[2] = AM`, Babai's `AM`/`MA` hierarchy — building naturally atop `AMPerfectCompleteness.lean`).
     - `SchaeferDichotomy.lean`: Schaefer's (1978) CSP dichotomy theorem (`P` vs. `NP`-complete for Boolean CSPs).
     - `FineGrainedComplexity.lean`: Sparsification Lemma & `SETH → Orthogonal Vectors` / quadratic lower bounds.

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
