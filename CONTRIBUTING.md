# Contributing to `lean-complexity-theory`

Thank you for your interest in contributing to **`mcmorrod-web/lean-complexity-theory`**! This guide applies to both human contributors and AI-assisted formalization agents.

---

## 1. Toolchain & Compiler Configuration

The repository targets a pinned Lean 4 and Mathlib toolchain (see [`lean-toolchain`](lean-toolchain) and [`lakefile.toml`](lakefile.toml)):

- **Lean**: `leanprover/lean4:v4.33.1`
- **Mathlib**: `leanprover-community/mathlib` at `v4.33.1`
- **Strict options** (enforced in `lakefile.toml` and CI):
  - `autoImplicit = false`
  - `relaxedAutoImplicit = false`
  - `pp.unicode.fun = true`
  - All warnings are treated as errors (`lake --wfail build` / `-DwarningAsError=true`).

Install [`elan`](https://github.com/leanprover/elan), fetch prebuilt Mathlib `.olean` caches, and verify a clean baseline before editing:

```bash
lake exe cache get
./scripts/verify.sh
```

---

## 2. Lean 4.33 `module` File Template

Every module under `LeanComplexity/` uses Lean 4.33's `module` system, carries the Apache-2.0 header, exports its public API explicitly, and scopes all declarations inside `namespace ComplexityTheory.<ModuleName>` so that the root barrel [`LeanComplexity.lean`](LeanComplexity.lean) never suffers name collisions.

```lean
/-
Copyright 2026 <Author Name>.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import LeanComplexity.Complexity
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# <Module Title> (`[PROVED]`)

Concise mathematical overview, textbook citations, main theorem statements,
and explicit epistemic status (`[PROVED]`, `[CONDITIONAL]`, `[BARRIER]`, or `[OPEN]`).
-/

@[expose] public section

namespace ComplexityTheory.<ModuleName>

-- Exported definitions and headline theorems go here.
-- Keep internal helper lemmas `private` unless reused by downstream modules.

end ComplexityTheory.<ModuleName>
```

**Import hygiene:**
- Use `public import` only for dependencies referenced in public types/definitions or re-exported to downstream modules; use plain `import` for proof-only tactics and helper libraries.
- Always add `public import LeanComplexity.<ModuleName>` in alphabetical order to [`LeanComplexity.lean`](LeanComplexity.lean) before running the full integration check.

---

## 3. Strict Epistemic Hygiene Policy

Every module docstring and PR description must classify its results with explicit epistemic labels:

| Label | Meaning |
| :--- | :--- |
| **`[PROVED]`** | Unconditional theorem verified by the Lean 4 kernel (classical or previously published). |
| **`[CONDITIONAL]`** | Verified implication `H → C` whose hypothesis `H` is open or assumed externally (e.g., `SETH → OV`, `NP ⊆ P/poly → PH = Σ₂ᵖ`, `E ⊈ SIZE(2^{εn}) → BPP = P`). |
| **`[BARRIER]`** | Formalized impossibility or obstruction theorem ruling out a proof technique or algorithmic family (e.g., Relativization, Natural Proofs, Algebrization, Locality, Extended Formulations, PC/PCR lower bounds). |
| **`[OPEN]`** | Formalized open conjecture statement (never presented as resolved). |

**Non-negotiable rules:**
1. Every proved theorem in this repository is a classical or previously published result in computational complexity theory (or a structural barrier / conditional implication).
2. **Never claim progress** toward resolving $\mathsf{P} \stackrel{?}{=} \mathsf{NP}$, $\mathsf{NP} \stackrel{?}{=} \mathsf{coNP}$, $\mathsf{P} \stackrel{?}{=} \mathsf{BPP}$, or any other open complexity separation.
3. **Include non-vacuity / expressivity witnesses**: every new formal model (circuits, machines, protocols, proof systems, CSPs, graph families) must ship with at least one concrete instantiated theorem proving the definitions are inhabited and non-degenerate.

---

## 4. Zero-`sorry` / Zero-Custom-Axiom Build Gate

Every pull request must satisfy four kernel-level invariants:

1. **Zero `sorry`, zero `admit`, zero custom `axiom` declarations**:
   - Do **not** include the tokens `sorry` or `admit` anywhere in `LeanComplexity/` or `LeanComplexity.lean` — not even inside comments or docstrings — and never introduce `axiom` declarations.
   - [`scripts/verify.sh`](scripts/verify.sh) enforces `grep -rnE '\b(sorry|admit)\b|^axiom\b' LeanComplexity LeanComplexity.lean` as a hard failure.
2. **Standard Lean axioms only**:
   - Every headline theorem must depend exclusively on Lean's standard foundational axioms:
     `[propext, Classical.choice, Quot.sound]` (or a subset thereof; constructive theorems omitting `Classical.choice` are welcome).
   - Never leave `#print axioms` commands in committed source files. Verify them out-of-band via `--stdin`:
     ```bash
     printf 'import LeanComplexity.<ModuleName>\n#print axioms ComplexityTheory.<ModuleName>.<main_theorem>\n' \
       | lake env lean --stdin
     ```
   - Avoid `native_decide` for mathematical certificates (it introduces `Lean.ofReduceBool` / `Lean.trustCompiler`); use kernel-checked `decide` or explicit proofs instead.
3. **Fast single-file iteration** (recommended while developing a module):
   ```bash
   lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
     LeanComplexity/<ModuleName>.lean
   ```
4. **Full repository integration gate** (required before opening a PR):
   ```bash
   ./scripts/verify.sh
   ```
   This runs the `sorry`/`admit`/`axiom` scanner followed by `lake --wfail build` across the entire library, matching [`.github/workflows/ci.yml`](.github/workflows/ci.yml).

---

## 5. Three-Stage Contributor Protocol (`Explore → Prove → Judge`)

All new modules and substantive refactors follow our lightweight 3-stage workflow to prevent code duplication, vacuous definitions, and namespace collisions:

### Stage 1 — Explore (read-only)
1. Survey existing `LeanComplexity/` modules (see [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md)) and Mathlib `v4.33.1` to reuse existing definitions, lemmas, and algebraic/combinatorial infrastructure.
2. Check [`LeanComplexity.lean`](LeanComplexity.lean) and existing namespaces to ensure zero import collisions.
3. Lock a concise **Specification** (15–40 lines of exact Lean public signatures) that includes:
   - Exact theorem statements matching textbook definitions,
   - Explicit reuse edges (`public import LeanComplexity.<ExistingModule>`),
   - At least one non-trivial **non-vacuity / expressivity witness**.

### Stage 2 — Prove (focused implementation)
1. Implement strictly against the locked specification inside `namespace ComplexityTheory.<ModuleName>`.
2. Mark reusable building blocks `public` and internal proof glue `private`.
3. Pass the single-file strict check (`lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`), verify `#print axioms` via `--stdin`, wire the module into `LeanComplexity.lean`, and pass `./scripts/verify.sh`.

### Stage 3 — Judge (independent read-only audit)
Run a fresh, read-only review (with no Stage 1/2 scratchpad context) checking the public interface, docstrings, key proof steps, and diff against a **6-point checklist**:

1. **Non-vacuity**: Are definitions faithful and witnessed by concrete non-trivial instances (no empty domains, degenerate bounds, or trivially false hypotheses)?
2. **Textbook fidelity**: Do the formal statements accurately capture the cited theorem without hidden strengthening of hypotheses or weakening of conclusions?
3. **Mathlib & repository reuse**: Does the module build cleanly on existing `LeanComplexity` and Mathlib APIs without unnecessary re-implementation?
4. **Namespace, module & build integration**: Does it follow the Lean 4.33 `module` template, live under `ComplexityTheory.<ModuleName>`, import cleanly in `LeanComplexity.lean`, pass `./scripts/verify.sh`, and use only `[propext, Classical.choice, Quot.sound]`?
5. **Epistemic hygiene**: Are `[PROVED]` / `[CONDITIONAL]` / `[BARRIER]` / `[OPEN]` labels accurate and free of overstated claims?
6. **Verdict**: `PASS`, `PASS WITH MINOR NOTES`, or `REVISE` — all `[BLOCKER]` items must be resolved and re-verified before merge.

---

## 6. Licensing & Attribution

All contributions are licensed under the **Apache License 2.0** (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)). If you adapt definitions or proofs from another Apache-2.0 repository (such as `google-deepmind/formal-conjectures`), preserve upstream copyright notices and document the adaptation in [`NOTICE`](NOTICE) and the file header.
