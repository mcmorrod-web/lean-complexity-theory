#!/usr/bin/env bash
set -euo pipefail

echo "=== Checking for sorry / axiom / admit ==="
if grep -rnE '\b(sorry|admit)\b|^axiom\b' LeanComplexity LeanComplexity.lean; then
  echo "ERROR: Found sorry, admit, or custom axiom!"
  exit 1
fi
echo "Zero sorry/admit/custom axioms found."

echo "=== Building all 52 modules (50 authored + 2 base) with lake --wfail build ==="
lake --wfail build
echo "ALL MODULES BUILT CLEANLY WITH ZERO ERRORS AND ZERO WARNINGS."
