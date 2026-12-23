#!/usr/bin/env bash
# Pinned Lean, mathlib and its dependencies. Run from the extracted project.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

verify_hashes() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum -c SHA256SUMS >/dev/null
    elif command -v shasum >/dev/null 2>&1; then
        shasum -a 256 -c SHA256SUMS >/dev/null
    else
        echo 'Install sha256sum or shasum to check the files.' >&2
        exit 1
    fi
}

verify_hashes
lake build SectionFour
mkdir -p .lake/section-four-audit
out=.lake/section-four-audit
lake env lean -DwarningAsError=true -s 65536 Check.lean | tee "$out/check.txt"
cmp audit/check.txt "$out/check.txt"
LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v SectionFour 2>&1 | tee "$out/replay.txt"
grep -q 'replaying SectionFour with --fresh' "$out/replay.txt"
verify_hashes
echo 'Verified SectionFour, theorem and axiom reports and fresh kernel replay.'
