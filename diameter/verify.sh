#!/usr/bin/env bash
# Run from any directory. Requires Git, Lean 4.36.0 via elan, gzip, awk, and a SHA-256 utility.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

verify_hashes() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum -c SHA256SUMS >/dev/null
    elif command -v shasum >/dev/null 2>&1; then
        shasum -a 256 -c SHA256SUMS >/dev/null
    else
        echo 'Install sha256sum or shasum to check the source archive.' >&2
        exit 1
    fi
}

verify_hashes
lake build Diameter
mkdir -p .lake/diameter-audit
out=.lake/diameter-audit
lake env lean -s 65536 -DwarningAsError=true Check.lean | tee "$out/check.txt"
cmp audit/check.txt "$out/check.txt"
lake env lean -s 65536 -DwarningAsError=true audit/Inspect.lean > "$out/dependencies.tsv" || {
    tail -25 "$out/dependencies.tsv" >&2
    exit 1
}
grep '^ROOT' "$out/dependencies.tsv"
gzip -cd audit/dependencies-full.tsv.gz | cmp - "$out/dependencies.tsv"
awk -F '\t' '$1 != "NODE" || $2 !~ /^(GrowthGap|PowerGap)(\.|$)/' "$out/dependencies.tsv" | cmp - audit/dependencies.tsv
LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v Diameter 2>&1 | tee "$out/kernel-replay.txt"
grep -q 'replaying Diameter with --fresh' "$out/kernel-replay.txt"
verify_hashes
echo 'Verified the archive, build, endpoint reports, dependency analysis and fresh kernel replay.'
