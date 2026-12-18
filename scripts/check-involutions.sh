#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/..
sha256sum --quiet -c SHA256SUMS
lake build Reduction Radius
mkdir -p local-results
runlean() {
    lake env lean -DwarningAsError=true -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 "$1"
}
runlean scripts/Check.lean > local-results/endpoints.log
cmp local-results/endpoints.log audit/endpoints.log
cat local-results/endpoints.log
runlean scripts/Inspect.lean > local-results/dependencies.tsv
cmp local-results/dependencies.tsv audit/dependencies.tsv
grep '^ROOT' local-results/dependencies.tsv
lake env leanchecker --fresh -v Radius > local-results/fresh.log 2>&1 || {
    tail -40 local-results/fresh.log
    exit 1
}
grep 'replaying Radius with --fresh' local-results/fresh.log
sha256sum --quiet -c SHA256SUMS
echo 'Verified the build, both proof reports, replay and archived files.'
