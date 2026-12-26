#!/usr/bin/env bash
# Run after lake exe cache get on the pinned toolchain.
set -euo pipefail
cd "$(dirname "$0")"
lake build
audit=$(mktemp)
trap 'rm -f "$audit"' EXIT
lake env lean Audit.lean | tee "$audit"
# Check the hypotheses as well as the axiom lists on the pinned toolchain.
diff -u verification/audit.log "$audit"
mapfile -t roots < <(sed -n 's/^#print axioms /BorelEquidecomposition./p' Audit.lean)
# Long names can wrap the axiom list over multiple lines.
deps=$(awk '/depends on axioms:/ { while ($0 !~ /\]$/ && (getline line) > 0) $0 = $0 line; print }' "$audit")
for root in "${roots[@]}"; do
  grep -Fxq "'$root' depends on axioms: [propext, Classical.choice, Quot.sound]" <<< "$deps" ||
    { echo "Unexpected dependencies for $root" >&2; exit 1; }
done
lake env leanchecker -v BorelEquidecomposition
if [[ "${1:-}" == "--nanoda" ]]; then
  lake env leanexport BorelEquidecomposition -- "${roots[@]}" | lake env nanoda_bin nanoda.json
fi
