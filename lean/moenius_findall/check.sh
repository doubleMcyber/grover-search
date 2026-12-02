#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH
mkdir -p .checks/controls
bash build.sh > .checks/build.log 2>&1
for module in AxiomAudit AxiomAudit3 GeneralAudit AxiomAudit4; do
  lake env lean "$module.lean" > ".checks/$module.log" 2>&1
done
for template in controls/*.lean.in; do
  name=$(basename "$template" .in)
  cp "$template" ".checks/controls/$name"
  if lake env lean ".checks/controls/$name" > ".checks/$name.log" 2>&1; then
    printf 'FAIL: false control accepted: %s\n' "$name"
    exit 1
  fi
done
python3 check_audits.py
bash check_exact.sh
printf 'PASS: build, specification hashes, axiom dependencies and false controls\n'
