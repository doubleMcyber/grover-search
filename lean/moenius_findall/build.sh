#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH
lean --version
lake --version
python3 check_inputs.py
lake build QC22Asymptotic QC22Four
python3 check_inputs.py --upstream
