#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .checks
python3 check_objective.py .checks/two-objective.json
python3 generate_blocks.py .checks/candidate-blocks.json
python3 check_blocks.py .checks/candidate-blocks.json .checks/blocks.json
python3 check_objective_four.py .checks/four-objective.json
python3 check_primitive.py .checks/primitive.json
