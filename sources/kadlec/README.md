# Robert Kadlec's Contribution (`sources/kadlec/`)

Everything added here is self-contained inside `sources/kadlec/` so none of Marlon's top-level
files (`README.md`, `lean/README.md`, `verification/README.md`, `sources/moenius_v10/`) were
modified. Feel free to move or link the receipts/Lean files into top-level `verification/` and
`lean/` whenever you prepare the Friday outline.

## Contents

- **`verification/`** — Independent five-checker verification (`lean 4.35.0`, `leanchecker`,
  `con-leche --verified`, `con-ron --verified`, `nanoda_bin`) of:
  - `doubleMcyber/theorem-s-lean@c31d389` (20 modules, 3 export groups, 10 targets: **PASS**),
  - `doubleMcyber/quantum-specs@9274200` `LowerBounds/Grover/*` (55 modules, 5 export groups, 12 targets: **PASS**),
  - `sources/kadlec/lean/JointFindAllCore.lean` (`4adab76`, 15 targets, `0` warnings: **PASS**).
  - Includes SHA-256 export hashes, all `<repo>-<commit>-<checker>.txt` receipts, machine-readable JSON summaries,
    and confirmation that all 64 `QuantumComputation/` + `QuantumComputationSpecs/` files at `a88de8ff` match
    upstream `main@489edc70` byte-for-byte. See [`verification/README.md`](verification/README.md).
- **`findall_110_cells/`** — Complete 110-cell open `GroverFindAll` ($k \ge 2$) comparison and Lean integration plan:
  - [`FINDALL_110_CELLS_COMPARISON.md`](findall_110_cells/FINDALL_110_CELLS_COMPARISON.md) &
    [`findall_110_cells_johnson_comparison.json`](findall_110_cells/findall_110_cells_johnson_comparison.json):
    256-bit FLINT Arb certified primal (zero-`sqrt` $\varepsilon$-slack Sturm/Cholesky) and dual bounds for the
    limiting non-decomposed Johnson Bose–Mesner program across all `45 + 55 + 10 = 110` cells (`80/110` beating
    applicable `max(allB, allC, allD)`, `62/110` by `> +1%`, `20/110` strictly certified `U_J_hi < allD_lo`).
  - [`LEAN_UPGRADE_PLAN_FINDALL.md`](findall_110_cells/LEAN_UPGRADE_PLAN_FINDALL.md): modular plan for the two
    remaining Lean tasks connecting `JointFindAllCore.lean` to `FindAllOracleSlots.lean` (`HY Y σ_B` parity signs)
    and finite-$N$ generalized Johnson blocks.
- **`lean/`** — Five-checker-verified Lean 4.35.0 core lemmas for the limiting tridiagonal Johnson program
  ([`JointFindAllCore.lean`](lean/JointFindAllCore.lean), 15 theorems including simultaneous sign-gauge,
  non-spectral all-`(m, k)` block dominance, square-root-free rational Schur certificate + concrete `(4, 4)`
  witness `> +14.54%` over `allC`, closed-form `(2, 2)` separation from `allD`, and abstract $\varepsilon$-transfer;
  does not yet touch Google's `SolvesFindAll` spec) and [`lean/README.md`](lean/README.md).
- **`paper/`** — Robert's solo v3 LaTeX/PDF source (`main.tex`, `main.pdf`) and the non-decomposed parallel
  adversary report and analysis script (`PARALLEL_ADVERSARY_REPORT.md`, `parallel_adversary_analysis.py`,
  `parallel_adversary_results.json`).
