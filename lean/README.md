# Lean 4.35.0 Developments (`lean/`)

All Lean developments target `leanprover/lean4:v4.35.0` against Google DeepMind's unchanged `formal-quantum-computation` contract (`a88de8ff` / `main@489edc70`). Five-checker receipts (`lean`, `leanchecker`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`) are archived in [`../sources/kadlec/verification/`](../sources/kadlec/verification/README.md).

| Module / Directory | Scope | Status |
|---|---|---|
| [`moenius_findall/`](moenius_findall/) | Parity-sector transfer (`FindAllParityFloor`) & unconditional canonical `(2,2)` / `(4,4)` floors (`AsymptoticTwo`, `QC22Four`, 54 modules) | 5 checking paths PASS (`sources/kadlec/verification/moenius_findall_6542bb9/`) |
| [`moenius_supremum/`](moenius_supremum/) | Limiting supremum floor `JohnsonSupremum.lean` (Theorem 11(2), 25 theorems) + negative controls | 5 checking paths PASS (`sources/kadlec/verification/moenius_supremum_fbff3aa/`) |
| [`../sources/kadlec/lean/findall_bridge/`](../sources/kadlec/lean/findall_bridge/) | General finite-$N$ `LapR` bridge & unconditional master floors for all $m,k \ge 1$ + `(4,4)`, `(16,16)`, `(1024,512)` (4 modules, 39 targets) | 5 checking paths PASS (`sources/kadlec/verification/findall_bridge/`) |
| [`../sources/kadlec/lean/JointFindAllCore.lean`](../sources/kadlec/lean/JointFindAllCore.lean) | Limiting-program algebraic core (15 theorems: sign gauge, dominance, `(2,2)` separation) | 5 checking paths PASS (`sources/kadlec/verification/`) |
| [`../sources/kadlec/lean/findany/`](../sources/kadlec/lean/findany/) | Find-Any all-positive `IsGLB`, finite sharpenings, pointwise $\ge 1$, `SubmissionBridge` (`P1Upgrade/*`, 38 targets + `Track2Grover/*`) | 5 checking paths PASS (`sources/kadlec/verification/findany/`) |
| `github.com/doubleMcyber/theorem-s-lean` (`c31d3895`) | Find-Any adaptive lower bound (finite, countable, and measurable outcome spaces, 20 modules, 10 targets) | 5 checking paths PASS (`sources/kadlec/verification/`) |
| `github.com/doubleMcyber/quantum-specs` (`92742002`) | Frozen-spec Find-Any & baseline Find-All (`allB`/`allC`/`allD`) floors (55 modules, 12 targets) | 5 checking paths PASS (`sources/kadlec/verification/`) |
