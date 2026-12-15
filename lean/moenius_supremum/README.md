# JohnsonSupremum (Theorem 11(2) of the joint paper)

`JohnsonSupremum.lean` proves the limiting-supremum floor for `SolvesFindAll`:
`relCost_floor_johnson_sup` states `PJ m k / norml m k ≤ F.relCost m k` for every
`F : FindAllFiller` with `SolvesFindAll F` that claims the cell `(m, k)`, where `PJ m k` is the
`sSup` of the limiting non-decomposed Johnson objective over signed `c` and all blocks.
`PJ_pos` and `not_PJ_nonpos` give `0 < PJ m k`.

## Files

| File | SHA-256 |
|---|---|
| `JohnsonSupremum.lean` | `ab0ba6eab8ffd323b3bc8618fcd6fac7404e1deb1d236ea8e02a849da0db1466` |
| `JohnsonSupremumControls.lean` | `b9ad85692732b7a50158ad3dda4f2cdd8654b0d86a532c6534f6c61920f26791` |
| `AxiomAuditV3.lean` | `76a361f9c5badef43c658649de03a345d07ee2a0430c86c779907a3ce90ec506` |

The module has one import, `FindAllGeneralFloor`, from
`sources/kadlec/lean/findall_bridge/` (unchanged since `0f3b183`). It also uses
`JointFindAllCore` and `FindAllGeneralHY` through that import. The input checksums are in
`evidence/inputs.sha256` and match the files in this repository.

## How it was checked

Toolchain `leanprover/lean4:v4.35.0`. The module was compiled inside the built `findall_bridge`
tree at `0f3b183` with `autoImplicit=false` and `maxSynthPendingDepth=1`:

```
lake env lean -DautoImplicit=false -DmaxSynthPendingDepth=1 JohnsonSupremum.lean \
  -o .lake/build/lib/lean/JohnsonSupremum.olean -i .lake/build/lib/lean/JohnsonSupremum.ilean
lake env lean AxiomAuditV3.lean
lake env leanchecker JohnsonSupremum
lake env lean JohnsonSupremumControls.lean   # must fail
```

Results (`evidence/`):

- Compile: exit 0, no `sorry`, five linter warnings and no errors (`evidence/compile.txt`).
- Axiom audit: all 25 declarations depend only on `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0.
- Controls: both deliberately wrong declarations are rejected (exit 1).

All five independent checking paths (`lean 4.35.0`, `leanchecker 4.35.0`, `con-leche --verified`,
`con-ron --verified`, and `nanoda_bin`) have now been run on `JohnsonSupremum.lean` (25 targets,
export SHA-256 `6c45ca83...`, `42,001` records / `43,925` constants, standard axioms only, controls
rejected); the full summary JSON and sanitized checker logs are archived in
`sources/kadlec/verification/moenius_supremum_fbff3aa/` (commit `2c0903d0`), so the paper labels
Theorem 11(2) `"Lean 5-checker verified"`.
