# Robert Kadlec's Sources (`sources/kadlec/`)

Everything added here is self-contained inside `sources/kadlec/` so none of the top-level files
(`README.md`, `OUTLINE.md`, `lean/moenius_findall/`, `sources/moenius_v10/`) were modified.
Feel free to move, link, or reorganize anything as the joint manuscript comes together.

## Contents

- **`lean/findall_bridge/`** — **General finite-$N$ Find-All bridge unconditionally against Google's `SolvesFindAll`** (4 standalone LF-normalized Lean 4.35.0 modules importing `doubleMcyber/quantum-specs@9274200` `LowerBounds/Grover/*` and `JointFindAllCore.lean`, **all 39 exported targets verified across all 5 checking paths / 3 kernel lineages**, `0` Lean linter warnings and `0` direct `Mathlib` module-system warnings, standard axioms `[Classical.choice, Quot.sound, propext]` only):
  - [`FindAllLapR.lean`](lean/findall_bridge/FindAllLapR.lean) (`19ab0843`): split operators `upB`/`upR`, grade projectors `gradeG`, level-independent $R$-Laplacian `LapR` with exact annihilating polynomial `annih_LapR`, Lagrange projectors `lagrangeProj`, and Schur row-sum bounds.
  - [`FindAllGeneralHY.lean`](lean/findall_bridge/FindAllGeneralHY.lean) (`7fd84da8`): generalized Johnson potential `YpotC`, exact sum `YpotC_sum`, uniform `FLC_lower`, orthogonal-idempotent perturbation lemma `proj_ip_approx`, explicit threshold `YpotC_N0`, and general finite-$N$ parity-sign block theorem `YpotC_HY_general_explicit` / `YpotC_HY_general` for all `(m, k)` and all `B.card ≤ m`.
  - [`FindAllGeneralFloor.lean`](lean/findall_bridge/FindAllGeneralFloor.lean) (`1dab6a3a`): lightweight non-decomposed $m$-slot oracle drop `hH_multi_nondecomp` (built on `hH_of_split` and `reflProj`, offered alongside `lean/moenius_findall/FindAllParity.lean`), master unconditional theorem `relCost_floor_general_johnson` for all `m ≥ 1, k ≥ 1`, rational Schur (`relCost_floor_rational_schur`), division-free zero-sqrt rational pivot (`relCost_floor_rational_pivot`), direct derivation of `RelCostFloorAllC` (`relCost_floor_allC_from_general`), strict unconditional `(4, 4)` (`> +14.54%` over `allC`), and unconditional dimerization (`relCost_floor_dimer_unconditional` for all `2 * k ≤ m + 2`).
  - [`FindAllConcreteCells.lean`](lean/findall_bridge/FindAllConcreteCells.lean) (`de81407a`): midpoint telescoping bound `harmonicSqrtSum_le_midpoint_tail`, unconditional `(16, 16)` floor strictly beating `RelCostFloorAllC` by `> +17.74%` (`k ≥ m` non-dimer regime), and unconditional `(1024, 512)` floor `26229 / 1000000 < F.relCost 1024 512` (`> 0.026229`, `+31.84%` over `RelCostFloorAllC`, `≈ 99.85%` of the `0.026268818` [rounded `0.026269`] 256-bit Arb limiting-program value in `findall_110_cells/`, and `≈ 97.98%` of the externally reported `0.026769` 14-filter upper bound from `10.5281/zenodo.24638041`, which is not proved or re-checked in this bundle).
- **`lean/findany/`** — Complete transitive Find-Any Lean 4.35.0 closure cited in `OUTLINE.md` (35 files total):
  - `P1Upgrade/` (4 modules, 38 exported targets: `AllPositiveInfimum.lean`, `FindAnyAllPos.lean`, `FiniteSharpLower.lean`, `SubmissionBridge.lean`), matching the SHA-256 digests in `OUTLINE.md` byte-for-byte.
  - `Track2Grover/` (31 modules: `FindAnyLowerBound.lean`, `TighterFindAny.lean`, `UniversalFindAny.lean`, `DenseFindAny.lean`, `Any/*`, and all supporting `Lower*`/`Coupled*` modules).
- **`lean/JointFindAllCore.lean`** (`4adab76`) — Five-checker-verified limiting-program algebraic core lemmas (15 theorems).
- **`verification/`** — Five-checking-path verification receipts (`lean 4.35.0`, `leanchecker`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`) across three kernel lineages for:
  - `doubleMcyber/theorem-s-lean@c31d389`, `doubleMcyber/quantum-specs@9274200`, and `lean/moenius_findall/@6542bb9` (`verification/moenius_findall_6542bb9/`: 54 modules, 3 export groups, 14 flagship targets — `FindAllParityFloor`, unconditional `(2, 2)`, unconditional `(4, 4)`),
  - `JointFindAllCore.lean` (`4adab76`),
  - `verification/findall_bridge/` (all 4 unconditional Find-All bridge modules, 39 targets),
  - `verification/findany/` (`P1_ALL_5CHECKER_SUMMARY.json`, all 4 `P1Upgrade_*_VERIFICATION.json` receipts, `external_findany_lowerbound.json`, `external_findany_tighter.json`, and Linux comparator / `leanchecker` logs).
  - See [`verification/README.md`](verification/README.md).
- **`findall_110_cells/`** — Complete 256-bit FLINT Arb certified 110-cell open `GroverFindAll` ($k \ge 2$) comparison (`FINDALL_110_CELLS_COMPARISON.md`, JSON) and original integration plan (`LEAN_UPGRADE_PLAN_FINDALL.md`).
- **`paper/`** — Solo v3 LaTeX/PDF source (`main.tex`, `main.pdf`) and non-decomposed parallel adversary report (`PARALLEL_ADVERSARY_REPORT.md`, `parallel_adversary_analysis.py`, `parallel_adversary_results.json`).
