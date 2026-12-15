# Multi-Kernel Verification (`sources/kadlec/verification/`)

Verification across five checking paths spanning three distinct Lean 4 kernel lineages
(`lean 4.35.0`, `leanchecker 4.35.0`, `con-leche --verified`, `con-ron --verified`, and `nanoda_bin`)
with strictly standard axioms `[Classical.choice, Quot.sound, propext]` (`0` unpermitted axioms,
`0` static source-scan hits for `sorry`/`admit`/`native_decide`/`unsafe`/`implemented_by`/`ofReduceBool`/custom `axiom`).

## Verification Scope & Summary

1. **Marlon Moenius's pinned source trees (130 modules rebuilt from source, 12 export closures, 61 targets):**
   - `doubleMcyber/theorem-s-lean@c31d3895b6db` (20 modules, 3 export groups, 10 targets): **PASS (5/5)**.
   - `doubleMcyber/quantum-specs@92742002279b` (`LowerBounds/Grover/*`, 55 modules, 5 export groups, 12 targets): **PASS (5/5)**.
   - `doubleMcyber/grover-search-joint@6542bb9` `lean/moenius_findall/` (54 modules rebuilt fresh from source, `BUNDLE.sha256` 136/136 & `SPEC_INPUTS.sha256` 56/56 verified, 0 static scan hits; 3 export groups, 14 flagship targets covering `FindAllParityFloor`, unconditional `(2, 2)`, and unconditional `(4, 4)`): **3 / 3 PASS (5/5)** — receipts & sanitized `.txt` logs in [`moenius_findall_6542bb9/`](moenius_findall_6542bb9/).
   - `doubleMcyber/grover-search-joint@fbff3aa` `lean/moenius_supremum/` (`JohnsonSupremum.lean`, SHA `ab0ba6ea`, 25 targets covering Theorem 11(2) limiting supremum floor `relCost_floor_johnson_sup` and `PJ_pos`, with negative-control file `JohnsonSupremumControls.lean` rejected, exit 1): **PASS (5/5)** — receipts & sanitized `.txt` logs in [`moenius_supremum_fbff3aa/`](moenius_supremum_fbff3aa/) (commit `2c0903d0`).
2. **Joint `Find-All` algebraic core (`../lean/JointFindAllCore.lean`, SHA `4adab766f879`, 15 targets):**
   - **PASS (5/5)**, `0` Lean linter warnings *(note: `lake build` emits 5 Lean 4.35 `module`-system import notices for its 5 direct `import Mathlib.*` lines; file kept untouched to match `lean/moenius_findall/BUNDLE.sha256`)*.
3. **General unconditional finite-$N$ `Find-All` bridge (`../lean/findall_bridge/`, 4 LF-normalized modules, 39 targets, against `quantum-specs@9274200`):**
   - `FindAllLapR` (18 targets), `FindAllGeneralHY` (8 targets), `FindAllGeneralFloor` (9 targets), `FindAllConcreteCells` (4 targets): **4 / 4 PASS (5/5)**, `0` Lean linter warnings and `0` direct-Mathlib Lake module-system notices.
   - Receipts & sanitized checker logs in [`findall_bridge/`](findall_bridge/).
4. **Kadlec's Find-Any development (`../lean/findany/`, 35 modules):**
   - `P1Upgrade` (4 modules, 38 targets: `FindAnyAllPos`, `AllPositiveInfimum`, `SubmissionBridge`, `FiniteSharpLower`): **4 / 4 PASS (5/5)** (`P1_ALL_5CHECKER_SUMMARY.json` + per-module `*_VERIFICATION.json`).
   - Baseline `Track2Grover.FindAnyLowerBound` and `Track2Grover.TighterFindAny`: external `nanoda_bin` + `con-ron --verified` JSON receipts (`external_findany_lowerbound.json`, `external_findany_tighter.json`) plus official Linux `lake comparator`, `leanchecker`, and `#print axioms` logs in [`findany/`](findany/).

## Environment & Upstream Specification Integrity

- **Toolchain:** `Lean (version 4.35.0, x86_64-w64-windows-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`.
- **Checkers:** stock `lean`, `leanchecker`, `leanexport`, `con-leche --verified --jobs=1`, `con-ron --verified --jobs=1`, and `nanoda_bin` (`permitted_axioms = [propext, Classical.choice, Quot.sound]`, `unpermitted_axiom_hard_error = true`).
- **Google DeepMind spec identity check:** `quantum-specs@9274200` pins `google-deepmind/formal-quantum-computation` at `a88de8ff65d78af564b2373088ca369dc95f6547`; all `64 / 64` Lean files under `QuantumComputation/` and `QuantumComputationSpecs/` are SHA-256 byte-for-byte identical to upstream `main@489edc7039aa4cdded53724b39ea90e33d2c88b4` (`diffs = []`).
- **Note on `con-leche`/`con-ron` vs. `nanoda_bin` counts:** `con-leche` and `con-ron` count accepted declaration *records* in the `.ndjson` export stream, whereas `nanoda_bin` counts individual *environment constants* (expanding `inductive` and `quot` blocks). Both check the exact same SHA-256-pinned `.ndjson` export.

## Export SHA-256 Hashes & Multi-Kernel Counts

### A. Unconditional General Find-All Bridge (`findall_bridge/`)

| Module & Source SHA-256 (prefix) | Targets | `.ndjson` Bytes | Export SHA-256 | `con-leche` / `con-ron` (records) | `nanoda_bin` (constants) | Axioms |
|---|---:|---:|---|---:|---:|---|
| `FindAllLapR` (`19ab0843`) | 18 | 75,119,015 | `d915717a635b95a38885370d660a5dadf62047706e8bf8c74b87cb6ecbe3e4fb` | 16,080 | 17,268 | `Classical.choice, Quot.sound, propext` |
| `FindAllGeneralHY` (`7fd84da8`) | 8 | 95,800,843 | `7532b8d1b6215763823646754feab912516ae993fba95a98963e0b64cf178505` | 17,198 | 18,408 | `Classical.choice, Quot.sound, propext` |
| `FindAllGeneralFloor` (`1dab6a3a`) | 9 | 290,255,165 | `fd5c5024e641a2f844e9304125527c855370c988bb4f93b540ce4cd3169362d6` | 42,074 | 43,998 | `Classical.choice, Quot.sound, propext` |
| `FindAllConcreteCells` (`de81407a`) | 4 | 322,923,390 | `7323a83f73a6cc11cb736c9610150ec4fb984f8e5620dd8e17024d77dd47098b` | 45,360 | 47,318 | `Classical.choice, Quot.sound, propext` |

### B. Kadlec's Find-Any Modules (`findany/`)

| Module & Source SHA-256 (prefix) | Export SHA-256 | `con-leche` / `con-ron` (records) | `nanoda_bin` (constants) | Axioms |
|---|---|---:|---:|---|
| `P1Upgrade.FindAnyAllPos` (`a1dfd295`) | `f62e046a8988d071da50e1d77901ed4bd037379cd0f96ce2f62a67c3e0b3a6e3` | 44,278 | 46,220 | `Classical.choice, Quot.sound, propext` |
| `P1Upgrade.AllPositiveInfimum` (`a51c5ddb`) | `f4c2d89a6f8d18e2e5ab56e2cc1fe3a919c820d94b06cb5fd6075b538d1466c4` | 47,224 | 49,203 | `Classical.choice, Quot.sound, propext` |
| `P1Upgrade.SubmissionBridge` (`8db17431`) | `2554af85c82e6da71be13593c91649329b363a3ab6c0108413ed575aea674d9b` | 53,585 | 55,718 | `Classical.choice, Quot.sound, propext` |
| `P1Upgrade.FiniteSharpLower` (`14b8441d`) | `3344730cd2573cf00770010533734555cfd6ed2fa69802159d4908853211dc0a` | 44,938 | 46,903 | `Classical.choice, Quot.sound, propext` |
| `Track2Grover.FindAnyLowerBound` (baseline) | `377bfd71790bdb728c4be0e9c004b7d19d8a61f26df8773ee0af4e665da712d5` | 47,256 (`con-ron`) | 49,235 | `Classical.choice, Quot.sound, propext` |
| `Track2Grover.TighterFindAny` (baseline) | `b68f75f0c29070058867c9d90d3806969d771baf106b2611f2bf38737c61db4a` | 44,302 (`con-ron`) | 46,246 | `Classical.choice, Quot.sound, propext` |

### C. Marlon Moenius's Pinned Repos & `JointFindAllCore.lean`

| Source & Pinned Revision | Export Group | Root Module & Named Export Targets | `.ndjson` Bytes | Export SHA-256 | `con-leche` / `con-ron` (records) | `nanoda_bin` (constants) | Axioms |
|---|---|---|---:|---|---:|---:|---|
| `theorem-s-lean@c31d389` | `TheoremS_Fin` | `TheoremS.Bound` (`theoremSFin`, `theoremSFin'`) | 220,372,100 | `5366e0afd87296beb2145e0f6140213a53fed7fdc5c597bd9e957363fc235733` | 35,519 | 37,274 | `Classical.choice, Quot.sound, propext` |
| `theorem-s-lean@c31d389` | `TheoremS_Inf` | `TheoremS.Inf.Bound` (`theoremSInf`, `theoremSInf'`) | 181,757,626 | `35144b52afd30debc2189f4bc7493bb7cb0dc02fb6baa674818999ef312e1b27` | 30,270 | 31,881 | `Classical.choice, Quot.sound, propext` |
| `theorem-s-lean@c31d389` | `TheoremS_Meas` | `TheoremS.Meas.Bound` (`theoremSMeasGen`, `theoremSMeasGen'`, `theoremSMeas`, `theoremSMeas'`, `historyExists`, `historyUnique`) | 375,403,083 | `8a4cdfc3d7c3901e47c482e70eeec377aebff92ec3d67f2ef7e1eba0d24c3fb9` | 53,770 | 55,897 | `Classical.choice, Quot.sound, propext` |
| `quantum-specs@9274200` | `Grover_Cell11_Full` | `LowerBounds.Grover.RelCostFull` (`findAny_lower_bound_full`, `relCost_floor_11_full`) | 347,421,115 | `2fb1e0b9a071ccfe65993ae8c6c233e8e079f6741c85635e9a728dcc2d693ef9` | 51,151 | 53,255 | `Classical.choice, Quot.sound, propext` |
| `quantum-specs@9274200` | `Grover_Parallel_EveryCell` | `LowerBounds.Grover.ParallelRelCost` (`fullTargetAny`, `fullTargetAll`, `relCost_floor_any`, `relCost_floor_all`) | 349,810,589 | `f247bfde52dbc9327f732ebc31bef69e7e60b483e979abc04e8eefddbbae39e2` | 51,338 | 53,446 | `Classical.choice, Quot.sound, propext` |
| `quantum-specs@9274200` | `Grover_FindAll_OneSlot_allB` | `LowerBounds.Grover.FindAllOneSlot` (`findAll_floor_FL`, `relCost_floor_allB`) | 349,792,590 | `72fa8a6a6ba888fdce706eacb7920a3ab7623fd99260fce605889e98eb836264` | 51,238 | 53,346 | `Classical.choice, Quot.sound, propext` |
| `quantum-specs@9274200` | `Grover_FindAll_Slots_allC` | `LowerBounds.Grover.FindAllSlots` (`findAll_floor_FL_m`, `relCost_floor_allC`) | 273,155,796 | `f5d978315642113309ea55359767e1abc074fdfc28b7431fa28e90b0e2bfda6c` | 41,670 | 43,594 | `Classical.choice, Quot.sound, propext` |
| `quantum-specs@9274200` | `Grover_FindAll_Reveal_allD` | `LowerBounds.Grover.FindAllReveal` (`findAll_floor_reveal`, `relCost_floor_allD`) | 304,120,002 | `0d7dff1e667116224708a0395f606b35014bf25f518d437e351e306877462c4b` | 44,884 | 46,838 | `Classical.choice, Quot.sound, propext` |
| `../lean/JointFindAllCore.lean` (`4adab76`) | `JointFindAllCore` | `JointFindAllCore` (15 theorems) | 75,684,639 | `8db103397e2e796d02af351fb8f4e930c1cf5b9aa0bb5a410534de62c0a02581` | 16,116 | 17,326 | `Classical.choice, Quot.sound, propext` |
| `grover-search-joint@6542bb9` (`lean/moenius_findall/`) | `Moenius_FindAllParity` | `FindAllParityFloor` (`hH_parallel_parity`, `fa_floor_core_parity`) | 264,124,361 | `21f7ba278b7d6f48d1fc52657c866a83de58165d54842df76414905346f77ee5` | 41,283 | 43,207 | `Classical.choice, Quot.sound, propext` |
| `grover-search-joint@6542bb9` (`lean/moenius_findall/`) | `Moenius_TwoTwo_Unconditional` | `AsymptoticTwo` (`relCost_floor_of_normalized`, `solvesFindAll_two_two`, `johnson22_closed_form`, `johnson22_gt_allC`, `johnson22_lt_allD`) | 277,999,562 | `f5c0d53499eaa5e3575a2ef25bcee192c4163b9ffeb34e4b74f972baa321b7e3` | 42,195 | 44,127 | `Classical.choice, Quot.sound, propext` |
| `grover-search-joint@6542bb9` (`lean/moenius_findall/`) | `Moenius_FourFour_Unconditional` | `QC22Four` (`remainingTask44`, `canonicalRepresentation44`, `solvesFindAll_four_four`, `solvesFindAll_four_four_of_canonical`, `johnson44_closed_form`, `johnson44_gt_allC`, `johnson44_gt_allD`) | 355,914,002 | `9b4e91cfbd7baa82e800041c6306ded8de98dc8df8464097edb59c0ae241ced5` | 47,871 | 49,861 | `Classical.choice, Quot.sound, propext` |
| `grover-search-joint@fbff3aa` (`lean/moenius_supremum/`, `ab0ba6ea`) | `JohnsonSupremum` | `JohnsonSupremum` (25 theorems incl. `relCost_floor_johnson_sup`, `PJ_pos`) | 287,995,159 | `6c45ca8322842b1eeab3f4ff762b4d99e49ead03f5a378297ab3e361a3e4ba0b` | 42,001 | 43,925 | `Classical.choice, Quot.sound, propext` |
