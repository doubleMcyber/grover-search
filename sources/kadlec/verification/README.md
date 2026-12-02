# Multi-kernel verification

Independent five-checker verification across three distinct Lean 4 kernel lineages
(`lean 4.35.0`, `leanchecker 4.35.0`, `con-leche --verified`, `con-ron --verified`, and `nanoda_bin`)
executed on 2 December 2026 against the exact pinned commits in `../lean/README.md` plus our new
joint core lemma file `../lean/JointFindAllCore.lean`.

## Verification Scope & Summary

- **Marlon Moenius's pinned source trees (75 modules rebuilt from source, 8 exported dependency closures covering 22 named flagship declarations):**
  - `doubleMcyber/theorem-s-lean@c31d3895b6db` (20 modules built; 3 export groups covering 10 named declarations): **3 / 3 PASS** across all 5 checkers.
  - `doubleMcyber/quantum-specs@92742002279b` (`LowerBounds/Grover/*`, 55 modules built; 5 export groups covering 12 named declarations): **5 / 5 PASS** across all 5 checkers.
- **Joint `Find-All` core formalization (`../lean/JointFindAllCore.lean`, source SHA-256 `4adab766f879...`, 1 module built with `0` warnings; 1 export closure covering 15 named theorems):**
  - **1 / 1 PASS** across all 5 checkers (covers simultaneous sign-gauge removal, non-spectral all-`(m, k)` block dominance, weighted Schur's test, dimerization, square-root-free rational Schur certification + concrete `(4, 4)` multi-block witness beating `allC` by `> +14.54%`, closed-form `(2, 2)` separation from `allD`, and uniform finite-`N` transfer).
- **Static source scans & axioms:** `0` `sorry`/`admit`/`native_decide`/`unsafe`/`implemented_by`/`ofReduceBool`/`trustCompiler`/custom `axiom` hits across all 76 verified modules; strictly standard axioms `[Classical.choice, Quot.sound, propext]` only (`0` unpermitted axioms in `nanoda_bin` hard-error mode).

## Environment & Upstream Specification Integrity

- **Toolchain:** `Lean (version 4.35.0, x86_64-w64-windows-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`.
- **Checkers:** stock `lean`, `leanchecker`, `leanexport`, `con-leche --verified --jobs=1`, `con-ron --verified --jobs=1`, and `nanoda_bin` (`permitted_axioms = [propext, Classical.choice, Quot.sound]`, `unpermitted_axiom_hard_error = true`) from the `leanprover/lean4:v4.35.0` toolchain `bin/` directory.
- **Execution settings:** Windows 11 x64, single-threaded deterministic execution (`LEAN_NUM_THREADS=1`, `RAYON_NUM_THREADS=1`, `OMP_NUM_THREADS=1`).
- **Google DeepMind spec identity check:** `quantum-specs@9274200` pins `google-deepmind/formal-quantum-computation` at `a88de8ff65d78af564b2373088ca369dc95f6547` (`discoveries` branch); all `64 / 64` Lean files under `QuantumComputation/` and `QuantumComputationSpecs/` are SHA-256 byte-for-byte identical to upstream `main@489edc7039aa4cdded53724b39ea90e33d2c88b4` (`diffs = []`), and `LowerBounds/Grover/*` imports only `QuantumComputationSpecs.Algorithms.Grover`.
- **Note on `con-leche`/`con-ron` vs. `nanoda_bin` declaration counts (~4% difference):** Per `con-ron --help`, `con-leche` and `con-ron` count accepted declaration *records* in the `.ndjson` export stream (one per `def`/`theorem`/`opaque`/`axiom`/`inductive`/`quot` record), whereas `nanoda_bin` counts individual *environment constants* (expanding each `inductive` block into its type former, constructors, and recursors, and `quot` into its four constants). Both check the exact same SHA-256-pinned `.ndjson` stream.

## Export SHA-256 Hashes & Multi-Kernel Counts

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
| `../lean/JointFindAllCore.lean` (`4adab76`) | `JointFindAllCore` | `JointFindAllCore` (15 theorems: `signGauge_*`, `all_mk_block_dominance`, `schur_test_*`, `dimer_*`, `rational_schur_*`, `cell_4_4_*`, `cell_2_2_*`, `uniform_finite_N_transfer`, `asymptotic_relCost_le_of_eps`) | 75,684,639 | `8db103397e2e796d02af351fb8f4e930c1cf5b9aa0bb5a410534de62c0a02581` | 16,116 | 17,326 | `Classical.choice, Quot.sound, propext` |

## Receipt Files (`<repo>-<commit>-<checker>.txt`)

- **`theorem-s-lean` (`c31d3895b6db`):**
  - `theorem-s-lean-c31d389-lean.txt`
  - `theorem-s-lean-c31d389-leanchecker.txt`
  - `theorem-s-lean-c31d389-con-leche.txt`
  - `theorem-s-lean-c31d389-con-ron.txt`
  - `theorem-s-lean-c31d389-nanoda.txt` (includes pretty-printed target signatures & axiom declarations)
- **`quantum-specs` (`92742002279b`, `LowerBounds/Grover/*`):**
  - `quantum-specs-9274200-lean.txt`
  - `quantum-specs-9274200-leanchecker.txt`
  - `quantum-specs-9274200-con-leche.txt`
  - `quantum-specs-9274200-con-ron.txt`
  - `quantum-specs-9274200-nanoda.txt` (includes pretty-printed target signatures & axiom declarations)
- **`../lean/JointFindAllCore.lean` (source SHA-256 prefix `4adab76`):**
  - `joint-find-all-core-4adab76-lean.txt`
  - `joint-find-all-core-4adab76-leanchecker.txt`
  - `joint-find-all-core-4adab76-con-leche.txt`
  - `joint-find-all-core-4adab76-con-ron.txt`
  - `joint-find-all-core-4adab76-nanoda.txt` (includes pretty-printed target signatures & axiom declarations)
- **Machine-readable summaries:** `MARLON_5CHECK_MASTER_SUMMARY.json`, `JointFindAllCore_5CHECK_RECEIPT.json`
