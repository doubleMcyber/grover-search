# Lean Developments (`sources/kadlec/lean/`)

All Lean developments below target `leanprover/lean4:v4.35.0` against the frozen upstream
`google-deepmind/formal-quantum-computation` contract (`a88de8ff` / `main@489edc70`).

| What | Path / Repo | Pinned Commit / Source SHA | Verification Status |
|---|---|---|---|
| Find-Any lower bound (countable/measurable models) | `github.com/doubleMcyber/theorem-s-lean` | `c31d389` | 5 checking paths PASS (`../verification/`) |
| Google-spec lower bounds incl. `FindAllJohnson*.lean` | `github.com/doubleMcyber/quantum-specs` | `9274200` | 5 checking paths PASS (`../verification/`) |
| Find-Any all-positive `IsGLB`, finite sharpenings, and submission bridge (35 files: 4 `P1Upgrade/*` + 31 `Track2Grover/*`) | [`findany/`](findany/) | `a1dfd295` / `a51c5ddb` / `8db17431` / `14b8441d` | 5 checking paths PASS (`../verification/findany/`) |
| Joint `Find-All` limiting-program algebraic core (15 theorems) | [`JointFindAllCore.lean`](JointFindAllCore.lean) | `4adab766` | 5 checking paths PASS (`../verification/`) |
| **General unconditional finite-$N$ `Find-All` bridge** (`FindAllLapR`, `FindAllGeneralHY`, `FindAllGeneralFloor`, `FindAllConcreteCells` — 39 exported targets directly against `SolvesFindAll`) | [`findall_bridge/`](findall_bridge/) (imports `quantum-specs@9274200` + `JointFindAllCore.lean`) | `19ab0843` / `7fd84da8` / `1dab6a3a` / `de81407a` (pure LF) | **5 checking paths PASS**, `0` Lean linter warnings & `0` direct-Mathlib Lake module notices (`../verification/findall_bridge/`) |

## Unconditional General Find-All Bridge (`findall_bridge/`)

The 4 modules in `findall_bridge/` close the general finite-$N$ bridge for ALL `(m, k)` directly against
`GroverParallel.SolvesFindAll` (imported from `doubleMcyber/quantum-specs@9274200`):

1. **`FindAllLapR.lean`** — Split incidence operators `upB`/`upR`, `B`-grade projector `gradeG`,
   level-independent $R$-Laplacian `LapR` with exact annihilating polynomial `annih_LapR`,
   generic Lagrange orthogonal idempotents `lagrangeProj`, and Schur row-sum bounds.
2. **`FindAllGeneralHY.lean`** — Generalized potential `YpotC`, exact entry sum `YpotC_sum`, uniform
   `FLC_lower`, orthogonal-idempotent perturbation lemma `proj_ip_approx`, explicit (unoptimized)
   threshold `YpotC_N0`, and master finite-$N$ block theorem `YpotC_HY_general_explicit` /
   `YpotC_HY_general` for all `(m, k)` and all `B.card ≤ m`.
3. **`FindAllGeneralFloor.lean`** — Lightweight non-decomposed $m$-slot oracle drop `hH_multi_nondecomp`
   (150 lines over `hH_of_split` and `reflProj`, provided for standalone end-to-end compilation against
   `quantum-specs@9274200`; interchangeable with `lean/moenius_findall/FindAllParity.lean`), master
   unconditional theorem `relCost_floor_general_johnson`, rational Schur (`relCost_floor_rational_schur`),
   zero-sqrt division-free rational pivot (`relCost_floor_rational_pivot`), direct derivation of
   `RelCostFloorAllC` (`relCost_floor_allC_from_general`), strict unconditional `(4, 4)`
   (`> +14.54%` over `allC`), and unconditional dimerization `relCost_floor_dimer_unconditional`
   for all `2 * k ≤ m + 2`.
4. **`FindAllConcreteCells.lean`** — Two headline unconditional cell theorems spanning both regimes:
   - `(16, 16)` (`k ≥ m` non-dimer regime): `(11774 / 10000) * ((2 / π) / √16) < F.relCost 16 16`
     (`> +17.74%` over `RelCostFloorAllC`, via 136 exact `ℕ` pivot inequalities).
   - `(1024, 512)` (tightest cell of the 110-cell grid): `26229 / 1000000 < F.relCost 1024 512`
     (`> 0.026229`, `+31.84%` over `RelCostFloorAllC`, via the mixed-parity dimer witness
     `ind1024_512` and midpoint telescoping `harmonicSqrtSum_le_midpoint_tail`; `≈ 99.85%` of the
     `0.026268818` [rounded `0.026269`] 256-bit Arb limiting-program value and `≈ 97.98%` of the
     externally reported `0.026769` 14-filter upper bound from `10.5281/zenodo.24638041`, which is
     not proved or re-checked in this bundle).

*(Note on Lake warnings: all four `findall_bridge/` modules have `0` Lean linter warnings and omit redundant direct `import Mathlib` lines so `lake build` emits `0` module-system import notices on them; `JointFindAllCore.lean` is kept untouched at `4adab766` for compatibility with `lean/moenius_findall/BUNDLE.sha256` and emits 5 Lake module-system notices for its `Mathlib.*` imports.)*

## Verification Tiers

1. **Tier 1 (Lean 4.35.0, 5 checking paths):** General unconditional theorem `relCost_floor_general_johnson`,
   `relCost_floor_rational_schur`, `relCost_floor_rational_pivot`, `relCost_floor_allC_from_general`,
   and `relCost_floor_dimer_unconditional` (plus all Find-Any theorems in `findany/`).
2. **Tier 2 (Lean 4.35.0, 5 checking paths):** Concrete unconditional numeric floors at `(4, 4)`,
   `(16, 16)`, and `(1024, 512)` directly against `SolvesFindAll`.
3. **Tier 3 (256-bit FLINT Arb):** Full 110-cell limiting-program primal/dual table in
   `../findall_110_cells/`. With Tier 1 proved unconditionally, the gap between Tiers 1 and 3 is
   certificate instantiation rather than missing mathematics.
