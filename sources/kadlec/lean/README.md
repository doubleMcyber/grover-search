# Lean developments

| What | Repo / Path | Commit / SHA | Toolchain |
|---|---|---|---|
| Find-any lower bound (countable outcomes, separable workspace; measurable model) | github.com/doubleMcyber/theorem-s-lean | `c31d389` | `leanprover/lean4:v4.35.0` |
| Google-spec lower bounds incl. find-all floors (`FindAllJohnson*.lean`) | github.com/doubleMcyber/quantum-specs | `9274200` | `leanprover/lean4:v4.35.0` |
| `IsGLB` for every `(m, k) > 0`, `FiniteSharpLower.lean`, `SubmissionBridge.lean`, 14-filter `GroverFindAll` UB | github.com/Ikaro2023/quantum-lean-deepmind-benchmarks | `5c72e53` | `leanprover/lean4:v4.35.0` |
| Non-decomposed Johnson Bose–Mesner optimum + `FindAllRelCostBridge.lean` | github.com/Ikaro2023/grover-findall-parallel-adversary | `ff3fa0c` | `leanprover/lean4:v4.35.0` |
| Joint `Find-All` limiting-program core lemmas (sign-gauge, all-`(m, k)` block dominance, rational Schur + `(4, 4)` & `(2, 2)` theorems, abstract $\varepsilon$-transfer; does not yet touch Google's `SolvesFindAll` spec) | `JointFindAllCore.lean` (5/5 checkers PASS, `0` warnings) | `4adab76` | `leanprover/lean4:v4.35.0` |

## Joint `Find-All` Plan

Pair `FindAllJohnson*.lean` + `FindAllOracleSlots.lean` with the non-decomposed parallel Johnson Bose–Mesner bounds
using the already-verified limiting-program operator-norm / rational-Schur layer in `JointFindAllCore.lean`:

- Across all **110 open `k >= 2` cells** (`45` with $2 \le k \le m/2$, `55` with $m \ge 2, k \ge m$, `10` with $m = 1$),
  256-bit FLINT Arb certifies both primal (uniform zero-`sqrt` $\varepsilon$-slack Sturm/Cholesky across all `100` multi-slot cells)
  and dual bounds for the limiting Johnson program on all `110 / 110` cells (median $k \ge m$ certification gap `0.044%`, max `3.59%`).
- Conditional on the link to Google's finite-$N$ cost model, the limiting non-decomposed Johnson bounds strictly exceed
  the maximum of the applicable `allB`/`allC`/`allD` floors on **`80 / 110`** cells (`62 / 110` by `> +1%`, `43 / 110` by `> +5%`;
  `26/45` in $2 \le k \le m/2$, `54/55` in $m \ge 2, k \ge m$, `0/10` improvements / `10/10` ties at $m = 1$),
  lifting cells within `10%` of the best known algorithmic upper bound from `33` to **`64`** (within `5%` from `6` to **`12`**).
- Two substantive Lean tasks remain to connect these bounds end-to-end to `SolvesFindAll`: an $m$-slot replacement
  for `hH_tel` under `HY Y σ_B`, and `HY` for the generalized parity-sign Johnson potential at finite $N$.
- See `../findall_110_cells/FINDALL_110_CELLS_COMPARISON.md` and `../findall_110_cells/LEAN_UPGRADE_PLAN_FINDALL.md` for full details.
