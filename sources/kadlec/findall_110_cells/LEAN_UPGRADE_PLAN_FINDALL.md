# Formalizing the Non-Decomposed Parallel Johnson Bound on Top of `FindAllJohnson*.lean`

This note outlines a concrete, modular path to pair Marlon Moenius's Lean 4.35.0 Johnson-scheme formalization in
`doubleMcyber/quantum-specs` (`LowerBounds/Grover/FindAllJohnson*.lean`, commit `9274200`) with
Robert Kadlec's non-decomposed parallel Johnson Bose–Mesner bounds (`PARALLEL_ADVERSARY_REPORT.md`),
targeting the **80 of 110 open `k >= 2` cells** (`26/45` in $2 \le k \le m/2$ and `54/55` in $m \ge 2, k \ge m$)
where the asymptotic non-decomposed Johnson bound strictly beats `max(relCost_floor_allB, relCost_floor_allC, relCost_floor_allD)`
(by up to `+33.43%` at `(128, 64)` and `+32.04%` at `(1024, 512)`, lifting `(1024, 512)` from `0.019894` to `0.026269` in 256-bit Arb,
within `1.90%` of the external `0.026769` 14-filter Kraus upper-bound reference from prior benchmark work — note: not proved in `findall_bridge/`).

> **Status update:** Both remaining Lean tasks outlined below have now been completed unconditionally against `SolvesFindAll` in `../lean/findall_bridge/` (`FindAllLapR.lean`, `FindAllGeneralHY.lean`, `FindAllGeneralFloor.lean`, `FindAllConcreteCells.lean`, 39 five-checker-verified targets, including concrete floors at `(4, 4)`, `(16, 16)`, and `(1024, 512)` at `> 0.026229`).

## Already Verified in Lean 4.35.0 (`../lean/JointFindAllCore.lean`)

To de-risk the limiting-program operator-norm and certification layer immediately, `../lean/JointFindAllCore.lean`
(**5 / 5 checkers PASS**, `0` warnings, `0` `sorry`, strictly `[Classical.choice, Quot.sound, propext]`,
see `../verification/README.md`) formalizes 15 zero-spectral-theory theorems for the **limiting tridiagonal Johnson program**
*(note: this file certifies the limiting tridiagonal program only and does not yet touch Google's finite-$N$ `SolvesFindAll` specification)*:

1. **Simultaneous sign-gauge removal (`signGauge_tridiag_apply`, `signGauge_tridiag_sqNorm`):**
   one global orthogonal sign sequence $\gamma_0 = 1, \gamma_{r+1} = \gamma_r \cdot \mathrm{signNZ}(c_r)$ (with $\mathrm{signNZ}(0) = 1$)
   conjugates every shifted tridiagonal block $T_s^{(a, b)}(c)$ into $T_s^{(a, b)}(|c|)$ simultaneously.
2. **Non-spectral block dominance for all `(m, k)` (`tridiag_entrywise_norm_le`, `all_mk_block_dominance`):**
   for all $m, k \ge 1$, $s \le m$, $a \ge 0$ (including $k > m/2$), every $(s, a, b)$ block is entrywise dominated
   by the $(m, 0, a+b)$ block, yielding $\|T_s^{(a, b)}(c) x\|_2^2 \le \|T_m^{(0, a+b)}(|c|)\,|x|\|_2^2$ without Perron–Frobenius.
3. **Weighted Schur's test & exact dimerization (`schur_test_tridiag_quad`, `schur_test_tridiag_l2`, `dimer_tridiag_l2_le_one`):**
   elementary Cauchy–Schwarz / AM-GM proofs certifying $\|T(y)\|_{\mathrm{op}} \le M$ from any positive vertex weights $w > 0$,
   plus the disjoint-edge dimer corollary ($y_t y_{t+1} = 0 \wedge |y_t| \le 1 \Rightarrow \|T(y)\|_{\mathrm{op}} \le 1$).
4. **Square-root-free rational Schur certificate & concrete `(4, 4)` multi-block witness (`rational_schur_tridiag_l2`, `cell_4_4_all_blocks_norm_le_one`, `cell_4_4_strict_beats_allC`):**
   setting the multiplicative vertex ratio $w_{t+1}/w_t = \mu_t \sqrt{(m-t)/(t+1)}$ cancels every $\sqrt{(t+1)(m-t)}$ spin weight,
   reducing Schur row certification to the **purely rational** check
   $$\frac{|c_{d+i-1}|\, i}{\mu_{i-1}} + |c_{d+i}|\, (m - i)\, \mu_i \le M.$$
   At `(4, 4)` (the worst-case cell in Moenius's floor table), `cell_4_4_all_blocks_norm_le_one` certifies all $(s, a, b)$ blocks
   via `norm_num`, and `cell_4_4_strict_beats_allC` proves a strict **`> +14.54%`** gain over `relCost_floor_allC = 1 / pi`.
5. **Closed-form `(2, 2)` limiting Johnson ceiling vs. `allD` (`cell_2_2_johnson_opt_le`, `cell_2_2_johnson_opt_attained`, `cell_2_2_strict_separation`):**
   proves that over all signed $(c_0, c_1)$ with $2(c_0^2 + c_1^2) \le 1$, the limiting Johnson optimum is $\sqrt{3}/4$ (attained),
   and after canceling the common $1/H_{1/2}(2)$ factor, $\sqrt{6}/\pi < 1/2 + 1/\pi$, showing `allD` exceeds the optimum of the
   limiting Johnson Bose–Mesner program at `(2, 2)`.
6. **Abstract $\varepsilon$-transfer & asymptotic quantifier bridge (`uniform_finite_N_transfer`, `asymptotic_relCost_le_of_eps`):**
   abstract lemmas whose finite-$N$ hypotheses remain to be instantiated from the concrete oracle/Johnson blocks.

## Where the `1 / m` Factor Is Currently Lost in `quantum-specs`

In `LowerBounds/Grover/FindAllOracleSlots.lean`:
- `hH_tel` decomposes one synchronous $m$-slot oracle call $O_{S, m}$ into $m$ sequential 1-slot calls via the
  triangle inequality (`gramY Y` drops by at most $m$ times the 1-slot bound).
- `hH_multi_scaled` then scales the potential by $Y / m$, yielding `relCost_floor_allC = (2 / pi) / sqrt(m)`.

## Two Remaining Lean Tasks

With the limiting-program algebraic/Schur layer already proved in `JointFindAllCore.lean`, **two substantive Lean tasks remain**
to connect these bounds end-to-end to Google's `SolvesFindAll` specification:

1. **Task 1 — Non-decomposed $m$-slot replacement for `hH_tel` under `HY Y σ_B`:**
   - Replace the $m$-step telescoping triangle inequality `hH_tel` in `FindAllOracleSlots.lean` with a single-step
     synchronous $m$-slot Gram-drop bound over orthogonal joint-address sectors, where the oracle acts via
     **parity signs** $\sigma_B(S) = (-1)^{|S \cap B|}$ (matching `FindAllOracleSlots.lean`'s existing `HY Y σ` directly).

2. **Task 2 — Finite-$N$ `HY` block bound for the generalized parity-sign Johnson potential:**
   - Generalize `FindAllJohnsonPotential.lean` from uniform `jdelta` to nonnegative gap weights $c : \mathrm{Fin}\, k \to \mathbb{R}_{\ge 0}$
     (retaining existing `FindAllBlockPoly.lean` / `FindAllJohnson.lean` eigenspace orthogonality).
   - Re-derive the finite-$N$ $S_B \times S_{B^c}$ block-diagonalization and finite-$N$ off-diagonal entries specifically
     for the **parity operator** $M_B^{(N)} = \Gamma(c) - \Sigma_B \Gamma(c) \Sigma_B$ (same $N \to \infty$ tridiagonal limit
     as pattern disagreement, different finite-$N$ entries converging from below at rate $O(1/N)$), and bound the perturbation
     uniformly in $N \ge N_0(m, k, \delta)$.
   - Close each target cell with `all_mk_block_dominance` + `rational_schur_tridiag_l2` (scaled by $1 - \delta$ for strict
     rational slack absorbing the $O(1/N)$ finite-$N$ perturbation) + `asymptotic_relCost_le_of_eps` into `RelCostFloorAllC` / `SolvesFindAll`.
   - For rapid prototyping on $2 \le k \le m/2$, skipped-vertex `{0, 1}` dimerization (`dimer_tridiag_l2_le_one`)
     already achieves `100%` of OPT for odd $k \le m/2$ and `99.88%` of OPT at `(1024, 512)` with $\mu \equiv 1$.
