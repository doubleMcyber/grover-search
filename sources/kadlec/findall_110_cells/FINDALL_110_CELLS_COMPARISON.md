# Complete 110-Cell Open `GroverFindAll` ($k \ge 2$) Comparison: Limiting Non-Decomposed Johnson Program vs. Moenius Lean Floors & Certified Algorithmic Upper Bounds

**Generated from pinned artifacts:**
- Google DeepMind certified algorithmic `gridRelCost(m, k)`: `formal-quantum-computation` (`discoveries`, commit `a88de8ff`, `GridRouter.lean`; exact rationals)
- Moenius Lean 4.35.0 floors (`relCost_floor_allB` for $m=1$, `allC`, `allD`): `doubleMcyber/quantum-specs` (commit `9274200`)
- Moenius 6 improved small-cell algorithmic upper bounds `(1,2), (2,2), (4,2), (8,2), (2,4), (4,4)`: Zenodo `doi:10.5281/zenodo.24730753` (v10, p. 3)
- Kadlec 14-filter coherent Kraus algorithmic upper bound at `(1024, 512)` (**externally reported prior result**, not proved in `lean/findall_bridge/` and not re-checked in this joint bundle): `Ikaro2023/quantum-lean-deepmind-benchmarks` (`v1.1.3`, Zenodo `10.5281/zenodo.24638041`, Concept DOI `10.5281/zenodo.24545552`, exact rational `26768771052 / 10^12` $\approx 0.026769$, verified by Lean + Linux comparator in that separate archive for $n \ge 80{,}000$; treated here solely as an external comparison reference, matching `OUTLINE.md` Theorem 12)
- Kadlec non-decomposed parallel Johnson Bose–Mesner analysis: `Ikaro2023/grover-findall-parallel-adversary` (`V6_parallel_adversary_and_bridge/PARALLEL_ADVERSARY_REPORT.md`)
- Joint Lean 4.35.0 core lemmas for the limiting tridiagonal program (5-checker verified): `../lean/JointFindAllCore.lean`

## Notation, Definitions & Certification Tiers

- Throughout, $H_{1/2}(k) := \sum_{j=1}^k j^{-1/2}$ denotes the half-harmonic sum in Google's `GroverFindAll` normalization, so `relCost` equals the leading $\sqrt{N}$ query coefficient divided by $(\pi / 4)\, H_{1/2}(k) / \sqrt{m}$.
- **Important distinction on upper bounds:** `Arb Dual_hi` ($U_{J,\mathrm{hi}}$) upper-bounds the optimum of the **limiting Johnson Bose–Mesner program** only (not algorithmic query complexity). Every coverage ratio below compares the combined lower bound against the **algorithmic upper bound** $U_{\mathrm{alg},\mathrm{hi}}$ (Google / Moenius / Kadlec) using outward-safe `L_lo / U_alg_hi`.
- **Relative Johnson-optimization certification gap:** defined in this table as $(U_{J,\mathrm{hi}} / L_{J,\mathrm{lo}} - 1) \times 100\%$.
- **Tier 1 (Lean 4.35.0, 5-checker verified in this joint bundle):** Moenius's `allB`/`allC`/`allD` floors (`quantum-specs@9274200`), Moenius's `lean/moenius_findall/` (`FindAllParityFloor`, unconditional `(2, 2)` and `(4, 4)`), the limiting-program algebraic/Schur/block-dominance lemmas in `../lean/JointFindAllCore.lean`, and the general unconditional finite-$N$ bridge + concrete cell floors in `../lean/findall_bridge/` (which prove the general `relCost_floor_general_johnson` / `relCost_floor_dimer_unconditional` theorems and concrete strict floors at `(4, 4)` `> +14.54%` over `allC`, `(16, 16)` `> +17.74%` over `allC`, and `(1024, 512)` `> 26229/1000000 = 0.026229`).
- **External algorithmic upper-bound references (not proved or re-checked inside `lean/findall_bridge/`):** Google DeepMind's `gridRelCost` (`formal-quantum-computation@a88de8ff`), Moenius's 6 small-cell upper bounds (`doi:10.5281/zenodo.24730753`), and Kadlec's prior `0.026769` (`26768771052 / 10^12`) 14-filter upper bound at `(1024, 512)` (`Ikaro2023/quantum-lean-deepmind-benchmarks` `v1.1.3`, Zenodo `10.5281/zenodo.24638041`, Concept DOI `10.5281/zenodo.24545552`, verified by Lean + Linux comparator in that separate archive; treated here solely as an external comparison reference).
- **Tier 2 (Values of the limiting Johnson program, certified in 256-bit FLINT Arb):** The general finite-$N$ bridge connecting any valid limiting-program certificate to Google's `SolvesFindAll` specification is now proved unconditionally in `../lean/findall_bridge/`; the table below lists the 256-bit FLINT Arb limiting-program primal/dual enclosures across all 110 cells (where individual cells beyond `(4, 4)`, `(16, 16)`, and `(1024, 512)` have not yet been individually instantiated as concrete Lean theorems, and concrete Lean witnesses can sit slightly below the Arb optimum — e.g. `0.026229` dimer witness vs. `0.026269` balanced-interval Arb optimum at `(1024, 512)`):
  - **Uniform primal certification across all `100` multi-slot cells (`45` with $2 \le k \le m/2$ + `55` with $m \ge 2, k \ge m$):** every cell's primal lower bound `L_lo` is certified in 256-bit FLINT Arb via the exact zero-`sqrt` $\varepsilon$-slack Sturm/Cholesky recurrence $d_0 = M, \, d_{t+1} = M - c_{b+t}^2 (t+1)(m-t) / d_t$ checking strictly positive lower ball endpoints $d > 0$ across all $L_b + 1$ pivots for every block $b = 0, \dots, k-1$ (since $D T D = -T$ with $D = \mathrm{diag}(1, -1, 1, \dots)$, $M I - T \succ 0$ implies $\|T\|_{\mathrm{op}} < M$). The identical point vector $c$ is used for both the Sturm check and the primal objective.
  - **Dual certification of the limiting Johnson program across all `100` multi-slot cells (for $c \ge 0$, relying on the simultaneous sign-gauge lemma):** on the `45` $2 \le k \le m/2$ cells, 256-bit Arb encloses the analytic zero-duality-gap `[L, R]` dual bound (max Arb primal-dual gap $< 10^{-9}\%$); on the `55` $m \ge 2, k \ge m$ cells, nonnegative LP dual multipliers ($\alpha_j, \beta_r \ge 0$) are evaluated in 256-bit Arb on full unsparsified vectors $v_j$ (`s_r > 0` strictly asserted, $u_r$ maximized over valid $0 \le t \le \min(r, m-1)$), yielding median certification gap **`0.044%`** and max **`3.59%`** at `(1024, 1024)`.
  - **Single-slot `m = 1` (`10` cells):** exact limiting 1-slot Johnson optimum is $2/\pi$ (`0/10` improvements; `10/10` ties with `allB`; Moenius's direct `(1, 2)` bracket is tighter than Johnson).

## Headline Summary (Partition: `45 + 55 + 10 = 110` Open $k \ge 2$ Cells)

- **256-bit FLINT Arb certified limiting Johnson bounds (primal `L_lo` & dual `U_J_hi`):** **`110 / 110`** (uniform zero-`sqrt` $\varepsilon$-slack Sturm primal check across all `100` multi-slot cells)
- **Cells strictly exceeding the maximum of the applicable `allB`, `allC`, `allD` floors (`L_J_lo > max B_hi`):** **`80 / 110`** (`26/45` in $2 \le k \le m/2$; `54/55` in $m \ge 2, k \ge m$, every cell except `(2, 2)`; `0/10` improvements / `10/10` ties at $m = 1$) — of which **`62 / 110` exceed `+1%`** and **`43 / 110` exceed `+5%`**
- **Cells where `allD` strictly exceeds the optimum of the limiting Johnson program (`U_J_hi < allD_lo` in 256-bit Arb):** **`20 / 110`** (all $k = 2, m \ge 2$, plus $(16, 4)..(1024, 4)$ and $(256, 8)..(1024, 8)$)
- **Worst-case outward-safe ratio vs. Google certified `gridRelCost`:** lifted from **`64.83%`** at `(4, 4)` to **`71.52%`** at `(2, 4)`
- **Tightest asymptotic coefficient comparison (`L_lo / U_alg_hi`):** **`(1024, 512)` at `≈ 98.13%`** (`0.026268818`, rounded `0.026269`, 256-bit Arb value of the limiting Johnson optimum vs. externally reported `0.026769` 14-filter upper bound, gap `≈ 1.90%`). The unconditional 5-checker-verified Lean theorem `FindAllConcreteCells.relCost_floor_1024_512_unconditional` uses the simpler mixed-parity dimer witness `ind1024_512` and certifies **`26229 / 1000000 < F.relCost 1024 512`** (`> 0.026229`, `+31.84%` over `allC`, `≈ 99.85%` of the `0.026268818` Arb value, and `≈ 97.98%` of the externally reported `0.026769` upper bound).
- **Cells whose combined floor is within `10%` of the best known algorithmic upper bound (`L_lo / U_alg_hi >= 90%`):** **`33 -> 64`** (out of 110)
- **Cells whose combined floor is within `5%` of the best known algorithmic upper bound (`L_lo / U_alg_hi >= 95%`):** **`6 -> 12`** (out of 110; includes `(4, 512)` in $k > m$ at `95.15%`)
- **Diagonal $k = m$ note:** among $m \le 512$, the gain over `allC` is largest at `(16, 16)` (`+17.75%`, gap `0.001%`), strictly exceeding `(32, 32)`..`(512, 512)` (e.g., `(32, 32)` is certified in `+17.36%..+17.41%`, `(512, 512)` in `+15.02%..+16.27%`); `(1024, 1024)` is currently certified only to `+14.65%..+18.77%` (`gap 3.59%`).

## Full 110-Cell Table (`k >= 2`, Outward-Safe 256-bit Arb Enclosures)

| `(m, k)` | Regime | Best Alg. UB `U_alg` (`src`) | Moenius LB (`win`) | Johnson Arb `L_lo` | Johnson Arb `U_J_hi` | Gain vs. Moen | Safe `Comb / U_alg` | Certificate |
|---|---|---:|---:|---:|---:|---:|---:|---|
| `(1, 2)` | `m=1` | `0.759331` (Moenius) | `0.636620` (allB) | `0.636620` | `0.636620` | +0.00% | `83.84%` | `exact_1slot_arb` |
| `(1, 4)` | `m=1` | `0.719206` (Google) | `0.636620` (allB) | `0.636620` | `0.636620` | +0.00% | `88.52%` | `exact_1slot_arb` |
| `(1, 8)` | `m=1` | `0.692575` (Google) | `0.636620` (allB) | `0.636620` | `0.636620` | +0.00% | `91.92%` | `exact_1slot_arb` |
| `(1, 16)` | `m=1` | `0.675127` (Google) | `0.636620` (allB) | `0.636620` | `0.636620` | +0.00% | `94.30%` | `exact_1slot_arb` |
| `(1, 32)` | `m=1` | `0.664438` (Google) | `0.636620` (allB) | `0.636620` | `0.636620` | +0.00% | `95.81%` | `exact_1slot_arb` |
| `(1, 64)` | `m=1` | `0.656688` (Google) | `0.636620` (allB) | `0.636620` | `0.636620` | +0.00% | `96.94%` | `exact_1slot_arb` |
| `(1, 128)` | `m=1` | `0.656425` (Google) | `0.636620` (allB) | `0.636620` | `0.636620` | +0.00% | `96.98%` | `exact_1slot_arb` |
| `(1, 256)` | `m=1` | `0.654458` (Google) | `0.636620` (allB) | `0.636620` | `0.636620` | +0.00% | `97.27%` | `exact_1slot_arb` |
| `(1, 512)` | `m=1` | `0.652755` (Google) | `0.636620` (allB) | `0.636620` | `0.636620` | +0.00% | `97.53%` | `exact_1slot_arb` |
| `(1, 1024)` | `m=1` | `0.651355` (Google) | `0.636620` (allB) | `0.636620` | `0.636620` | +0.00% | `97.74%` | `exact_1slot_arb` |
| `(2, 2)` | `k=m` | `0.638996` (Moenius) | `0.479355` (allD) | `0.456736` | `0.456736` | -4.72% | `75.02%` | `multiblock_arb_schur(gap=0.00%)` |
| `(2, 4)` | `k>m` | `0.634063` (Moenius) | `0.450158` (allC) | `0.454639` | `0.454639` | **+1.00%** | `71.70%` | `multiblock_arb_schur(gap=0.00%)` |
| `(2, 8)` | `k>m` | `0.587190` (Google) | `0.450158` (allC) | `0.453146` | `0.453146` | **+0.66%** | `77.17%` | `multiblock_arb_schur(gap=0.00%)` |
| `(2, 16)` | `k>m` | `0.553123` (Google) | `0.450158` (allC) | `0.452153` | `0.452153` | **+0.44%** | `81.75%` | `multiblock_arb_schur(gap=0.00%)` |
| `(2, 32)` | `k>m` | `0.524681` (Google) | `0.450158` (allC) | `0.451504` | `0.451505` | **+0.30%** | `86.05%` | `multiblock_arb_schur(gap=0.00%)` |
| `(2, 64)` | `k>m` | `0.506001` (Google) | `0.450158` (allC) | `0.451074` | `0.451082` | **+0.20%** | `89.14%` | `multiblock_arb_schur(gap=0.00%)` |
| `(2, 128)` | `k>m` | `0.492761` (Google) | `0.450158` (allC) | `0.450789` | `0.450796` | **+0.14%** | `91.48%` | `multiblock_arb_schur(gap=0.00%)` |
| `(2, 256)` | `k>m` | `0.483770` (Google) | `0.450158` (allC) | `0.450493` | `0.450649` | **+0.07%** | `93.12%` | `multiblock_arb_schur(gap=0.03%)` |
| `(2, 512)` | `k>m` | `0.484442` (Google) | `0.450158` (allC) | `0.450348` | `0.450518` | **+0.042%** | `92.96%` | `multiblock_arb_schur(gap=0.04%)` |
| `(2, 1024)` | `k>m` | `0.480440` (Google) | `0.450158` (allC) | `0.450167` | `0.451892` | **+0.002%** | `93.70%` | `multiblock_arb_schur(gap=0.38%)` |
| `(4, 2)` | `k<=m/2_exact` | `0.559505` (Moenius) | `0.479355` (allD) | `0.402803` | `0.402803` | -15.97% | `85.67%` | `sturm_exact_arb_[0,2]` |
| `(4, 4)` | `k=m` | `0.470585` (Moenius) | `0.318310` (allC) | `0.364778` | `0.364778` | **+14.60%** | `77.52%` | `multiblock_arb_schur(gap=0.00%)` |
| `(4, 8)` | `k>m` | `0.438704` (Google) | `0.318310` (allC) | `0.343691` | `0.343691` | **+7.97%** | `78.34%` | `multiblock_arb_schur(gap=0.00%)` |
| `(4, 16)` | `k>m` | `0.403543` (Google) | `0.318310` (allC) | `0.333506` | `0.333507` | **+4.77%** | `82.64%` | `multiblock_arb_schur(gap=0.00%)` |
| `(4, 32)` | `k>m` | `0.379249` (Google) | `0.318310` (allC) | `0.327812` | `0.327813` | **+2.99%** | `86.44%` | `multiblock_arb_schur(gap=0.00%)` |
| `(4, 64)` | `k>m` | `0.363331` (Google) | `0.318310` (allC) | `0.324421` | `0.324432` | **+1.92%** | `89.29%` | `multiblock_arb_schur(gap=0.00%)` |
| `(4, 128)` | `k>m` | `0.352007` (Google) | `0.318310` (allC) | `0.322342` | `0.322351` | **+1.27%** | `91.57%` | `multiblock_arb_schur(gap=0.00%)` |
| `(4, 256)` | `k>m` | `0.346240` (Google) | `0.318310` (allC) | `0.320913` | `0.321031` | **+0.82%** | `92.69%` | `multiblock_arb_schur(gap=0.04%)` |
| `(4, 512)` | `k>m` | `0.336354` (Google) | `0.318310` (allC) | `0.320054` | `0.320173` | **+0.55%** | `95.15%` | `multiblock_arb_schur(gap=0.04%)` |
| `(4, 1024)` | `k>m` | `0.340912` (Google) | `0.318310` (allC) | `0.319327` | `0.319763` | **+0.32%** | `93.67%` | `multiblock_arb_schur(gap=0.14%)` |
| `(8, 2)` | `k<=m/2_exact` | `0.535458` (Moenius) | `0.479355` (allD) | `0.386012` | `0.386012` | -19.47% | `89.52%` | `sturm_exact_arb_[0,2]` |
| `(8, 4)` | `k<=m/2_exact` | `0.394479` (Google) | `0.293885` (allD) | `0.297858` | `0.297858` | **+1.35%** | `75.51%` | `sturm_exact_arb_[0,4]` |
| `(8, 8)` | `k=m` | `0.331235` (Google) | `0.225079` (allC) | `0.263439` | `0.263439` | **+17.04%** | `79.53%` | `multiblock_arb_schur(gap=0.00%)` |
| `(8, 16)` | `k>m` | `0.295827` (Google) | `0.225079` (allC) | `0.246971` | `0.246972` | **+9.73%** | `83.48%` | `multiblock_arb_schur(gap=0.00%)` |
| `(8, 32)` | `k>m` | `0.273809` (Google) | `0.225079` (allC) | `0.237976` | `0.237976` | **+5.73%** | `86.91%` | `multiblock_arb_schur(gap=0.00%)` |
| `(8, 64)` | `k>m` | `0.259572` (Google) | `0.225079` (allC) | `0.232979` | `0.232987` | **+3.51%** | `89.75%` | `multiblock_arb_schur(gap=0.00%)` |
| `(8, 128)` | `k>m` | `0.250365` (Google) | `0.225079` (allC) | `0.230083` | `0.230093` | **+2.22%** | `91.90%` | `multiblock_arb_schur(gap=0.00%)` |
| `(8, 256)` | `k>m` | `0.245114` (Google) | `0.225079` (allC) | `0.228251` | `0.228352` | **+1.41%** | `93.12%` | `multiblock_arb_schur(gap=0.04%)` |
| `(8, 512)` | `k>m` | `0.246055` (Google) | `0.225079` (allC) | `0.227122` | `0.228051` | **+0.91%** | `92.31%` | `multiblock_arb_schur(gap=0.41%)` |
| `(8, 1024)` | `k>m` | `0.242252` (Google) | `0.225079` (allC) | `0.226134` | `0.226656` | **+0.47%** | `93.35%` | `multiblock_arb_schur(gap=0.23%)` |
| `(16, 2)` | `k<=m/2_exact` | `0.538375` (Google) | `0.479355` (allD) | `0.379088` | `0.379088` | -20.92% | `89.04%` | `sturm_exact_arb_[0,2]` |
| `(16, 4)` | `k<=m/2_exact` | `0.366972` (Google) | `0.293885` (allD) | `0.278237` | `0.278237` | -5.32% | `80.08%` | `sturm_exact_arb_[0,4]` |
| `(16, 8)` | `k<=m/2_exact` | `0.262315` (Google) | `0.187195` (allD) | `0.214097` | `0.214097` | **+14.37%** | `81.62%` | `sturm_exact_arb_[0,6]` |
| `(16, 16)` | `k=m` | `0.222298` (Google) | `0.159155` (allC) | `0.187409` | `0.187410` | **+17.75%** | `84.31%` | `multiblock_arb_schur(gap=0.00%)` |
| `(16, 32)` | `k>m` | `0.199890` (Google) | `0.159155` (allC) | `0.174689` | `0.174689` | **+9.76%** | `87.39%` | `multiblock_arb_schur(gap=0.00%)` |
| `(16, 64)` | `k>m` | `0.186583` (Google) | `0.159155` (allC) | `0.168037` | `0.168098` | **+5.58%** | `90.06%` | `multiblock_arb_schur(gap=0.04%)` |
| `(16, 128)` | `k>m` | `0.178585` (Google) | `0.159155` (allC) | `0.164444` | `0.164516` | **+3.32%** | `92.08%` | `multiblock_arb_schur(gap=0.04%)` |
| `(16, 256)` | `k>m` | `0.173745` (Google) | `0.159155` (allC) | `0.162173` | `0.163955` | **+1.90%** | `93.34%` | `multiblock_arb_schur(gap=1.10%)` |
| `(16, 512)` | `k>m` | `0.170812` (Google) | `0.159155` (allC) | `0.160863` | `0.166143` | **+1.07%** | `94.18%` | `multiblock_arb_schur(gap=3.28%)` |
| `(16, 1024)` | `k>m` | `0.172398` (Google) | `0.159155` (allC) | `0.159737` | `0.161042` | **+0.37%** | `92.66%` | `multiblock_arb_schur(gap=0.82%)` |
| `(32, 2)` | `k<=m/2_exact` | `0.524596` (Google) | `0.479355` (allD) | `0.375919` | `0.375919` | -21.58% | `91.38%` | `sturm_exact_arb_[0,2]` |
| `(32, 4)` | `k<=m/2_exact` | `0.356512` (Google) | `0.293885` (allD) | `0.270617` | `0.270617` | -7.92% | `82.43%` | `sturm_exact_arb_[0,4]` |
| `(32, 8)` | `k<=m/2_exact` | `0.240097` (Google) | `0.187195` (allD) | `0.197434` | `0.197434` | **+5.47%** | `82.23%` | `sturm_exact_arb_[0,8]` |
| `(32, 16)` | `k<=m/2_exact` | `0.175574` (Google) | `0.122796` (allD) | `0.151540` | `0.151540` | **+23.41%** | `86.31%` | `sturm_exact_arb_[2,14]` |
| `(32, 32)` | `k=m` | `0.150236` (Google) | `0.112540` (allC) | `0.132081` | `0.132132` | **+17.36%** | `87.92%` | `multiblock_arb_schur(gap=0.04%)` |
| `(32, 64)` | `k>m` | `0.136635` (Google) | `0.112540` (allC) | `0.122768` | `0.123109` | **+9.09%** | `89.85%` | `multiblock_arb_schur(gap=0.28%)` |
| `(32, 128)` | `k>m` | `0.128510` (Google) | `0.112540` (allC) | `0.118173` | `0.118465` | **+5.01%** | `91.96%` | `multiblock_arb_schur(gap=0.25%)` |
| `(32, 256)` | `k>m` | `0.124910` (Google) | `0.112540` (allC) | `0.115560` | `0.116370` | **+2.68%** | `92.52%` | `multiblock_arb_schur(gap=0.70%)` |
| `(32, 512)` | `k>m` | `0.121373` (Google) | `0.112540` (allC) | `0.113751` | `0.115994` | **+1.08%** | `93.72%` | `multiblock_arb_schur(gap=1.97%)` |
| `(32, 1024)` | `k>m` | `0.122445` (Google) | `0.112540` (allC) | `0.112824` | `0.115794` | **+0.25%** | `92.14%` | `multiblock_arb_schur(gap=2.63%)` |
| `(64, 2)` | `k<=m/2_exact` | `0.517203` (Google) | `0.479355` (allD) | `0.374400` | `0.374400` | -21.89% | `92.68%` | `sturm_exact_arb_[0,2]` |
| `(64, 4)` | `k<=m/2_exact` | `0.349064` (Google) | `0.293885` (allD) | `0.267199` | `0.267199` | -9.08% | `84.19%` | `sturm_exact_arb_[0,4]` |
| `(64, 8)` | `k<=m/2_exact` | `0.231927` (Google) | `0.187195` (allD) | `0.191111` | `0.191111` | **+2.09%** | `82.40%` | `sturm_exact_arb_[0,8]` |
| `(64, 16)` | `k<=m/2_exact` | `0.159525` (Google) | `0.122796` (allD) | `0.138853` | `0.138853` | **+13.08%** | `87.04%` | `sturm_exact_arb_[2,14]` |
| `(64, 32)` | `k<=m/2_exact` | `0.118706` (Google) | `0.082312` (allD) | `0.106702` | `0.106702` | **+29.63%** | `89.89%` | `sturm_exact_arb_[4,28]` |
| `(64, 64)` | `k=m` | `0.102355` (Google) | `0.079577` (allC) | `0.092642` | `0.093178` | **+16.42%** | `90.51%` | `multiblock_arb_schur(gap=0.58%)` |
| `(64, 128)` | `k>m` | `0.093845` (Google) | `0.079577` (allC) | `0.086215` | `0.086765` | **+8.34%** | `91.87%` | `multiblock_arb_schur(gap=0.64%)` |
| `(64, 256)` | `k>m` | `0.089475` (Google) | `0.079577` (allC) | `0.083039` | `0.083726` | **+4.35%** | `92.81%` | `multiblock_arb_schur(gap=0.83%)` |
| `(64, 512)` | `k>m` | `0.088635` (Google) | `0.079577` (allC) | `0.081377` | `0.081934` | **+2.26%** | `91.81%` | `multiblock_arb_schur(gap=0.68%)` |
| `(64, 1024)` | `k>m` | `0.087123` (Google) | `0.079577` (allC) | `0.080074` | `0.081666` | **+0.62%** | `91.91%` | `multiblock_arb_schur(gap=1.99%)` |
| `(128, 2)` | `k<=m/2_exact` | `0.513145` (Google) | `0.479355` (allD) | `0.373657` | `0.373657` | -22.05% | `93.42%` | `sturm_exact_arb_[0,2]` |
| `(128, 4)` | `k<=m/2_exact` | `0.337945` (Google) | `0.293885` (allD) | `0.265575` | `0.265575` | -9.63% | `86.96%` | `sturm_exact_arb_[0,4]` |
| `(128, 8)` | `k<=m/2_exact` | `0.228384` (Google) | `0.187195` (allD) | `0.188294` | `0.188294` | **+0.59%** | `82.45%` | `sturm_exact_arb_[0,8]` |
| `(128, 16)` | `k<=m/2_exact` | `0.153706` (Google) | `0.122796` (allD) | `0.134087` | `0.134087` | **+9.20%** | `87.24%` | `sturm_exact_arb_[2,14]` |
| `(128, 32)` | `k<=m/2_exact` | `0.107567` (Google) | `0.082312` (allD) | `0.097437` | `0.097437` | **+18.37%** | `90.58%` | `sturm_exact_arb_[4,28]` |
| `(128, 64)` | `k<=m/2_exact` | `0.081068` (Google) | `0.056270` (allC) | `0.075080` | `0.075080` | **+33.43%** | `92.61%` | `sturm_exact_arb_[8,56]` |
| `(128, 128)` | `k=m` | `0.070568` (Google) | `0.056270` (allC) | `0.065149` | `0.065633` | **+15.78%** | `92.32%` | `multiblock_arb_schur(gap=0.74%)` |
| `(128, 256)` | `k>m` | `0.064888` (Google) | `0.056270` (allC) | `0.060700` | `0.061218` | **+7.87%** | `93.55%` | `multiblock_arb_schur(gap=0.85%)` |
| `(128, 512)` | `k>m` | `0.063399` (Google) | `0.056270` (allC) | `0.058503` | `0.059267` | **+3.97%** | `92.28%` | `multiblock_arb_schur(gap=1.31%)` |
| `(128, 1024)` | `k>m` | `0.062336` (Google) | `0.056270` (allC) | `0.057092` | `0.058440` | **+1.46%** | `91.59%` | `multiblock_arb_schur(gap=2.36%)` |
| `(256, 2)` | `k<=m/2_exact` | `0.510887` (Google) | `0.479355` (allD) | `0.373289` | `0.373289` | -22.13% | `93.83%` | `sturm_exact_arb_[0,2]` |
| `(256, 4)` | `k<=m/2_exact` | `0.332001` (Google) | `0.293885` (allD) | `0.264783` | `0.264783` | -9.90% | `88.52%` | `sturm_exact_arb_[0,4]` |
| `(256, 8)` | `k<=m/2_exact` | `0.226741` (Google) | `0.187195` (allD) | `0.186958` | `0.186958` | -0.13% | `82.56%` | `sturm_exact_arb_[0,8]` |
| `(256, 16)` | `k<=m/2_exact` | `0.151181` (Google) | `0.122796` (allD) | `0.131969` | `0.131969` | **+7.47%** | `87.29%` | `sturm_exact_arb_[2,14]` |
| `(256, 32)` | `k<=m/2_exact` | `0.103542` (Google) | `0.082312` (allD) | `0.093978` | `0.093978` | **+14.17%** | `90.76%` | `sturm_exact_arb_[4,28]` |
| `(256, 64)` | `k<=m/2_exact` | `0.073426` (Google) | `0.056041` (allD) | `0.068437` | `0.068437` | **+22.12%** | `93.21%` | `sturm_exact_arb_[8,56]` |
| `(256, 128)` | `k<=m/2_exact` | `0.055847` (Google) | `0.039789` (allC) | `0.052861` | `0.052861` | **+32.85%** | `94.65%` | `sturm_exact_arb_[14,110]` |
| `(256, 256)` | `k=m` | `0.048827` (Google) | `0.039789` (allC) | `0.045897` | `0.046319` | **+15.35%** | `94.00%` | `multiblock_arb_schur(gap=0.92%)` |
| `(256, 512)` | `k>m` | `0.045375` (Google) | `0.039789` (allC) | `0.042780` | `0.043174` | **+7.52%** | `94.28%` | `multiblock_arb_schur(gap=0.92%)` |
| `(256, 1024)` | `k>m` | `0.044280` (Google) | `0.039789` (allC) | `0.041022` | `0.042030` | **+3.10%** | `92.64%` | `multiblock_arb_schur(gap=2.46%)` |
| `(512, 2)` | `k<=m/2_exact` | `0.509632` (Google) | `0.479355` (allD) | `0.373106` | `0.373106` | -22.17% | `94.06%` | `sturm_exact_arb_[0,2]` |
| `(512, 4)` | `k<=m/2_exact` | `0.328776` (Google) | `0.293885` (allD) | `0.264391` | `0.264391` | -10.04% | `89.39%` | `sturm_exact_arb_[0,4]` |
| `(512, 8)` | `k<=m/2_exact` | `0.221652` (Google) | `0.187195` (allD) | `0.186307` | `0.186307` | -0.47% | `84.45%` | `sturm_exact_arb_[0,8]` |
| `(512, 16)` | `k<=m/2_exact` | `0.150007` (Google) | `0.122796` (allD) | `0.130967` | `0.130967` | **+6.65%** | `87.31%` | `sturm_exact_arb_[2,14]` |
| `(512, 32)` | `k<=m/2_exact` | `0.101792` (Google) | `0.082312` (allD) | `0.092444` | `0.092444` | **+12.31%** | `90.82%` | `sturm_exact_arb_[4,28]` |
| `(512, 64)` | `k<=m/2_exact` | `0.070660` (Google) | `0.056041` (allD) | `0.065966` | `0.065966` | **+17.71%** | `93.36%` | `sturm_exact_arb_[8,56]` |
| `(512, 128)` | `k<=m/2_exact` | `0.050601` (Google) | `0.038579` (allD) | `0.048135` | `0.048135` | **+24.77%** | `95.13%` | `sturm_exact_arb_[16,112]` |
| `(512, 256)` | `k<=m/2_exact` | `0.038741` (Google) | `0.028135` (allC) | `0.037249` | `0.037249` | **+32.39%** | `96.15%` | `sturm_exact_arb_[28,222]` |
| `(512, 512)` | `k=m` | `0.034267` (Google) | `0.028135` (allC) | `0.032362` | `0.032713` | **+15.02%** | `94.44%` | `multiblock_arb_schur(gap=1.09%)` |
| `(512, 1024)` | `k>m` | `0.032270` (Google) | `0.028135` (allC) | `0.030079` | `0.030698` | **+6.91%** | `93.21%` | `multiblock_arb_schur(gap=2.06%)` |
| `(1024, 2)` | `k<=m/2_exact` | `0.508932` (Google) | `0.479355` (allD) | `0.373014` | `0.373014` | -22.18% | `94.19%` | `sturm_exact_arb_[0,2]` |
| `(1024, 4)` | `k<=m/2_exact` | `0.327024` (Google) | `0.293885` (allD) | `0.264197` | `0.264197` | -10.10% | `89.87%` | `sturm_exact_arb_[0,4]` |
| `(1024, 8)` | `k<=m/2_exact` | `0.217750` (Google) | `0.187195` (allD) | `0.185986` | `0.185986` | -0.65% | `85.97%` | `sturm_exact_arb_[0,8]` |
| `(1024, 16)` | `k<=m/2_exact` | `0.149442` (Google) | `0.122796` (allD) | `0.130478` | `0.130478` | **+6.26%** | `87.31%` | `sturm_exact_arb_[2,14]` |
| `(1024, 32)` | `k<=m/2_exact` | `0.100975` (Google) | `0.082312` (allD) | `0.091718` | `0.091718` | **+11.43%** | `90.83%` | `sturm_exact_arb_[4,28]` |
| `(1024, 64)` | `k<=m/2_exact` | `0.069454` (Google) | `0.056041` (allD) | `0.064871` | `0.064871` | **+15.76%** | `93.40%` | `sturm_exact_arb_[8,56]` |
| `(1024, 128)` | `k<=m/2_exact` | `0.048697` (Google) | `0.038579` (allD) | `0.046381` | `0.046381` | **+20.22%** | `95.25%` | `sturm_exact_arb_[16,112]` |
| `(1024, 256)` | `k<=m/2_exact` | `0.035121` (Google) | `0.026768` (allD) | `0.033899` | `0.033899` | **+26.64%** | `96.52%` | `sturm_exact_arb_[30,224]` |
| `(1024, 512)` | `k<=m/2_exact` | `0.026769` (Kadlec ext.) | `0.019894` (allC) | `0.026269` | `0.026269` | **+32.04%** | `98.13%` | `sturm_exact_arb_[58,444]` |
| `(1024, 1024)` | `k=m` | `0.024208` (Google) | `0.019894` (allC) | `0.022809` | `0.023628` | **+14.65%** | `94.22%` | `multiblock_arb_schur(gap=3.59%)` |

## Reconciliation: 256-bit Arb Limiting Optima (Table Above) vs. Unconditional Five-Checked Lean Concrete Theorems (`lean/findall_bridge/`)

| Cell | Arb Table Optimum (`L_lo`) | Unconditional Five-Checked Lean Theorem (`FindAllGeneralFloor` / `FindAllConcreteCells`) | Witness / Difference |
|---|---:|---:|---|
| `(4, 4)` | `0.364778` (`+14.60%` over `allC`) | `> 1.1454 * allC` (`> 0.364592`, `+14.54%`) | Rational Schur witness `c44` |
| `(16, 16)` | `0.187409` (`+17.75%` over `allC`) | `> 1.1774 * allC` (`> 0.187389`, `+17.74%`) | Rational pivot witness `c16NumList` (136 exact `ℕ` checks) |
| `(1024, 512)` | `0.026268818` (`0.026269` rounded, `+32.04%` over `allC`) | **`> 26229 / 1000000 = 0.026229`** (`+31.84%` over `allC`) | Simpler mixed-parity dimer witness `ind1024_512` (`≈ 99.85%` of the `0.026268818` Arb limiting-program optimum; `≈ 97.98%` of the externally reported `0.026769` upper bound, which is not proved or re-checked in this bundle) |
