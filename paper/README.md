# Adaptive Parallel Quantum Search: Sharp Find-Any Optimality and Unconditional Find-All Lower Bounds

> **PRE-RELEASE NOTICE:** This local staging bundle is prepared for co-author review and explicit sign-off by **Marlon Moenius** (first and corresponding author) before any public Zenodo DOI is minted.

## Contents

- `main.pdf` — 34-page compiled v4 manuscript (incorporating Marlon Moenius's Theorem 11 & Proposition 12, five-checker verification of `JohnsonSupremum.lean`, and all post-audit refinements) with 3 vector figures in standard LaTeX formatting (0 LaTeX/hyperref/package warnings, 0 undefined references, 0 overfull hboxes).
- `main.tex` — pure-ASCII LaTeX source (compiles cleanly with Tectonic, XeLaTeX, or pdfLaTeX).
- `figures/` — colorblind-safe vector PDF figures (`fig1_findany_landscape.pdf`, `fig2_findall_110_heatmap.pdf`, `fig3_spectral_dimer_1024_512.pdf`) so `main.tex` compiles standalone from this archive.
- `arb_110_cells/` — complete standalone 256-bit FLINT Arb certification package for all 110 open `k >= 2` cells:
  - `verify_110_cells_arb.py` — zero-optimizer trusted-base verifier (requires ONLY Python 3 + `python-flint`; divides all 45 low-density Sturm-checked floors by `1 + 10^-12` so all 110 primal floors are strictly Arb-only, evaluates all outward-safe 6-decimal roundings and threshold counts via decided 256-bit Arb inequalities, and asserts every count in ~1.7 seconds).
  - `check_c44_finite_N.py` — zero-dependency stdlib script reproducing the finite-$N$ dominant block norms of unscaled $c_{44}$ (`1.0656` at $N=10$ down to `1.0280` at $N=18$, and still above $1$ at $N=20, 30, 50$) via floating-point Jacobi eigendecompositions of the exact $S_B \times S_{B^c}$ ladder matrices of Appendix B.3.
  - `arb_110_witnesses.json` — complete per-cell witnesses (10 one-slot, 45 balanced intervals `[L, R]`, 55 multi-block primal vectors `c` + active nonnegative LP dual cuts).
  - `google_grid_relcost.json` — all 110 exact rational `gridRelCost` fractions from `formal-quantum-computation`.
  - `low_density_45_intervals.json` — the 45 balanced intervals `[L, R]`.
  - `generate_110_witnesses_arb.py` — full witness generator (SciPy/NumPy/HiGHS, outside trusted base).
  - `arb_110_verified_report.json` — verifier output confirming 110/110 cells pass, `80/110` improvements, `62 > 1%`, `43 > 5%`, `20` strict `allD` separations, `33 -> 64` (>=90%) and `6 -> 12` (>=95%) under both best-UB and pure-Google baselines.
- `.zenodo.json` — draft Zenodo deposit metadata.
- `SHA256SUMS.txt` — cryptographic SHA-256 manifest of every file in this staging bundle.

## Quick Verification

```bash
pip install python-flint
python arb_110_cells/verify_110_cells_arb.py
python arb_110_cells/check_c44_finite_N.py
```

Expected runtime: ~2 seconds (`ALL 110/110 CELLS INDEPENDENTLY VERIFIED AND ASSERTED IN PURE 256-BIT FLINT ARB!`).

## Lean 4 Verification Pins

All Lean 4.35.0 sources and five-checker verification receipts (`lean`, `leanchecker`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`) are pinned in `doubleMcyber/grover-search-joint`, with `lean/moenius_findall/` at `6542bb9f01f94ba843f1fa1f7336187af6b6fe49` (receipts in `5f44095251e67a0a8cab0a8fd8cbaa429c827ca3`), `lean/moenius_supremum/` (`JohnsonSupremum.lean`, 25 targets) at `fbff3aa1a9468f1e865cc3f5b3b28eed37a7df4e` (receipts in `2c0903d02e2771cc9d50d60e829ce3c93498a2f6`), and `sources/kadlec/lean/findall_bridge/` finalized at `b9c852e960d8138044a6e99edc90564cd3f9e2ae`.
