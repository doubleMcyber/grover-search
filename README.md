# Adaptive Parallel Quantum Search: Sharp Find-Any Optimality and Unconditional Find-All Lower Bounds

Joint manuscript, Lean 4.35.0 formalizations, five-checker verification receipts, and standalone 256-bit FLINT Arb verifier by **Marlon Moenius** (Stanford University, corresponding author) and **Robert Kadlec** (Masaryk University).

## Repository Layout

| Path | Contents & What It Proves |
|---|---|
| [`paper/`](paper/) | Compiled 36-page manuscript (`main.pdf`), LaTeX source (`main.tex`), vector figures (`figures/`), Zenodo metadata (`.zenodo.json`), LF-pinned manifest (`SHA256SUMS.txt`), and standalone 256-bit Arb & finite-$N$ `c44` verification scripts (`arb_110_cells/`). |
| [`lean/moenius_findall/`](lean/moenius_findall/) | Self-contained Lake project (54 modules, `BUNDLE.sha256` 136/136 & `SPEC_INPUTS.sha256` 56/56): synchronous parity-sector transfer (`FindAllParity.lean`, `FindAllParityFloor.lean`) and unconditional canonical finite-representation proofs for `(2,2)` and `(4,4)` (`AsymptoticTwo.lean`, `QC22Four.lean`) directly against `SolvesFindAll`. |
| [`lean/moenius_supremum/`](lean/moenius_supremum/) | Limiting-supremum floor `JohnsonSupremum.lean` (Theorem 11(2), 25 theorems: `relCost_floor_johnson_sup`, `PJ_pos`), `AxiomAuditV3.lean`, and negative-control suite `JohnsonSupremumControls.lean`, importing `FindAllGeneralFloor`. |
| [`sources/kadlec/lean/findall_bridge/`](sources/kadlec/lean/findall_bridge/) | Four LF-pinned Lean modules (39 targets: `FindAllLapR`, `FindAllGeneralHY`, `FindAllGeneralFloor`, `FindAllConcreteCells`) proving the level-independent $R$-Laplacian perturbation theorem and unconditional master floors for all $m,k \ge 1$, plus concrete `(4,4)`, `(16,16)`, and `(1024,512)` ($r > 0.026229$) floors against `SolvesFindAll`. |
| [`sources/kadlec/lean/JointFindAllCore.lean`](sources/kadlec/lean/JointFindAllCore.lean) | Limiting-program algebraic core (15 theorems: simultaneous sign gauge, all-block dominance, strict `(2,2)` separation from `allD`). |
| [`sources/kadlec/lean/findany/`](sources/kadlec/lean/findany/) | Complete 35-module Find-Any closure: `P1Upgrade/*` (38 targets: all-positive `IsGLB = 1/2 + 1/pi`, sharpened finite-$n$ & pointwise $\ge 1$ bounds, `SubmissionBridge`) plus `Track2Grover/*` baseline. |
| [`sources/kadlec/verification/`](sources/kadlec/verification/) | Complete five-checker receipts (`lean`, `leanchecker`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`) and sanitized checker logs for all vendored and pinned upstream Lean developments. |
| [`sources/moenius_v10/`](sources/moenius_v10/) | Archived pre-merge solo v10 source (`10.5281/zenodo.24730753`), retained for provenance. |

## Pinned Toolchain & Upstream Specifications

- **Lean toolchain:** `leanprover/lean4:v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)
- **Mathlib:** `v4.35.0` (`56a005855ea17e0b0958f73ec801ae140b0a1679`)
- **Google DeepMind contract:** `google-deepmind/formal-quantum-computation` pinned at `a88de8ff65d78af564b2373088ca369dc95f6547` (byte-identical across all 64/64 Lean files of `QuantumComputation/` and `QuantumComputationSpecs/` to `main@489edc7039aa4cdded53724b39ea90e33d2c88b4`; `Grover.lean` SHA-256 `4f306c514ca117885ffbb11e894708d25cc695b5a8f5dce6c86d48182f9cf59c`).
- **Pinned upstream Find-Any / Find-All repos:**
  - `doubleMcyber/theorem-s-lean` (`c31d3895b6dbd2a0b163bf6100d77bf3ec42dbb2`)
  - `doubleMcyber/quantum-specs` (`92742002279b2049e5bb8077467ad80bb5843693`)

## Quick Replay Guide

### 1. Verify Bundle Manifest, 256-bit Arb 110-Cell Verifier & Finite-$N$ `c44` Check (~2 s)

Verify the paper manifest first (running `verify_110_cells_arb.py` afterwards rewrites `paper/arb_110_cells/arb_110_verified_report.json` with local `python_version` and `elapsed_sec`, leaving all 110 certified rows and counts identical). Requires only Python 3 and `python-flint` (zero optimizer dependencies):

```bash
(cd paper && sha256sum -c SHA256SUMS.txt)
pip install python-flint
python paper/arb_110_cells/verify_110_cells_arb.py
python paper/arb_110_cells/check_c44_finite_N.py
```

### 2. Lean 4.35.0 Builds & Axiom Audits

- **Unconditional `(2,2)` and `(4,4)` canonical package (`lean/moenius_findall/`):**
  *(Note: `lean/moenius_findall/README.md` is preserved unmodified inside the frozen `BUNDLE.sha256` manifest from before the five-checker run; completed five-checker receipts are archived in `sources/kadlec/verification/moenius_findall_6542bb9/`.)*
  ```bash
  cd lean/moenius_findall
  sha256sum -c BUNDLE.sha256
  lake build FindAllParityFloor AsymptoticTwo QC22Four
  lake env leanchecker FindAllParityFloor AsymptoticTwo QC22Four
  bash check.sh   # full axiom audit and negative-control checks
  ```
- **Clean-checkout build of `sources/kadlec/lean/findall_bridge/` & `lean/moenius_supremum/`:**
  Because neither folder duplicates a Lake manifest, build them inside a clean checkout of `doubleMcyber/quantum-specs@92742002`:
  ```bash
  git clone https://github.com/doubleMcyber/quantum-specs.git /tmp/qspecs
  git -C /tmp/qspecs checkout 92742002279b2049e5bb8077467ad80bb5843693
  cp sources/kadlec/lean/JointFindAllCore.lean /tmp/qspecs/
  cp sources/kadlec/lean/findall_bridge/*.lean /tmp/qspecs/
  cp lean/moenius_supremum/*.lean /tmp/qspecs/
  cd /tmp/qspecs
  lake build LowerBounds.Grover.FindAllSlots
  for mod in JointFindAllCore FindAllLapR FindAllGeneralHY FindAllGeneralFloor FindAllConcreteCells; do
    lake env lean -DautoImplicit=false -DmaxSynthPendingDepth=1 "${mod}.lean" \
      -o ".lake/build/lib/lean/${mod}.olean" -i ".lake/build/lib/lean/${mod}.ilean"
    lake env leanchecker "${mod}"
  done
  lake env lean -DautoImplicit=false -DmaxSynthPendingDepth=1 JohnsonSupremum.lean \
    -o .lake/build/lib/lean/JohnsonSupremum.olean -i .lake/build/lib/lean/JohnsonSupremum.ilean
  lake env lean AxiomAuditV3.lean
  lake env leanchecker JohnsonSupremum
  lake env lean JohnsonSupremumControls.lean   # negative controls: must fail (exit 1)
  ```

### 3. Five-Checker Multi-Kernel Replay

All headline Lean modules were exported with `leanexport` and replayed across five independent paths spanning three kernel lineages (`lean 4.35.0`, `leanchecker 4.35.0`, `con-leche --verified --jobs=1`, `con-ron --verified --jobs=1`, and `nanoda_bin` with strictly permitted axioms `[Classical.choice, Quot.sound, propext]`). Full JSON summaries, export SHA-256 digests, and sanitized checker logs are archived in [`sources/kadlec/verification/`](sources/kadlec/verification/README.md):

- `sources/kadlec/verification/findall_bridge/` (39 targets)
- `sources/kadlec/verification/moenius_findall_6542bb9/` (54 modules, 14 flagship targets)
- `sources/kadlec/verification/moenius_supremum_fbff3aa/` (25 targets, controls exit 1)
- `sources/kadlec/verification/findany/` (`P1Upgrade/*`, 38 targets + baseline receipts)
- Pinned upstream receipts for `theorem-s-lean@c31d3895` (10 targets) and `quantum-specs@92742002` (12 targets)

### 4. Rebuilding the Manuscript PDF

```bash
cd paper
tectonic main.tex   # or pdflatex main.tex (three passes)
```
