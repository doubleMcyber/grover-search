# Joint paper: exact cost of quantum search, find-any and find-all

Private working repository for a joint paper by Marlon Moenius (first and corresponding author) and Robert Kadlec.
Plan agreed by email on 1 December 2026: one comprehensive paper covering find-any and find-all.

## Layout

- `sources/moenius_v10/`: Moenius's current LaTeX source (version 10, 1 December 2026; builds with three
  pdflatex passes, see `BUILD.txt`). Version on Zenodo: doi:10.5281/zenodo.24730753.
- `sources/kadlec/`: for Robert's current source (his arXiv v3 and the find-all report).
- `lean/`: pointers to the public Lean developments of both authors.
- `verification/`: multi-kernel checks of the Lean exports (receipts go here).
- `OUTLINE.md` (to come, by 4 December 2026): proposed outline and split of sections.

## Public artifacts

- Find-any lower bound, Lean: https://github.com/doubleMcyber/theorem-s-lean (Apache-2.0, commit c31d389)
- Find-all floors and Google-spec infrastructure, Lean: https://github.com/doubleMcyber/quantum-specs
  (Apache-2.0, commit 9274200), files `LowerBounds/Grover/FindAll*.lean`, toolchain leanprover/lean4:v4.35.0
- Kadlec, find-all parallel adversary and bridge: https://github.com/Ikaro2023/grover-findall-parallel-adversary
- Kadlec, LeanXRay multi-kernel checker: doi:10.5281/zenodo.24637931

## Working rules

- Nothing here is public until both authors agree.
- Every numerical claim in the paper points to a file in this repo or a pinned commit of a public repo.
