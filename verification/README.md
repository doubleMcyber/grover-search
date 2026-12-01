# Multi-kernel verification

Robert offered to re-check Moenius's Lean exports with LeanXRay (five checkers, three kernel lineages).

To do:
1. Agree which theorems to export (proposal: the find-any lower bound in theorem-s-lean and the find-all floors in
   quantum-specs at the commits in ../lean/README.md).
2. Produce the exports at those pinned commits and record their sha256 here.
3. Store each checker's receipt in this folder, named `<repo>-<commit>-<checker>.txt`.
