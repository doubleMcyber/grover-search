# Two unconditional Find-All floors

This Lean package extends the unchanged quantum-search specification with two
unconditional relative-cost lower bounds. For any `GroverParallel.FindAllFiller`
`F` satisfying `GroverParallel.SolvesFindAll F` and claiming the indicated cell:

| Cell | Declaration | Conclusion |
|---|---|---|
| `(2,2)` | `FiniteJohnson.AsymptoticTwo.solvesFindAll_two_two` in `AsymptoticTwo.lean` | `johnson22 ≤ (F.relCost 2 2 : ℝ)`, where `johnson22 = sqrt(6)/(pi*(1+1/sqrt(2)))`, approximately `0.45673581162376814`. |
| `(4,4)` | `FiniteJohnson.AsymptoticFour.solvesFindAll_four_four` in `UnconditionalFour.lean` | `johnson44 ≤ (F.relCost 4 4 : ℝ)`, approximately `0.36460177634011637`. |

`FiniteJohnson.AsymptoticFour.remainingTask44` proves the complete
`FiniteJohnson.GeneralRepresentation.RemainingTask44` proposition.
`canonicalRepresentation44` proves the corresponding canonical representation.
Neither headline floor takes a finite-size bridge or representation hypothesis.

The exact four-target value is

```text
4*(4083/20000 + 1953/(10000*sqrt(3)) + 1511/(10000*sqrt(2)) + 467/1250)
  /(pi*(3/2 + 1/sqrt(2) + 1/sqrt(3))).
```

`johnson44_gt_allC` in `ConditionalFour.lean`, in namespace
`FiniteJohnson.AsymptoticFour`, proves the strict comparison
`johnson44 > (11454/10000)/pi`. This is more than 14.54 percent above `allC`.
The witness is `JointFindAllCore.c44`, the same rational vector used in
Kadlec's limiting-path proof. At `(2,2)`, `johnson22_gt_allC` and
`johnson22_lt_allD` establish that the Johnson floor exceeds `allC` but remains
below the established reveal floor `allD`.

The evidence label for both results is **Lean, not yet five-checked**.
The supplied builds and axiom dependency results use Lean itself. Kadlec's
five checkers have not run on these two specification theorems. Their axiom
dependencies are exactly `propext`, `Classical.choice` and `Quot.sound`.
The other grid cells retain the qualifications in [OUTLINE.md](../../OUTLINE.md).

## Sources and specification identity

The package contains the combined 54-module development for the two proofs.
`QC22Asymptotic.lean` and `QC22Four.lean` are the build roots.
`AxiomAudit.lean`, `AxiomAudit3.lean`, `GeneralAudit.lean` and `AxiomAudit4.lean`
request 140 declaration-level axiom dependency results in total.

The 55 included `LowerBounds/Grover/` files are unchanged from the specification
development at public `quantum-specs` revision `9274200`. Their original
SHA-256 values are retained in `SPEC_INPUTS.sha256`. That manifest also includes
the reference copy `specs/QuantumComputationSpecs/Algorithms/Grover.lean`.
This reference copy is not substituted for an imported module. The build uses
the upstream specification from `formal-quantum-computation`, pinned to public
revision `a88de8ff65d78af564b2373088ca369dc95f6547`. `UPSTREAM_SPEC.sha256`
requires the actual imported Grover source to match the reference copy:

```text
4f306c514ca117885ffbb11e894708d25cc695b5a8f5dce6c86d48182f9cf59c
```

The pinned toolchain is `leanprover/lean4:v4.35.0`. `lake-manifest.json` pins all
external dependencies, including Mathlib revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`.
`BUNDLE.sha256` identifies every distributed file except itself. It was
regenerated for this combined package; it does not reuse a manifest for the
earlier directory layout. `DEPENDENCY_LICENSE` retains the Apache license for
the included specification sources.

## Build and verification

Use Lean and Lake from `PATH`, or an elan installation that honors
`lean-toolchain`. Python 3 and Bash are also required. Run from this directory:

```sh
bash build.sh
bash check.sh
```

`build.sh` verifies distributed hashes, builds both roots with Lake, then checks
the actual imported specification source. A first build may need the pinned
dependencies to be available. `check.sh` repeats the build, evaluates all four
axiom modules, checks every requested result against the standard axiom set,
and requires four deliberately false Lean statements to fail with an unsolved
`False` goal. It also runs the independent exact objective, subset-action and
primitive-completeness checks. The checker constructs actual adjacency and
incidence matrices separately from the candidate block producer. It rejects
altered coefficients, missing primitive vectors and a removed finite parity
entry. Small-instance checks support the formal proofs and do not replace them.

Generated logs and checker results go into `.checks/`. No generated object,
dependency cache or build output is distributed. The `controls/*.lean.in`
templates are deliberately false and are excluded from the proof libraries.

`evidence/final-build.log` records the completed package build of both roots
on 2 December 2026, using the pinned toolchain. The initial build started with
absent package outputs and copied an existing dependency cache. That allocation
reached its time limit during compilation. The build then continued from the
unchanged inputs and completed, including all verification steps.
`evidence/two-two-axioms.log` and `evidence/four-four-axioms.log` retain the
corresponding fresh axiom output. The same run passed all 140 requested
axiom results, the four false Lean controls and the independent exact checks.
Machine locations and execution identifiers are replaced with neutral
placeholders where present. These logs do not assert that another verification
system has checked the proofs. Only documentation, evidence and their hash
manifest were updated after the build; the Lean sources and scripts are unchanged.
