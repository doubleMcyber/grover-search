# Lean developments

| What | Repo | Commit | Toolchain |
|---|---|---|---|
| Find-any lower bound (countable outcomes, separable workspace; measurable model) | github.com/doubleMcyber/theorem-s-lean | c31d389 | see repo |
| Google-spec lower bounds incl. find-all floors (FindAllJohnson*.lean) | github.com/doubleMcyber/quantum-specs | 9274200 | leanprover/lean4:v4.35.0 |
| IsGLB for every (m,k); FindAllRelCostBridge.lean | Robert Kadlec (add link and commit) | | leanprover/lean4:v4.35.0 |

Plan: pair FindAllJohnson.lean with the non-decomposed Johnson-scheme optimum (r about 0.026269 at (1024,512),
within 1.9% of the Lean upper bound 0.026769) and work through the 110 open k >= 2 cells together.
