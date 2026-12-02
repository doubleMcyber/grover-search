# Joint paper outline: Find-Any and Find-All

Prepared 2 December 2026 for discussion before Friday, 4 December 2026.

## Working titles and authors

1. Adaptive Parallel Quantum Search: Find-Any Optimality and Find-All Bounds
2. Expected Query Complexity of Find-Any and Find-All Search
3. Parallel Quantum Search with Adaptive Stopping: Sharp Find-Any Constants and Certified Find-All Bounds

Author order: Marlon Moenius, Robert Kadlec. Marlon Moenius is the first and corresponding author. Affiliations and correspondence details remain to be supplied by the authors.

The scope is one comprehensive paper combining Find-Any and Find-All, as agreed on 1 December 2026. Part I develops Find-Any as a principal result, including the common adaptive lower bound, Kadlec's sharpened finite-$n$ bounds, the all-positive-$(m,k)$ greatest-lower-bound theorem, and the specification bridge. Part II develops Find-All with $k\ge2$, synchronous oracle rounds, and the distinction between an established finite-instance lower bound and a certified value of a limiting optimization problem. The proposed work split and dates are discussion targets.

Moenius and Kadlec independently derived the same leading adaptive Find-Any lower-bound constant $\gamma=\pi/8+1/4$, or $\rho_*=1/2+1/\pi$ after normalization by $\pi/4$. Moenius's matching lower bound at $m=k=1$ was public first on 25 November 2026; v10 records that public date and Kadlec's first public version on 26 November 2026. Kadlec's derivation is independent concurrent work. Kadlec adds the all-positive-$(m,k)$ `IsGLB` theorem with matching achievability, sharpened finite-$n$ bounds, and an explicit bridge from the submission contract to `Feasible`. Moenius contributes the broader adaptive model and its Lean lower-bound developments. The constant and weak-measurement upper-bound precedents belong to earlier algorithmic work by Fang and Heunen and the reference-program authors. Priority here concerns the general adaptive lower bound, not discovery of the numerical constant or the preceding algorithms. Sources: v10 `intro`, `contrib`, `mk`, `lean`; K:`paper/main.tex`, Sections 2 and 3 and the verification ledger. The v10 manuscript is archived on Zenodo as DOI `10.5281/zenodo.24730753`.

## Abstract draft

We study the expected number of synchronous oracle rounds required to find one or every marked item in zero-error quantum search with adaptive measurements and classical control. For Find-Any with $m$ parallel slots and $k$ marked items, the sharp leading lower-bound constant is $\pi/8+1/4$ on $\sqrt{N/(mk)}$. Moenius and Kadlec obtained the matching adaptive lower bound independently and concurrently, with Moenius's single-target lower bound public first on 25 November 2026. We combine this lower bound with Kadlec's all-positive-$(m,k)$ greatest-lower-bound theorem, which includes matching achievability, sharpened finite-$n$ bounds and a formal specification bridge. The all-positive theorem concerns an infimum of feasible eventual relative coefficients, not attainment at the boundary by a rational certificate. Moenius's separate Lean models also cover countable and measurable measurement outcomes, with the paper translations and model boundaries stated explicitly.

For Find-All, we combine finite-instance Johnson-scheme and reveal lower bounds with a non-decomposed analysis of a parallel oracle call. In the limiting Johnson program, sign changes can be removed simultaneously and all blocks reduce to weighted paths. Lean verifies the block-dominance and certificate lemmas, while archived interval certificates bound the limiting program across 110 parameter cells. In the limiting comparisons, these values exceed the applicable established floors in 80 cells; in 20 cells the reveal floor exceeds the Johnson-program ceiling. The $(2,2)$ and $(4,4)$ cells now have unconditional Lean proofs against the unchanged `SolvesFindAll` specification. The relative floors are approximately $0.456736$ and $0.364602$, respectively. The latter is more than $14.54\%$ above `allC`. These two results are Lean, not yet five-checked. The finite-$N$ bridge remains open for the other 108 cells. We compare these results with certified algorithmic upper bounds and retain a time-dependent one-slot, two-item bracket of width below $7.25\times10^{-7}$ in the coefficient on $\sqrt N$.

This abstract describes the present mathematical evidence. The verification inventory below distinguishes inspected receipts from checks reported only in a source manuscript. The two unconditional cells have Lean build and axiom dependency evidence; five-checker verification of those results remains pending.

## Model, notation, and evidence labels

Fix positive integers $m,k$, let $N=2^n$, and draw the hidden $k$-set $S$ uniformly. A program must halt with probability one. For Find-Any it outputs an item of $S$; for Find-All it outputs an integer whose `decodeTargets` value is exactly $S$. Its finite workspace may depend on $n$. Each executed synchronous call to $O_{S,m}=O_S^{\otimes m}$ costs one round, including on branches with inactive slots. The frozen cost model also charges a fixed unitary that coincides with an embedded oracle. These extra charges preserve the direction of the lower bound.

Write

$$
\gamma=\frac\pi8+\frac14,\qquad
H(k)=\sum_{j=1}^k j^{-1/2},\qquad
V_{\rm any}(N,m,k)=\frac\pi4\sqrt{N/(mk)},\qquad
V_{\rm all}(N,m,k)=\frac\pi4 H(k)\sqrt{N/m},\qquad
\rho_* = \frac12+\frac1\pi.
$$

An eventual relative-cost certificate $r$ bounds the uniform average cost by $rV_{\rm any}$ or $rV_{\rm all}$ for the corresponding task, for all sufficiently large admissible $n$. Correctness is required for every admissible $n$, not only beyond that cost threshold. For paper algorithms defined at every integer $N$, retain $\liminf$ and $\limsup$ over those integers. Do not assume that the optimal normalized Find-All cost has a limit.

Source paths below are relative to the shared source repository. `v10:<file>` means `sources/moenius_v10/sections/<file>.tex`; `K:<file>` means `sources/kadlec/<file>`. The checked specification revision is `quantum-specs` revision `9274200`. The archived core has source SHA-256 prefix `4adab766f879`. `S:<file>` denotes the specification development at that revision; `TS:<file>` denotes the separate `theorem-s-lean` revision `c31d389` development. Kadlec's Lean README points to the public `quantum-lean-deepmind-benchmarks` repository; the Find-Any modules and their P1Upgrade receipt files are not included in the supplied joint source tree. A pin in a README does not establish that an absent file has been inspected. `M:<file>` denotes the combined development in [lean/moenius_findall/](lean/moenius_findall/README.md), which includes the unchanged specification sources and their checksums.

Use these labels at the theorem level:

| Label | Meaning in this outline |
|---|---|
| Lean five-checker verified | Supplied historical receipts cover the named declaration and pinned source. This outline does not constitute a new verification run. |
| Lean five-checker reported, receipt not supplied | The source manuscript names five successful checks, but the named source and receipt are absent from the supplied bundle. This is a historical report, not a receipt review in this revision. |
| Lean, not yet five-checked | A Lean theorem is available, but the supplied five-checker receipts do not establish that theorem's full dependency closure. |
| Certified numerics (Arb) | Archived Arb certificates concern the limiting program. They do not establish the missing finite-instance specification bridge. |
| Paper proof only | The mathematical statement has a paper argument. Any attached exact-arithmetic or `mpmath.iv` evidence is identified separately. |
| Open | The claimed conclusion is a target, not an established result. |

## Numbered theorem plan

Theorems 1 to 4 form Part I, Find-Any. Theorems 5 to 13 form Part II, Find-All. Theorem 13 separates the two proved cells from the remaining general bridge.

### Part I. Find-Any

### Theorem 1. The common adaptive Find-Any lower bound

For positive $m,k$, $N\ge4mk$ and $t=\sqrt{N/(mk)}$, every zero-error adaptive query algorithm in v10's generalized model satisfies

$$
\mathbb E T\ge\frac{2\gamma}{\arcsin(2/t)}\left(1-\frac2{t^2}\right)
\ge\gamma t-4/t.
$$

Here the mean is uniform over hidden $k$-sets, the separable workspace is fixed at the start, and operations have countably many outcomes. One full $m$-slot call costs one round. For $m=k=1$, the lower bound is proved separately for countable outcomes on a separable workspace and in a measurable-outcome Lean model. The paper translations into those Lean models remain identified as paper steps. The broader single-target reductions do not automatically extend the several-target theorem to arbitrary measurable outcomes or changing workspaces.

Kadlec independently proves in the frozen finite-workspace model, for every $m,k>0$ and $k\le N=2^n$, the finite bound

$$
B(n,m,k)=\frac{(\pi/4+1/2)(1-k/N)}{2\arcsin\sqrt{mk/N}}
\le \mathbb E T.
$$

The inverse sine in this expression has Lean's total-real convention, equal to $\pi/2$ for arguments at least one. Both derivations give the leading term $\gamma\sqrt{N/(mk)}$. These are independent proofs with different finite remainders and model scopes, not a claim that the displayed finite formulas coincide.

Source: v10 `standard_model`, `mk`, `measurable`, `lean`, Appendices A, C and F; `TS:TheoremS/Bound.lean`, `TS:TheoremS/Inf/Bound.lean`, `TS:TheoremS/Meas/Bound.lean`; `S:LowerBounds/Grover/ParallelFullStatement.lean` and `ParallelBound.lean`; K:`paper/main.tex`, Theorem `thm:findany-finite`, and its references to `Track2Grover/FindAnyLowerBound.lean`. Proof status: Lean five-checker verified in the supplied historical receipts for Moenius's `theoremSFin`, `theoremSInf`, `theoremSMeasGen` and their primed explicit-error forms, and for `GroverParallel.fullTargetAny` (the explicit $\gamma t-4/t$ specification bound). The full generalized arcsine statement is a paper proof. Kadlec's manuscript reports verification of the baseline `finite` and `actual_expected_rounds`; the supplied joint receipts do not establish five-checker coverage for that baseline. Contributions: Moenius and Kadlec for the independent derivations; Moenius leads the broad-model exposition and Kadlec the frozen-model proof.

### Theorem 2. Kadlec's sharpened finite-$n$ bounds and pointwise one-round floor

Put $C=\pi/4+1/2=2\gamma$ and define

$$
f(u)=\begin{cases}
u,&0\le u\le1/2,\\
C-\arccos\sqrt u,&1/2\le u\le1.
\end{cases}
$$

For every correct frozen-model Find-Any circuit, $m,k>0$ and $k\le N=2^n$, both the uniform mean of actual expected rounds and every uniform average cost certificate $q$ are bounded below by

$$
B_{\rm sharp}(n,m,k)=\frac{C-f(k/N)}{2\arcsin\sqrt{mk/N}}
\ge B(n,m,k).
$$

The total-real inverse sine convention is as in Theorem 1. When $2k\le N$, the numerator is $C-k/N$, which exceeds $C(1-k/N)$ by $(C-1)k/N>0$. When $0<k<N$, every target set individually has expected cost at least one, so the combined mean and certificate bound is $\max(1,B_{\rm sharp})$. The one-round assertion excludes $k=N$, where zero-query output is possible. The actual-expectation inequalities include infinite expected cost. These are sharpened finite-$n$ lower bounds; equality with the finite-$n$ optimum is not asserted.

Source: K:`paper/main.tex`, Proposition `rem:finite-sharp`, the profile in Section `sec:findany-potential`, and the ledger entry for `P1Upgrade/FiniteSharpLower.lean`: `actual_expected_rounds_sharp`, `finite_sharp`, `finite_half`, `one_le_expected_rounds_pointwise`, `actual_expected_rounds_max`, `finite_max`. Proof status: Lean five-checker reported, receipt not supplied. The manuscript reports 21 exported targets, source SHA-256 prefix `14b8441d`, and `P1Upgrade_FiniteSharpLower_VERIFICATION.json`, with all five checks successful. The module and receipt must be bound to the supplied source revision before this outline can label them verified against the supplied receipts. Contribution: Kadlec.

### Theorem 3. The all-positive-$(m,k)$ exact Find-Any infimum

For fixed $m,k>0$, define $\operatorname{Feasible}(m,k,R)$ by a family of frozen-model circuits with finite workspace $w(n)$, correct for every $n\ge1$ with $k\le2^n$, and with uniform average cost at most $R V_{\rm any}$ for all sufficiently large admissible $n$. Then

$$
\operatorname{IsGLB}\bigl(\{R\in\mathbb R:\operatorname{Feasible}(m,k,R)\},\rho_*\bigr).
$$

The lower direction is $\operatorname{Feasible}(m,k,R)\Rightarrow\rho_*\le R$. The sharpness direction is $R>\rho_*\Rightarrow\operatorname{Feasible}(m,k,R)$, using the reference Find-Any construction with positive margin and a correct fallback at smaller sizes. The theorem holds for every positive integer pair, beyond the frozen $11\times11=121$-cell dyadic benchmark. It does not assert $\operatorname{Feasible}(m,k,\rho_*)$. Earlier algorithmic achievability remains credited to Fang and Heunen and the reference-program authors; Kadlec supplies the all-positive formal extension and the `IsGLB` assembly.

Source: K:`paper/main.tex`, Theorem `thm:findany-asymp` and Section `sec:findany-tight`; the named `P1Upgrade/FindAnyAllPos.lean` declarations `correctness_of_pos`, `rel_cost_of_margin_of_pos`, and `P1Upgrade/AllPositiveInfimum.lean` declarations `arbitrarily_close_all_pos`, `exact_infimum_all_pos`. The baseline lower direction is `Track2Grover.FindAnyLowerBound.asymptotic_real`. Proof status: Lean five-checker reported, receipt not supplied, for the two upgrade modules. The manuscript reports 5 and 2 targets, source SHA-256 prefixes `a1dfd295` and `a51c5ddb`, and the respective `P1Upgrade_FindAnyAllPos_VERIFICATION.json` and `P1Upgrade_AllPositiveInfimum_VERIFICATION.json` files. Its all-five-checks assertion is not independently rebound here. Contribution: Kadlec.

### Theorem 4. Find-Any submission bridges and strict rational floors

For a valid claimed positive Find-Any cell, both authors' specification-side developments give

$$
\rho_*<r,\qquad r\in\mathbb Q_{\ge0}.
$$

Moenius's `FindAnyFiller` and `SolvesFindAny` package the reset-and-compile program, probability-one correctness for every admissible size, and an eventual uniform average cost certificate. `relCost_floor_any` proves the floor directly. Kadlec's `GroverFindAnySubmission` packages the frozen submission declarations; `submission_feasible` converts the correctness and cost fields into a `Feasible` witness, and `submission_relCost_gt` proves the strict floor. Equality of the packaged program and the lower-bound program is definitional in Kadlec's manuscript account. Irrationality of $\rho_*$ supplies strictness for rational certificates. This is compatible with the real infimum in Theorem 3.

Source: v10 `relcost`, `lean`, Appendix F; `S:LowerBounds/Grover/ParallelRelCostStatement.lean`, `ParallelRelCost.lean`, `RelCostFull.lean`; K:`paper/main.tex`, specification-bridge paragraph and ledger entry for `P1Upgrade/SubmissionBridge.lean`. Proof status: Lean five-checker verified in the supplied historical receipts for Moenius's `GroverParallel.relCost_floor_any` and `GroverThreeFifths.relCost_floor_11_full`, with the finite lower targets named in the inventory below. For Kadlec's bridge: Lean five-checker reported, receipt not supplied; the manuscript reports 10 exported targets, source SHA-256 prefix `8db17431`, and `P1Upgrade_SubmissionBridge_VERIFICATION.json`. Contributions: Moenius and Kadlec for the respective bridges; both authors for comparing their definitions and presenting one common interface.

### Find-Any verification inventory

The five-checker labels refer to historical verification receipts. Five checks do not mean five independent kernel lineages. The inventory below does not claim a new verification run.

| Development | Named declarations or modules | Five-checker evidence available for this outline |
|---|---|---|
| Moenius's separate adaptive models | `theoremSFin`, `theoremSFin'`; `theoremSInf`, `theoremSInf'`; `theoremSMeasGen`, `theoremSMeasGen'`, `theoremSMeas`, `theoremSMeas'`, `historyExists`, `historyUnique` | Supplied `MARLON_5CHECK_MASTER_SUMMARY.json` and five `theorem-s-lean-c31d389-*` logs cover 10 targets in 3 export groups. The paper translations remain paper steps. |
| Moenius's frozen-model Find-Any floor | `GroverThreeFifths.findAny_lower_bound_full`, `relCost_floor_11_full`; `GroverParallel.fullTargetAny`, `relCost_floor_any` | Supplied master summary and five `quantum-specs-9274200-*` logs cover these 4 Find-Any targets in 2 export groups. The parallel group also contains 2 Find-All targets. |
| Kadlec's baseline Find-Any theorem | `finite`, `actual_expected_rounds`, `asymptotic_real`, grid `exact_infimum` | Manuscript reports verification; baseline five-checker coverage cannot be inferred from the joint receipts. |
| Kadlec's all-positive upper extension and infimum | `FindAnyAllPos` (5 targets), `AllPositiveInfimum` (2 targets) | Manuscript ledger reports all five checks; named receipts and Lean sources absent from the supplied joint bundle. |
| Kadlec's finite sharpenings | `FiniteSharpLower` (21 targets) | Same reported status; named receipt and Lean source absent. |
| Kadlec's contract bridge | `SubmissionBridge` (10 targets) | Same reported status; named receipt and Lean source absent. |

The four upgrade modules total 38 reported targets. The manuscript names the master receipt `P1_ALL_5CHECKER_SUMMARY.json` and axiom dependency results for 38 targets. This outline does not replace those absent receipts with the separate receipts verifying Moenius's source trees. Source and export hashes must be checked together before the joint artifact claims a completed receipt review of Kadlec's Find-Any development.

### Part II. Find-All

### Theorem 5. Established finite-instance and relative-cost floors

For $N\ge2k$, define

$$
F_k(N)=\sum_{i=0}^{k-1}
\frac{N-2i}{2\sqrt{(k-i)(N-k-i)}}
\left(1-\frac{\binom Ni}{\binom Nk}\right).
$$

Set $F_0(N)=0$. Every correct Find-All program satisfies $F_k(N)\le m\,\mathbb E T$. For $k>N/2$, replace $k$ in $F_k$ by $N-k$. If $N-k+1\ge4m$ and $s=\sqrt{(N-k+1)/m}$, it also satisfies

$$
\mathbb E T\ge (\pi/8+1/4)s-4/s.
$$

Consequently every qualifying eventual certificate satisfies

$$
r>\frac2\pi\quad(m=1),\qquad
r\ge\frac{2}{\pi\sqrt m}\quad(\mathrm{allC}),\qquad
r\ge\frac{\rho_*}{H(k)}\quad(\mathrm{allD}).
$$

The one-slot strict inequality is `allB`; its strictness uses the rationality of the submitted certificate. Comparisons of limiting floor values use $2/\pi$.

Source: v10 `findall`, `johnson`, `relcost`, Appendices C and D; `FindAllOneSlot.lean`, `FindAllSlots.lean`, `FindAllReveal.lean`. Proof status: Lean five-checker verified for `findAll_floor_FL`, `findAll_floor_FL_m`, `findAll_floor_reveal`, and the corresponding `relCost_floor_allB/allC/allD` declarations. Contribution: Moenius. Kadlec contributes the independent verification receipts.

### Theorem 6. One synchronous call has a parity-sector Gram bound

Let $Y$ be a real symmetric potential with zero diagonal and constant row sum $g_0$. For a basis sector of the joint query registers, let $B$ contain the addresses that occur an odd number of times among active minus-marker slots. Then

$$
\sigma_B(S)=(-1)^{|B\cap S|},\qquad
M_B=Y-\Sigma_BY\Sigma_B,\qquad |B|\le m,
$$

where $\Sigma_B=\operatorname{diag}(\sigma_B(S))$. If $\|M_B\|_{\rm op}\le L$ for every such $B$, a full call lowers the Gram potential by at most $L\sum_S\|v_S\|^2$. Operation nodes preserve its sum. The zero-error terminal condition therefore gives $\mathbb E T\ge g_0/L$ when $L>0$.

Repeated addresses cancel by parity. The empty sector has no drop. This formulation includes entangled registers and arbitrary legal embeddings.

Source: v10 `findall`, `johnson`, Appendix D; K:`paper/PARALLEL_ADVERSARY_REPORT.md`, Section 1; `FindAllOracleSlots.lean` for the existing telescoping bound. Proof status: paper proof only for the non-decomposed statement. The Lean connection from parity-sector `HY` bounds to the actual synchronous oracle call is now proved in `M:FindAllParity.lean`, `GroverParallel.ParitySlots.hH_parallel_parity`, and `M:FindAllParityFloor.lean`, `GroverParallel.fa_floor_core_parity`, for arbitrary slot and target counts. Proof status for that connection: Lean, not yet five-checked. The general Gram formulation retains its paper-proof scope. Contributions: Moenius for the program and Gram interface, Kadlec for the parallel-sector derivation.

### Theorem 7. Finite Johnson blocks converge to weighted paths

For fixed $m,k$ and Johnson spectral-gap weights $c_r$, the parity difference $M_B^{(N)}$ decomposes under $S_B\times S_{B^c}$. With $s=|B|$, a nonempty $(a,b)$ block has limiting path length

$$
L_{s,a,b}=\min(s-2a,k-a-b),
$$

and off-diagonal entries

$$
\bigl(T_s^{(a,b)}(c)\bigr)_{t,t+1}
=c_{a+b+t}\sqrt{(t+1)(s-2a-t)}.
$$

For sufficiently large $N$, the finite index set of blocks stabilizes and

$$
\lim_{N\to\infty}\max_{1\le|B|\le m}\|M_B^{(N)}(c)\|_{\rm op}
=\max_{s,a,b}\|T_s^{(a,b)}(c)\|_{\rm op}.
$$

The zero-diagonal Johnson potential has limiting row-sum coefficient
$\frac12\sum_{r=0}^{k-1}c_r/\sqrt{k-r}$. The finite incidence matrix is tridiagonal in the primitive ladder basis. The finite parity difference itself need not be tridiagonal.

Source: v10 `johnson` and Appendix D for the existing one-address algebra; K:`paper/PARALLEL_ADVERSARY_REPORT.md`, Theorems 1 and 2. Proof status: paper proof only. At $(4,4)$, `M:ChainMatrix.lean`, `M:CanonicalAssembly.lean` and `M:UnconditionalFour.lean` now prove the complete representation and its uniform error estimate, including all primitive multiplicities and finite parity entries. That specialization is Lean, not yet five-checked. The general fixed-cell estimate remains open. Contribution: Kadlec; Moenius supplies the existing inclusion-matrix formalization and checks compatibility with the specification.

### Theorem 8. Verified limiting-program certificates and separation witnesses

One diagonal sign gauge simultaneously replaces $c$ by $|c|$ in every limiting path without changing its norm. Every $(s,a,b)$ block is dominated by the $(m,0,a+b)$ block. Positive Schur weights certify a path norm bound; with positive ratios $\mu_i$, the sufficient row conditions can be written without square roots as

$$
\frac{|c_{d+i-1}|\,i}{\mu_{i-1}}
  +|c_{d+i}|(m-i)\mu_i\le M,
$$

with missing endpoint terms omitted. Dimer paths give an exact special case. The supplied rational witness at $(4,4)$ certifies every limiting block and a gain strictly greater than $14.54\%$ over `allC`.

At $(2,2)$, the limiting objective under $2(c_0^2+c_1^2)\le1$ has attained maximum $\sqrt3/4$. After the common normalization is removed,

$$
\frac{\sqrt6}{\pi}<\frac12+\frac1\pi,
$$

so the reveal floor exceeds this limiting Johnson optimum.

Source: K:`lean/JointFindAllCore.lean`, declarations `signGauge_tridiag_*`, `all_mk_block_dominance`, `schur_test_tridiag_*`, `rational_schur_tridiag_l2`, `dimer_tridiag_l2_le_one`, `cell_4_4_*`, `cell_2_2_*`; K:`verification/JointFindAllCore_5CHECK_RECEIPT.json`. Proof status: Lean five-checker verified. Contribution: Kadlec. The five-checker receipts establish the limiting-path results. Separate Lean proofs now give unconditional specification floors in the following two cells.

For every `GroverParallel.FindAllFiller` satisfying the unchanged `GroverParallel.SolvesFindAll` predicate and claiming the corresponding cell,

$$
r_{22}\ge J_{22}=\frac{\sqrt6}{\pi(1+1/\sqrt2)}
\approx0.45673581162376814,
$$

and

$$
r_{44}\ge J_{44}=
\frac{4\left(4083/20000+1953/(10000\sqrt3)+1511/(10000\sqrt2)+467/1250\right)}
{\pi(3/2+1/\sqrt2+1/\sqrt3)}
\approx0.36460177634011637.
$$

The $(2,2)$ theorem improves `allC`, but `allD` remains stronger in that cell. The $(4,4)$ theorem uses the same rational witness `c44` as Kadlec's `JointFindAllCore.lean`, with coefficients $(4083/10000,1953/10000,1511/10000,467/1250)$. It proves $J_{44}>(11454/10000)/\pi$, more than $14.54\%$ above `allC` $=1/\pi\approx0.318310$. The rounded floors are $0.45674$ and $0.364602$. Neither theorem assumes a finite-$N$ bridge.

Source: `M:AsymptoticTwo.lean`, `FiniteJohnson.AsymptoticTwo.solvesFindAll_two_two`, `johnson22_closed_form`, `johnson22_gt_allC`, `johnson22_lt_allD`; `M:UnconditionalFour.lean`, `FiniteJohnson.AsymptoticFour.remainingTask44` and `solvesFindAll_four_four`; `M:ConditionalFour.lean`, `johnson44_closed_form` and `johnson44_gt_allC`. The proved `remainingTask44` supplies the complete `FiniteJohnson.GeneralRepresentation.RemainingTask44` instance. Proof status for these specification results: Lean, not yet five-checked. Lean builds and axiom dependency results are supplied in `lean/moenius_findall/evidence/`. Kadlec's five checkers have not run on these two results. Moenius supplies these finite-instance extensions of the limiting-path certificates.

### Theorem 9. Optimality certificates in the low-density limiting program

For $1\le k\le m/2$, set

$$
\alpha_r=\frac1{2\sqrt{(k-r)(r+1)(m-r)}}.
$$

Let $T(y)$ be the symmetric $(k+1)$-vertex path with zero diagonal and consecutive off-diagonal entries $y_0,\ldots,y_{k-1}$. The limiting Johnson optimum is

$$
P_{m,k}=\max_{y\ge0,\ \|T(y)\|_{\rm op}\le1}\sum_{r=0}^{k-1}\alpha_ry_r
\le D_{m,k}=\inf_{u>0,\ 4u_ru_{r+1}\ge\alpha_r^2}\sum_{r=0}^ku_r.
$$

The dual constraints range over $0\le r<k$. For odd $k$, alternating dimers attain $P_{m,k}=D_{m,k}=\sum_{j=0}^{(k-1)/2}\alpha_{2j}$. For even $k$, a feasible balanced-interval primal-dual pair with equal objectives certifies the optimum for that pair's cell. The source proposes such an interval construction for all even $k$ in this regime. The joint paper should supply its complete existence argument or limit the even-$k$ assertion to individually certified cells.

Source: K:`paper/PARALLEL_ADVERSARY_REPORT.md`, Theorems 2 and 3. Proof status: paper proof only for weak duality and the odd-$k$ equality; certified numerics (Arb) for the enclosed cell values; open for the complete general even-$k$ interval-existence argument in the joint manuscript. The dimer feasibility lemma is covered by Theorem 8, but general strong duality is not Lean-verified. Contribution: Kadlec.

### Theorem 10. Certified comparisons on the open grid

On $m\in\{1,2,4,\ldots,1024\}$ and $k\in\{2,4,\ldots,1024\}$, archived Arb certificates give primal lower and dual upper bounds for the limiting Johnson program. Its primal value exceeds the maximum applicable `allB/allC/allD` floor in 80 of 110 cells, in 62 cells by more than $1\%$. In 20 cells its dual ceiling is strictly below `allD`. Combining the Johnson primal with those baseline floors increases the number of cells with $L/U_{\rm alg}\ge0.9$ from 33 to 64.

At $(1024,512)$ the optimum is approximately $0.026268818$ in relative units. It improves `allC` by $32.04\%$ and reaches $98.13\%$ of the upper certificate $26768771052/10^{12}$. The upper endpoint of a Johnson dual certificate bounds the Johnson optimization, not the cost of an algorithm.

Source: K:`findall_110_cells/FINDALL_110_CELLS_COMPARISON.md` and its JSON; K:`paper/parallel_adversary_results.json`. Proof status: certified numerics (Arb) for the grid. The specification floors at $(2,2)$ and $(4,4)$ are unconditional Lean results, with evidence label Lean, not yet five-checked. The general finite-instance bridge remains open for the other 108 cells. Of the 80 Johnson improvements over the applicable baselines, the $(4,4)$ improvement is now unconditional; the other 79 improvements remain conditional. The $(2,2)$ Johnson floor remains below `allD`. The unconditional $(4,4)$ result covers the displayed rational witness, not any stronger optimized endpoint in the archived grid. Contribution: Kadlec for the certificates; both authors for interpretation. The independent arithmetic comparison reproduces the counts without using the search code. It does not replay the Arb certificate computations.

### Theorem 11. A time-dependent Find-All bracket and six algorithmic upper bounds

In the paper's standard adaptive model,

$$
\frac{89551161266180340721693139521}{87960930222080000000000000000}
\le\liminf_{N\to\infty}\frac{\mathrm{opt}(1,2,N)}{\sqrt N}
\le\limsup_{N\to\infty}\frac{\mathrm{opt}(1,2,N)}{\sqrt N}
\le1.0180795584327081.
$$

The endpoint width is approximately $7.24567657\times10^{-7}$. This bracket does not assert existence of the limit. Explicit zero-error algorithms also supply the following upper endpoints for their limiting coefficients:

| $(m,k)$ | Upper coefficient on $\sqrt N$ | Established sufficient $N_0$ in v10 |
|---|---:|---:|
| $(1,2)$ | $1.0180795584327081$ | $10^{24}$ |
| $(2,2)$ | $0.60580584488964808561$ | $2\times10^7$ |
| $(4,2)$ | $0.37508079232045322702$ | $19{,}952{,}623{,}150$ |
| $(8,2)$ | $0.25382279827904891365$ | $63{,}095{,}734{,}449$ |
| $(2,4)$ | $0.98050057078697317945$ | $7{,}943{,}282{,}347{,}243$ |
| $(4,4)$ | $0.51456322814035277547$ | $125{,}892{,}541{,}180$ |

The thresholds establish comparison with the respective reference coefficients stated in v10, not the onset of the asymptotic limit. At $(1,2)$ the reference is a computed pulse-schedule attempt coefficient, whose interpretation as a lower bound on the reference program's actual cost remains qualified in v10. In the other cells the reference coefficients are certified upper bounds on that program, not its exact costs.

Source: v10 `fa_lb`, `fa_ub`, `mk_ub`, `cells_ub`, `c44_ub`, `exist`, Appendices D and E, and the archived ancillary certificates. Proof status: paper proof only, with exact rational and integer-interval certificates at $(1,2)$ and `mpmath.iv` certificates for the other upper coefficients. These are not Arb certificates or Lean proofs. Contribution: Moenius. The existing arithmetic comparison recomputes the exact initial-row lower coefficient and all six normalizations; it reads the stated thresholds rather than rerunning their error-bound certificates.

### Theorem 12. Existing weak-filter upper bound at $(1024,512)$

The reported weak-filter circuit is probability-one correct for every admissible $n$, using an exact fallback where needed. For every $n\ge80{,}000$, its uniform average cost satisfies

$$
\mathbb E T\le\frac{26768771052}{10^{12}}V_{\rm all}(2^n,1024,512).
$$

Source: K:`paper/main.tex`, Section `sec:findall`, Proposition `prop:findall-80000`, and its verification ledger. Proof status: Lean, not yet five-checked in the supplied joint bundle. The manuscript reports Lean and comparator checks, but the accompanying joint five-checker receipts do not cover this weak-filter theorem. K:`findall_110_cells/FINDALL_110_CELLS_COMPARISON.md` assigns a broader verification tier; reconcile this before publication. Contribution: Kadlec. This is prior upper-bound work used for comparison, not a new result of the outline.

### Theorem 13. Two unconditional cells and the remaining finite-instance bridge

Let $R_J(m,k)=P_{m,k}/((\pi/4)H(k)/\sqrt m)$, with the all-block limiting program used outside the low-density regime. The general target is that every `SolvesFindAll` filling claiming $(m,k)$ satisfies $r\ge R_J(m,k)$. More concretely, for every $\eta>0$ there must be a threshold beyond which the finite-instance potential proves a lower bound of $(R_J(m,k)-\eta)V_{\rm all}$ for every qualifying circuit. Taking the eventual-cost limit then gives the claimed floor.

The $(2,2)$ optimum and the specified $(4,4)$ witness already have unconditional specification theorems, `FiniteJohnson.AsymptoticTwo.solvesFindAll_two_two` and `FiniteJohnson.AsymptoticFour.solvesFindAll_four_four`, in `lean/moenius_findall/`. The latter uses the proved `FiniteJohnson.AsymptoticFour.remainingTask44`. These declarations require the unchanged correctness predicate and the cell claim, with no representation or finite-$N$ bridge premise. Their evidence label is Lean, not yet five-checked.

Source for the remaining general target: K:`findall_110_cells/LEAN_UPGRADE_PLAN_FINDALL.md`; `FindAllOracleSlots.lean`, `FindAllJohnsonPotential.lean`; K:`lean/JointFindAllCore.lean`, `asymptotic_relCost_le_of_eps`. Proof status: open for the other 108 cells. Moenius leads specification integration; Kadlec leads the general finite-$N$ Johnson blocks and perturbation estimate. The general abstract epsilon lemmas do not instantiate those remaining hypotheses.

## The 110 cells: which supplied lower bound is strongest

The `J*` entry at $(4,4)$ is an unconditional Lean specification improvement, labelled Lean, not yet five-checked. Every other `J` entry remains conditional as a specification improvement. The $(2,2)$ Johnson floor is also unconditional, but its `D` entry remains because the established reveal floor is stronger. The finite-$N$ bridge remains open for the other 108 cells. A `J` entry denotes the strongest compared limiting Johnson primal value. `J*` denotes the proved rational witness floor stated in Theorem 8; it does not promote a stronger optimized value from the grid certificates. `D` is the established reveal floor; `B` is the one-slot static floor, tied by the limiting Johnson program; `A` is v10's stronger time-dependent $(1,2)$ paper bound. The table identifies the best supplied lower-bound family in the archived comparison, with `J*` distinguishing the proved rational witness from any stronger conditional Johnson endpoint. It does not give exact query complexity or optimize over every possible adversary.

| $m\backslash k$ | 2 | 4 | 8 | 16 | 32 | 64 | 128 | 256 | 512 | 1024 |
|---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|
| 1 | A | B | B | B | B | B | B | B | B | B |
| 2 | D | J | J | J | J | J | J | J | J | J |
| 4 | D | J* | J | J | J | J | J | J | J | J |
| 8 | D | J | J | J | J | J | J | J | J | J |
| 16 | D | D | J | J | J | J | J | J | J | J |
| 32 | D | D | J | J | J | J | J | J | J | J |
| 64 | D | D | J | J | J | J | J | J | J | J |
| 128 | D | D | J | J | J | J | J | J | J | J |
| 256 | D | D | D | J | J | J | J | J | J | J |
| 512 | D | D | D | J | J | J | J | J | J | J |
| 1024 | D | D | D | J | J | J | J | J | J | J |

The source comparison uses only the baseline $B_{m,k}=\max(\mathrm{allB},\mathrm{allC},\mathrm{allD})$, with `allB` applicable only when $m=1$:

| Regime | Cells | Johnson strictly improves $B_{m,k}$ | Existing baseline retained |
|---|---:|---:|---|
| $m=1$ | 10 | 0 | Johnson ties `allB`; v10's time-dependent bound is stronger at $(1,2)$ |
| $m\ge2$, $2\le k\le m/2$ | 45 | 26 | `allD` is stronger in the other 19 |
| $m\ge2$, $k\ge m$ | 55 | 54 | `allD` wins at $(2,2)$ |
| Total | 110 | 80 | 20 strict `allD` wins and 10 one-slot ties in the baseline-only comparison |

The 20 strict separations $U_J<\mathrm{allD}$ are the cells with $k=2,m\ge2$, with $k=4,m\ge16$, and with $k=8,m\ge256$. There are 62 gains greater than $1\%$ and 43 greater than $5\%$. The rounded `+1.00%` entry at $(2,4)$ is below the strict $1\%$ threshold and must not be counted from its display rounding.

For the published baseline-only comparison, coverage at $L/U_{\rm alg}\ge0.9$ is $33\to64$ and at $L/U_{\rm alg}\ge0.95$ is $6\to12$. Including the time-dependent $(1,2)$ lower bound gives $34\to65$ and $7\to13$, respectively. These additional counts have the paper-proof status of that bound. They are distinct summaries, not replacements for the reported baseline counts.

The six upper bounds stored in Kadlec's comparison JSON use coarser coefficient rounding than the v10 source table. Normalizing the full-precision endpoints gives slightly smaller upper bounds and leaves these coverage counts unchanged. Use the full-precision endpoints in the eventual joint artifact. A ratio of lower and upper certificates measures the width of a bracket; it is not a measured speedup over the actual execution cost of an algorithm.

## Section plan and page budget

Target: 44 pages of main text including references, within the 30 to 45 page range. Part I has 12 pages specifically for Find-Any, in addition to the shared introduction and model. Appendices carry detailed calculations and long tables. Page counts are planning estimates.

| Section | Content and principal sources | Lead author | Pages |
|---|---|---|---:|
| 1. Introduction | Combined Find-Any and Find-All questions, independent lower-bound derivations, priority, established and conditional contributions | Moenius, with Kadlec | 3 |
| 2. Model and normalization | Classical stopping, synchronous slots, uniform averaging, correctness versus eventual cost, both output relations, frozen specification | Moenius | 3 |
| Part I, 3. Adaptive Find-Any lower bounds | Theorem 1, the common constant, broad-model and frozen-model proofs, scope of the measurable extension | Moenius, with Kadlec | 4 |
| Part I, 4. Finite-$n$ Find-Any strengthenings | Theorem 2, potential profile, dense regime, actual expectation and pointwise one-round floor | Kadlec | 3 |
| Part I, 5. Exact asymptotic Find-Any optimality | Theorem 3, both `IsGLB` directions, all-positive extension, reference upper construction and finite fallback | Kadlec | 3 |
| Part I, 6. Find-Any contracts and verification | Theorem 4, comparison of both bridges, rational strictness, declaration and receipt inventory | Kadlec, with Moenius | 2 |
| Part II, 7. Established Find-All floors | Common adaptive potential, Johnson `allB/allC`, reveal `allD`; Theorem 5 | Moenius | 3 |
| Part II, 8. Non-decomposed parallel adversary | Parity sectors, finite incidence blocks, Gram drop, fixed-cell convergence; Theorems 6 and 7 | Kadlec, with Moenius | 5 |
| Part II, 9. Limiting optimization and certificates | Sign gauge, all-block dominance, Schur and Sturm certificates, low-density primal-dual pairs; Theorems 8 and 9 | Kadlec | 4 |
| Part II, 10. Grid comparisons | Theorem 10, winner matrix, certificate ratios, the 20 Johnson limitations, stronger $(1,2)$ baseline | Both | 3 |
| Part II, 11. Algorithmic upper bounds and tight brackets | Theorems 11 and 12; comparison conventions and finite cutoffs | Moenius and Kadlec | 3 |
| Part II, 12. Find-All specification transfer | Declaration map, historical verification scope, proved synchronous-call transfer, two unconditional cells, remaining general bridge in Theorem 13 | Moenius, with Kadlec | 3 |
| 13. Limitations and open problems | Limit existence, operational versus query-weight cost, remaining algebraic and algorithmic gaps | Both | 2 |
| References | Focused search and formalization bibliography | Both | 3 |
| Total | | | 44 |

| Appendix | Proposed contents | Pages |
|---|---|---:|
| A | Supporting adaptive-model reductions, countable and measurable outcome models, comparison of both Find-Any specification bridges | 5 to 7 |
| B | Finite Johnson block formulas and perturbation details | 6 to 8 |
| C | Exact certificate definitions, independent checks, and rejected controls | 4 to 6 |
| D | Full numerical table, endpoints, upper-bound source and threshold for each cell | 3 to 4 |
| E | Declaration-to-source map for both parts, revisions, verification scope, author contributions and provenance | 3 to 4 |

The exact one-marked-item optimum in v10 `exact`, the reset-loop analysis in `upper`, and the cost variants in `costs` remain contextual results cited to the solo work. The matching upper construction enters Part I to explain sharpness, with prior algorithmic credit retained. v10 `measurable`, `finite_memory`, `correspondence`, `corr_mk`, `query_weight`, and Appendix F supply scope qualifications for Appendix A. The larger measurable-outcome model is not automatically a theorem of the finite-workspace Find-All specification. v10 `exist` and `limits` supply the unresolved limit-existence discussion. Kadlec's unrelated benchmark constructions are outside this paper's proposed scope.

## Lean bridge: proved cases and remaining work

| Statement | Contribution and interface | Present status and next step |
|---|---|---|
| L1. One-call parity-sector transfer | Moenius supplies `GroverParallel.ParitySlots.hH_parallel_parity` and `GroverParallel.fa_floor_core_parity`; Kadlec reviews the parity-sector statement. | Proved for arbitrary slot and target counts. Inactive markers, repeated-address cancellation and the empty sector are included. The floor has no factor $m$ loss. Lean, not yet five-checked. |
| L2. Finite-$N$ generalized parity-sign Johnson `HY` | Kadlec leads the general block algebra and perturbation argument; Moenius connects the potential to the specification. | The $(2,2)$ specification floor and the complete $(4,4)$ representation, objective limit and specification floor are proved in `lean/moenius_findall/`. Both are Lean, not yet five-checked. The general bridge remains open for the other 108 cells and is proposed for arXiv v2. |

The remaining general argument needs a two-sided error estimate unless a one-sided estimate is independently established. Sampled finite dominant block norms can exceed one, so a limiting norm certificate cannot be reused unchanged at finite $N$. Rescaling with strict slack must absorb the finite-$N$ error. The $(4,4)$ proof provides a complete finite representation and a uniform entrywise error envelope for its fixed witness; it does not settle every grid cell.

Five-checker verification of the two new specification theorems remains a separate step. Further cells require their own proved representation and objective transfer, followed by independent verification. No timetable promotes a conditional cell to an unconditional result.

## Author contributions

Moenius contributes an independent derivation of the matching Find-Any adaptive lower-bound constant, with the single-target lower bound public first on 25 November 2026, the operational expected-query model and its broader outcome-space developments, the specification-side Lean lower bounds and rational floors, the established Find-All Johnson and reveal floors, the time-dependent $(1,2)$ certificate, and the six small-cell upper constructions. Moenius also contributes the unconditional $(2,2)$ and $(4,4)$ Find-All specification theorems in `lean/moenius_findall/`, labelled Lean, not yet five-checked. Moenius leads the manuscript and correspondence. The broader single-target results retain the v10 work's stated proof-status limits.

Kadlec contributes an independent concurrent derivation of the same Find-Any lower-bound constant, the all-positive-$(m,k)$ `IsGLB` theorem with lower and sharpness directions in Lean, the sharpened finite-$n$ and pointwise one-round bounds, and the explicit submission-to-`Feasible` specification bridge. Kadlec also contributes the non-decomposed parallel Johnson analysis, limiting-program optimization, Arb cell certificates, the limiting-path Lean core, and independent verification of Moenius's pinned developments. Kadlec's existing weak-filter construction supplies the large-cell algorithmic upper bound. The general finite-instance bridge beyond the two proved cells remains work in progress. The Find-Any upgrade verification claims retain the receipt qualifications above until the corresponding artifacts are bound.

The authors jointly lead the model reconciliation, remaining general finite-instance Find-All theorem, comparison policy, and final mathematical review. Credit the upstream quantum semantics and reference algorithms separately. The shared lower-bound constant is presented with both independent derivations and the recorded public chronology. The numerical constant's earlier algorithmic appearance and weak-measurement precedents are not claimed as discoveries of this joint paper. The authors should agree the paper's research-provenance statement.

## Questions for Kadlec

These six questions concern the proposed submission and division of the remaining work. The combined scope is already agreed.

1. Does Kadlec agree to the proposed joint arXiv v1 on Monday 7 December 2026, with Find-Any complete, the two unconditional Find-All cells included, and the other 108 cells retaining the open bridge qualification? Are the section leads and review dates feasible, with Moenius first and corresponding author?
2. Which exact general finite parity-block statement and two-sided error envelope should L2 target beyond the proved $(2,2)$ and $(4,4)$ cells, and which uniform argument covers signed, $N$-dependent adversaries? The sampled norms require a correction to the upgrade plan's “from below” wording.
3. Can the complete even-$k$ balanced-interval existence and uniqueness argument be supplied, or should Theorem 9 be restricted to individually certified cells?
4. Can the full primal vectors, dual multipliers and interval endpoints be supplied as one reproducible mathematical artifact?
5. Can the four Find-Any upgrade modules and their named five-checker receipts be supplied at a common pin, together with the applicable weak-filter receipts and finite-cutoff evidence? The current bundle omits the former and gives conflicting verification tiers for the latter. Can Kadlec also arrange five-checker verification of the two new unconditional Find-All theorems?
6. Can the comparison policy be fixed now: report baseline-only coverage separately from coverage including the time-dependent $(1,2)$ floor, and use full-precision v10 endpoints for the six upper bounds?

## Proposed joint arXiv timetable

The authors' current target is a joint arXiv v1 on Monday 7 December 2026. This is a proposal for Kadlec to agree to. Find-Any is complete in the proposed submission. Find-All includes the unconditional $(2,2)$ and $(4,4)$ Lean results, labelled Lean, not yet five-checked, and states the finite-$N$ bridge as open for the other 108 cells. The abstract, theorem statements and numerical comparisons must retain that distinction.

All dates below are planning targets in PST. Submission remains an author decision after review. Kadlec is holding the unannounced solo Find-Any arXiv submission for the combined paper, following the 1 December agreement.

| Date | Deliverable and decision |
|---|---|
| 4 December 2026 | Agree the theorem list, section leads and Monday submission proposal. Bind the Find-Any sources to their verification receipts. Review the two new Find-All theorem statements and resolve comparison and weak-filter verification qualifications. |
| 5 December 2026 | Complete the combined manuscript, declaration map and numerical tables. Supply the even-$k$ existence argument or restrict that assertion to individually certified cells. Preserve the distinction between proved cells and conditional comparisons. |
| 6 December 2026 | Complete independent mathematical reading and both authors' final review. Confirm that each verification label matches the supplied evidence. |
| Monday 7 December 2026 | Target joint arXiv v1 after both authors approve. Find-Any is complete. The general Find-All bridge remains open except for the two unconditional cells. |
| Once the remaining bridge is proved and independently verified | Prepare joint arXiv v2 with the proved finite-instance scope, verification receipts and updated comparisons. Promote only cells covered by the completed theorem. |

Completing the remaining general bridge is not a condition for the proposed initial submission. Any unresolved evidence qualification remains explicit in the manuscript.
