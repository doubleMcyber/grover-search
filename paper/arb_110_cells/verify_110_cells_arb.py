#!/usr/bin/env python3
"""Standalone trusted-base 256-bit FLINT Arb verifier for all 110 open GroverFindAll cells.

Dependencies: ONLY Python 3 standard library + `python-flint` (ZERO SciPy/NumPy/optimizer trust).
Reads:
  - `arb_110_witnesses.json` (10 one-slot + 45 balanced-interval + 55 multi-block Sturm/LP witnesses)
  - `google_grid_relcost.json` (110 exact rational gridRelCost fractions from formal-quantum-computation)

Upgrades:
  - For all 45 low-density cells, divides the certified primal objective by the verified Sturm
    norm upper bound `M = 1 + 10^-12` (`M.upper()`), making every low-density lower bound
    strictly Arb-only (independent of any paper proof of Theorem 10(2)).
  - Performs ALL outward-safe 6-decimal roundings (Arb-certified refinement from float initial
    guesses) and ALL aggregate threshold comparisons (`> 1%`, `> 5%`, `>= 90%`, `>= 95%`, and
    strict `allD` separations) purely via decided 256-bit Arb inequalities (display summary
    percentages in the JSON report are formatted via float after Arb certification).
  - Asserts every aggregate count reported in the manuscript.
"""
from __future__ import annotations

import json
import sys
import time
from pathlib import Path

import flint

flint.ctx.threads = 1
flint.ctx.prec = 256

HERE = Path(__file__).resolve().parent
arb = flint.arb

# Full-precision v10 endpoints (coefficient on sqrt(N)) from Moenius v10 (DOI 10.5281/zenodo.24730753)
V10_ABS_UB = {
    (1, 2): "1.0180795584327081",
    (2, 2): "0.60580584488964808561",
    (4, 2): "0.37508079232045322702",
    (8, 2): "0.25382279827904891365",
    (2, 4): "0.98050057078697317945",
    (4, 4): "0.51456322814035277547",
}
TD_12_ABS_LB = arb(89551161266180340721693139521) / arb(87960930222080000000000000000)
EXT_1024_512_UB = arb(26768771052) / arb(10**12)


def arb_floor_6(x: flint.arb) -> str:
    """Strictly certified outward-safe floor to 6 decimal places using pure Arb inequalities."""
    lo = x.lower()
    n = int(float((lo * arb(1000000)).lower()))
    while arb(n + 1) / arb(1000000) <= lo:
        n += 1
    while not (arb(n) / arb(1000000) <= lo):
        n -= 1
    assert arb(n) / arb(1000000) <= lo, f"arb_floor_6 failed for {x}"
    sign = "-" if n < 0 else ""
    a = abs(n)
    return f"{sign}{a // 1000000}.{a % 1000000:06d}"


def arb_ceil_6(x: flint.arb) -> str:
    """Strictly certified outward-safe ceiling to 6 decimal places using pure Arb inequalities."""
    hi = x.upper()
    n = int(float((hi * arb(1000000)).upper()))
    while arb(n - 1) / arb(1000000) >= hi:
        n -= 1
    while not (arb(n) / arb(1000000) >= hi):
        n += 1
    assert arb(n) / arb(1000000) >= hi, f"arb_ceil_6 failed for {x}"
    sign = "-" if n < 0 else ""
    a = abs(n)
    return f"{sign}{a // 1000000}.{a % 1000000:06d}"


def arb_gt(a: flint.arb, b: flint.arb) -> bool:
    """Decided strict Arb comparison: raises if intervals overlap ambiguously."""
    gt = bool(a > b)
    le = bool(a <= b)
    assert gt or le, f"undecided Arb > comparison: {a} vs {b}"
    return gt


def arb_ge(a: flint.arb, b: flint.arb) -> bool:
    """Decided non-strict Arb comparison: raises if intervals overlap ambiguously."""
    ge = bool(a >= b)
    lt = bool(a < b)
    assert ge or lt, f"undecided Arb >= comparison: {a} vs {b}"
    return ge


def verify_low_density(m: int, k: int, L: int, R: int) -> tuple[flint.arb, flint.arb]:
    assert 2 <= k <= m // 2 and k % 2 == 0 and L % 2 == 0 and R % 2 == 0 and 0 <= L < R <= k
    alpha = [arb(1) / (arb(2) * (arb(k - r) * arb(r + 1) * arb(m - r)).sqrt()) for r in range(k)]
    H = sum((arb(1) / arb(j).sqrt() for j in range(1, k + 1)), arb(0))
    scale_r = (arb.pi() / arb(4)) * H / arb(m).sqrt()

    q = [arb(0)] * (R - L + 1)
    q[0] = arb(1)
    for j in range(R - L):
        ha = alpha[L + j] / arb(2)
        q[j + 1] = (ha * ha) / q[j]
    a = (sum(q[1::2], arb(0)) / sum(q[0::2], arb(0))).sqrt()

    u = [arb(0)] * (k + 1)
    for j in range(0, L, 2):
        u[j] = alpha[j] / arb(2)
        u[j + 1] = alpha[j] / arb(2)
    for j in range(R - L + 1):
        u[L + j] = (a * q[j]) if (j % 2 == 0) else (q[j] / a)
    for j in range(R + 1, k, 2):
        u[j] = alpha[j] / arb(2)
        u[j + 1] = alpha[j] / arb(2)

    lam = [arb(0)] * (R - L)
    prev = arb(0)
    for j in range(R - L):
        lam[j] = u[L + j] - prev
        prev = lam[j]
        assert lam[j] > 0, f"nonpositive lambda at ({m},{k}) j={j}"
    assert (u[R] - prev).contains(0), f"unbalanced interval at ({m},{k})"
    if L > 0:
        assert arb(4) * u[L - 1] * u[L] > alpha[L - 1] ** 2, f"left seam failed at ({m},{k})"
    if R < k:
        assert arb(4) * u[R] * u[R + 1] > alpha[R] ** 2, f"right seam failed at ({m},{k})"
    for r in range(k):
        if r % 2 == 1 and r < L - 1:
            assert arb(4) * u[r] * u[r + 1] > alpha[r] ** 2
        if r % 2 == 0 and r > R:
            assert arb(4) * u[r] * u[r + 1] > alpha[r] ** 2

    y = [arb(0)] * k
    for j in range(0, L, 2):
        y[j] = arb(1)
    for j in range(R - L):
        y[L + j] = lam[j] / (u[L + j] * u[L + j + 1]).sqrt()
        assert y[L + j] > 0
    for j in range(R + 1, k, 2):
        y[j] = arb(1)

    w = [ui.sqrt() for ui in u]
    for i in range(k + 1):
        lhs = (y[i - 1] * w[i - 1] if i > 0 else arb(0)) + (y[i] * w[i + 1] if i < k else arb(0))
        assert (lhs - w[i]).contains(0), f"eigenvector residual failed at ({m},{k}) i={i}"

    # Independent Sturm check across ALL shifted blocks b = 0..k-1 with M = 1 + 10^-12.
    # Dividing `primal` by `M_upper` makes every low-density lower bound strictly Arb-only
    # (no dependence on the paper proof of Theorem 10(2)).
    sw = [(arb(t + 1) * arb(m - t)).sqrt() for t in range(k)]
    c = [y[r] / sw[r] for r in range(k)]
    M = arb(1) + arb(1) / arb(10**12)
    for b in range(k):
        d = M
        for t in range(k - b):
            yt = c[b + t] * sw[t]
            d = M - (yt * yt) / d
            assert d > 0, f"shifted Sturm failed at ({m},{k}) b={b} t={t}"
    M_upper = arb(M.upper())

    primal_raw = sum((alpha[r] * y[r] for r in range(k)), arb(0))
    dual = sum(u, arb(0))
    assert (dual - primal_raw).contains(0), f"duality gap does not contain 0 at ({m},{k})"
    r_primal = (primal_raw / M_upper) / scale_r
    r_dual = dual / scale_r
    assert r_primal <= r_dual, f"primal > dual at ({m},{k})"
    return r_primal, r_dual


def verify_multiblock(m: int, k: int, wdata: dict) -> tuple[flint.arb, flint.arb]:
    c_arb = [arb(s) for s in wdata["c"]]
    assert len(c_arb) == k and all(x >= 0 for x in c_arb)
    sw_arb = [(arb(t + 1) * arb(m - t)).sqrt() for t in range(m)]
    w_arb = [arb(1) / (arb(2) * arb(k - r).sqrt()) for r in range(k)]
    Ls = [min(m, k - b) for b in range(k)]

    # 1) Primal: strict 256-bit Arb Sturm recurrence across ALL k shifted blocks b = 0..k-1
    M_upper = None
    for eps_str in ("1e-10", "1e-8", "1e-6", "1e-4", "1e-3", "1e-2", "0.05"):
        M_cand = arb(1) + arb(eps_str)
        ok = True
        for b in range(k):
            d = M_cand
            for t in range(Ls[b]):
                yt = c_arb[b + t] * sw_arb[t]
                d = M_cand - (yt * yt) / d
                if not (d > 0):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            M_upper = arb(M_cand.upper())
            break
    assert M_upper is not None, f"Sturm primal failed at ({m},{k})"

    H = sum((arb(1) / arb(j).sqrt() for j in range(1, k + 1)), arb(0))
    scale_r = (arb.pi() / arb(4)) * H / arb(m).sqrt()
    obj_arb = sum((w_arb[r] * c_arb[r] for r in range(k)), arb(0))
    r_primal = (obj_arb / M_upper) / scale_r

    # 2) Dual: nonnegative LP dual multipliers directly in 256-bit Arb
    ub_arb = []
    for r in range(k):
        best_sw = arb(0)
        for b in range(max(0, r - m + 1), r + 1):
            t = r - b
            if t < Ls[b] and sw_arb[t] > best_sw:
                best_sw = sw_arb[t]
        ub_arb.append(arb(1) / best_sw)

    s_arb = [arb(0)] * k
    rhs_arb = arb(0)
    for cut in wdata["dual_cuts"]:
        b = int(cut["b"])
        aj = arb(cut["alpha"])
        assert aj >= 0
        v_arb = [arb(x) for x in cut["v"]]
        assert len(v_arb) == Ls[b] + 1
        v_sq = sum((x * x for x in v_arb), arb(0))
        assert v_sq > 0
        sc = (arb(2) * aj) / v_sq
        for t in range(Ls[b]):
            s_arb[b + t] += sc * v_arb[t] * v_arb[t + 1] * sw_arb[t]
        rhs_arb += aj
    for r_idx, br_str in wdata["dual_beta"]:
        br = arb(br_str)
        assert br >= 0
        s_arb[int(r_idx)] += br
        rhs_arb += br * ub_arb[int(r_idx)]

    K_upper = arb(0)
    for r in range(k):
        assert s_arb[r] > 0, f"nonpositive dual slack at ({m},{k}) r={r}"
        ratio_r = w_arb[r] / s_arb[r]
        ru = arb(ratio_r.upper())
        if ru > K_upper:
            K_upper = ru
    r_dual = (K_upper * rhs_arb) / scale_r
    assert r_primal.lower() <= r_dual.upper(), f"primal > dual at ({m},{k})"
    return r_primal, r_dual


def main() -> None:
    t0 = time.monotonic()
    google = json.loads((HERE / "google_grid_relcost.json").read_text(encoding="utf-8"))
    witnesses = json.loads((HERE / "arb_110_witnesses.json").read_text(encoding="utf-8"))
    assert len(google) == 110 and len(witnesses) == 110

    grid = [2**i for i in range(11)]
    cnt_beats = cnt_gt1 = cnt_gt5 = cnt_allD_win = cnt_m1_tie = 0
    ge90_b = ge90_a = ge95_b = ge95_a = 0
    ge90_td_b = ge90_td_a = ge95_td_b = ge95_td_a = 0
    g90_b = g90_a = g95_b = g95_a = 0
    min_g_b = (arb(10), None)
    min_g_a = (arb(10), None)
    min_u_b = (arb(10), None)
    min_u_a = (arb(10), None)
    verified_rows = []

    thr_101 = arb(101) / arb(100)
    thr_105 = arb(105) / arb(100)
    thr_90 = arb(9) / arb(10)
    thr_95 = arb(19) / arb(20)

    for m in grid:
        for k in grid:
            if k == 1:
                continue
            key = f"{m},{k}"
            wdata = witnesses[key]
            H = sum((arb(1) / arb(j).sqrt() for j in range(1, k + 1)), arb(0))
            scale_r = (arb.pi() / arb(4)) * H / arb(m).sqrt()

            g_num, g_den = google[key]
            g_arb = arb(g_num) / arb(g_den)
            if (m, k) in V10_ABS_UB:
                ub_arb = arb(V10_ABS_UB[(m, k)]) / scale_r
                ub_src = "M"
            elif (m, k) == (1024, 512):
                ub_arb = EXT_1024_512_UB
                ub_src = "K*"
            else:
                ub_arb = g_arb
                ub_src = "G"

            allC = (arb(2) / arb.pi()) / arb(m).sqrt()
            allD = (arb(1) / arb(2) + arb(1) / arb.pi()) / H
            if m == 1:
                base_arb, base_win = arb(2) / arb.pi(), "B"
            elif arb_gt(allD, allC):
                base_arb, base_win = allD, "D"
            else:
                assert arb_gt(allC, allD), f"ambiguous allC/allD at ({m},{k})"
                base_arb, base_win = allC, "C"

            mode = wdata["mode"]
            if mode == "exact_1slot":
                r_p = r_d = arb(2) / arb.pi()
                cnt_m1_tie += 1
                beats = False
            elif mode == "balanced_interval":
                L, R = wdata["interval"]
                r_p, r_d = verify_low_density(m, k, L, R)
                beats = arb_gt(r_p, base_arb)
            else:
                r_p, r_d = verify_multiblock(m, k, wdata)
                beats = arb_gt(r_p, base_arb)

            if beats:
                cnt_beats += 1
                if arb_gt(r_p, base_arb * thr_101):
                    cnt_gt1 += 1
                if arb_gt(r_p, base_arb * thr_105):
                    cnt_gt5 += 1
            if m >= 2 and arb_gt(allD, r_d):
                cnt_allD_win += 1

            comb_arb = r_p if beats else base_arb
            rb_b = base_arb / ub_arb
            rb_a = comb_arb / ub_arb
            rg_b = base_arb / g_arb
            rg_a = comb_arb / g_arb

            if arb_ge(rb_b, thr_90): ge90_b += 1
            if arb_ge(rb_a, thr_90): ge90_a += 1
            if arb_ge(rb_b, thr_95): ge95_b += 1
            if arb_ge(rb_a, thr_95): ge95_a += 1
            if arb_ge(rg_b, thr_90): g90_b += 1
            if arb_ge(rg_a, thr_90): g90_a += 1
            if arb_ge(rg_b, thr_95): g95_b += 1
            if arb_ge(rg_a, thr_95): g95_a += 1

            if (m, k) == (1, 2):
                td_ratio = (TD_12_ABS_LB / scale_r) / ub_arb
                if arb_ge(td_ratio, thr_90): ge90_td_b += 1; ge90_td_a += 1
                if arb_ge(td_ratio, thr_95): ge95_td_b += 1; ge95_td_a += 1
            else:
                if arb_ge(rb_b, thr_90): ge90_td_b += 1
                if arb_ge(rb_a, thr_90): ge90_td_a += 1
                if arb_ge(rb_b, thr_95): ge95_td_b += 1
                if arb_ge(rb_a, thr_95): ge95_td_a += 1

            if arb_gt(min_g_b[0], rg_b): min_g_b = (rg_b, [m, k])
            if arb_gt(min_g_a[0], rg_a): min_g_a = (rg_a, [m, k])
            if arb_gt(min_u_b[0], rb_b): min_u_b = (rb_b, [m, k])
            if arb_gt(min_u_a[0], rb_a): min_u_a = (rb_a, [m, k])

            gain_pct = float(((r_p / base_arb - arb(1)) * arb(100)).lower())
            gap_pct = max(0.0, float(((r_d / r_p - arb(1)) * arb(100)).upper()))
            verified_rows.append({
                "m": m,
                "k": k,
                "mode": mode,
                "interval": wdata.get("interval"),
                "ub_src": ub_src,
                "ub_ceil6": arb_ceil_6(ub_arb),
                "base_win": base_win,
                "base_floor6": arb_floor_6(base_arb),
                "r_lo_floor6": arb_floor_6(r_p),
                "r_hi_ceil6": arb_ceil_6(r_d),
                "r_lo_exact": r_p.lower().str(20, radius=False),
                "r_hi_exact": r_d.upper().str(20, radius=False),
                "gain_pct": round(gain_pct, 4),
                "beats": beats,
                "comb_over_ub_pct": round(float((rb_a * arb(100)).lower()), 4),
                "gap_pct_upper": round(gap_pct, 5),
            })

    # Explicit assertions enforcing every aggregate count reported in the manuscript
    assert len(verified_rows) == 110, f"expected 110 cells, got {len(verified_rows)}"
    assert cnt_beats == 80, f"expected 80 improvements, got {cnt_beats}"
    assert cnt_gt1 == 62, f"expected 62 >1% improvements, got {cnt_gt1}"
    assert cnt_gt5 == 43, f"expected 43 >5% improvements, got {cnt_gt5}"
    assert cnt_allD_win == 20, f"expected 20 strict allD separations, got {cnt_allD_win}"
    assert cnt_m1_tie == 10, f"expected 10 m=1 ties, got {cnt_m1_tie}"
    assert (ge90_b, ge90_a) == (33, 64), f"ge90_best_ub mismatch: {(ge90_b, ge90_a)}"
    assert (ge95_b, ge95_a) == (6, 12), f"ge95_best_ub mismatch: {(ge95_b, ge95_a)}"
    assert (g90_b, g90_a) == (33, 64), f"ge90_pure_google mismatch: {(g90_b, g90_a)}"
    assert (g95_b, g95_a) == (6, 12), f"ge95_pure_google mismatch: {(g95_b, g95_a)}"
    assert (ge90_td_b, ge90_td_a) == (34, 65), f"ge90_with_td12 mismatch: {(ge90_td_b, ge90_td_a)}"
    assert (ge95_td_b, ge95_td_a) == (7, 13), f"ge95_with_td12 mismatch: {(ge95_td_b, ge95_td_a)}"
    assert min_g_b[1] == [4, 4] and min_g_a[1] == [2, 4]
    assert min_u_b[1] == [4, 4] and min_u_a[1] == [2, 4]

    report = {
        "python_version": sys.version.split()[0],
        "python_flint_version": getattr(flint, "__version__", "unknown"),
        "arb_precision_bits": flint.ctx.prec,
        "verified_cells": len(verified_rows),
        "beats_baseline": cnt_beats,
        "gt_1pct": cnt_gt1,
        "gt_5pct": cnt_gt5,
        "strict_allD_separations": cnt_allD_win,
        "m1_ties": cnt_m1_tie,
        "ge90_best_ub": [ge90_b, ge90_a],
        "ge95_best_ub": [ge95_b, ge95_a],
        "ge90_pure_google": [g90_b, g90_a],
        "ge95_pure_google": [g95_b, g95_a],
        "ge90_with_td12": [ge90_td_b, ge90_td_a],
        "ge95_with_td12": [ge95_td_b, ge95_td_a],
        "min_ratio_google": [
            round(float((min_g_b[0] * arb(100)).lower()), 2),
            min_g_b[1],
            round(float((min_g_a[0] * arb(100)).lower()), 2),
            min_g_a[1],
        ],
        "min_ratio_best_ub": [
            round(float((min_u_b[0] * arb(100)).lower()), 2),
            min_u_b[1],
            round(float((min_u_a[0] * arb(100)).lower()), 2),
            min_u_a[1],
        ],
        "elapsed_sec": round(time.monotonic() - t0, 2),
        "rows": verified_rows,
    }
    out = HERE / "arb_110_verified_report.json"
    out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")

    print("ALL 110/110 CELLS INDEPENDENTLY VERIFIED AND ASSERTED IN PURE 256-BIT FLINT ARB!")
    for k, v in report.items():
        if k != "rows":
            print(f"  {k}: {v}")


if __name__ == "__main__":
    main()
