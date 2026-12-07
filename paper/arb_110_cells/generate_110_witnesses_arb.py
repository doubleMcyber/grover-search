#!/usr/bin/env python3
"""Standalone witness generator for all 110 open GroverFindAll (k >= 2) cells.

Generates `arb_110_witnesses.json` containing:
- All 10 one-slot cells (m = 1): analytic exact 2/pi
- All 45 low-density cells (2 <= k <= m/2): exact balanced interval [L, R]
- All 55 multi-slot k >= m cells: primal weight vector c (17-digit decimals),
  Sturm slack epsilon, and sparse active LP dual cuts (b, alpha, v) + box multipliers beta.

The heuristic optimizer (SciPy/NumPy/HiGHS) is NOT part of the trusted verification base:
run `verify_110_cells_arb.py` (which uses ONLY `python-flint` 256-bit Arb) to independently
certify every single one of the 110 cells from `arb_110_witnesses.json`.
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path

import flint
import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

flint.ctx.threads = 1
flint.ctx.prec = 256

HERE = Path(__file__).resolve().parent


def top_eig_tridiag(off: np.ndarray) -> tuple[float, np.ndarray]:
    L = len(off)
    if L == 0:
        return 0.0, np.array([1.0])
    if L == 1:
        return float(abs(off[0])), np.array([math.sqrt(0.5), math.sqrt(0.5)])
    if float(np.max(off)) == 0.0:
        v = np.zeros(L + 1)
        v[0] = 1.0
        return 0.0, v
    d = np.zeros(L + 1, dtype=np.float64)
    w, v = eigh_tridiagonal(d, off, select="i", select_range=(L, L))
    vec = np.abs(v[:, 0])
    nrm = float(np.linalg.norm(vec))
    if nrm > 0:
        vec /= nrm
    return float(w[0]), vec


def upsample_c(c_half: np.ndarray, k_new: int) -> np.ndarray:
    k_old = len(c_half)
    x_old = np.linspace(0.0, 1.0, k_old)
    x_new = np.linspace(0.0, 1.0, k_new)
    return 0.5 * np.interp(x_new, x_old, c_half)


def solve_k_ge_m(m: int, k: int, warm_c: np.ndarray | None = None) -> dict:
    t0 = time.monotonic()
    r_arr = np.arange(k, dtype=np.float64)
    w = 0.5 / np.sqrt(k - r_arr)
    sw_full = np.sqrt(np.arange(1, m + 1, dtype=np.float64) * (m - np.arange(0, m, dtype=np.float64)))
    Ls = [min(m, k - b) for b in range(k)]

    ub = np.zeros(k, dtype=np.float64)
    for r in range(k):
        max_sw = 0.0
        for b in range(max(0, r - m + 1), r + 1):
            t = r - b
            if t < Ls[b] and sw_full[t] > max_sw:
                max_sw = sw_full[t]
        ub[r] = 1.0 / max_sw

    def eval_all(c_vec: np.ndarray):
        max_n = 0.0
        wb = 0
        wvec = None
        for b in range(k):
            L = Ls[b]
            nrm, vec = top_eig_tridiag(c_vec[b : b + L] * sw_full[:L])
            if nrm > max_n:
                max_n = nrm
                wb = b
                wvec = vec
        return float(np.dot(w, c_vec)) / max_n, max_n, wb, wvec

    inits = [np.full(k, 1.0 / m, dtype=np.float64)]
    if warm_c is not None:
        inits.append(np.maximum(warm_c, 1e-12))
    inits.append(np.array([1.0 / math.sqrt((r + 1) * (m - r)) if r < m // 2 else 2.0 / m for r in range(k)]))

    best_primal_val = 0.0
    best_c = None
    seed_cuts: list[tuple[int, np.ndarray]] = []
    for c0 in inits:
        val, nrm, wb, wvec = eval_all(c0)
        seed_cuts.append((wb, wvec))
        if val > best_primal_val:
            best_primal_val = val
            best_c = c0 / nrm

    if k >= 32:
        c_ma = best_c.copy()
        c_ma /= float(np.dot(w, c_ma))
        stride = max(1, k // 40)
        active = sorted(set(list(range(0, k, stride)) + [0, max(0, k - m), max(0, k - m // 2), k - 1]))
        ma_steps = 200 if k <= 256 else (160 if k <= 512 else 120)
        for step in range(ma_steps):
            full_pass = (step % 20 == 19) or (step == ma_steps - 1)
            b_iter = range(k) if full_pass else active
            max_n = 0.0
            wb = 0
            wvec = None
            for b in b_iter:
                L = Ls[b]
                nrm, vec = top_eig_tridiag(c_ma[b : b + L] * sw_full[:L])
                if nrm > max_n:
                    max_n = nrm
                    wb = b
                    wvec = vec
            if wb not in active:
                active.append(wb)
            if full_pass:
                val = float(np.dot(w, c_ma)) / max_n
                if val > best_primal_val:
                    best_primal_val = val
                    best_c = c_ma / max_n
                if len(seed_cuts) < 120:
                    seed_cuts.append((wb, wvec))
            L = Ls[wb]
            g_norm = np.zeros(k, dtype=np.float64)
            g_norm[wb : wb + L] = 2.0 * wvec[:-1] * wvec[1:] * sw_full[:L]
            grad = w / float(np.dot(w, c_ma)) - g_norm / max_n
            lr = 0.25 / math.sqrt(step + 6.0)
            delta = c_ma * grad
            scale = float(np.max(np.abs(delta))) + 1e-14
            c_ma = c_ma * np.exp(np.clip(lr * delta / scale, -0.2, 0.2))
            c_ma /= float(np.dot(w, c_ma))

        for b in range(k):
            L = Ls[b]
            nrm, vec = top_eig_tridiag(best_c[b : b + L] * sw_full[:L])
            if nrm >= 0.995:
                seed_cuts.append((b, vec))

    cuts_b: list[int] = []
    cuts_v: list[np.ndarray] = []
    rows_idx: list[np.ndarray] = []
    rows_val: list[np.ndarray] = []

    def add_cut(b: int, vec: np.ndarray):
        L = Ls[b]
        v = np.abs(vec)
        nrm = float(np.linalg.norm(v))
        if nrm <= 0:
            return
        v = v / nrm
        vals = 2.0 * v[:-1] * v[1:] * sw_full[:L]
        mask = vals >= 1e-12
        if not np.any(mask):
            return
        idx = np.arange(b, b + L, dtype=np.int32)[mask]
        cuts_b.append(b)
        cuts_v.append(v)
        rows_idx.append(idx)
        rows_val.append(vals[mask])

    lgamma_m = math.lgamma(m + 1)
    log_v_bin = np.array(
        [0.5 * (lgamma_m - math.lgamma(t + 1) - math.lgamma(m - t + 1) - m * math.log(2.0)) for t in range(m + 1)]
    )
    v_bin_full = np.exp(log_v_bin - np.max(log_v_bin))
    v_bin_full /= np.linalg.norm(v_bin_full)

    for b in range(k):
        L = Ls[b]
        if L == m:
            add_cut(b, v_bin_full)
        else:
            v_sin = np.sin(math.pi * (np.arange(L + 1) + 1.0) / (L + 2.0))
            add_cut(b, v_sin)
        if L >= 2 and k <= 128:
            add_cut(b, np.ones(L + 1))

    seen_seed_b = set()
    for b, vec in reversed(seed_cuts):
        if b not in seen_seed_b:
            seen_seed_b.add(b)
            add_cut(b, vec)

    best_dual_ub = float("inf")
    last_dual_mults = None
    last_lp_cuts = 0

    tol = 1e-6 if k <= 32 else (5e-5 if k <= 128 else (5e-4 if k <= 512 else 2e-3))
    max_iter = 90 if k <= 32 else (55 if k <= 128 else (32 if k <= 512 else 24))
    use_box = k >= 32
    center = best_c.copy()
    box_rad = 0.35 if k >= 256 else 0.75

    def solve_lp_safe(A_ub, b_ub, bounds):
        res = linprog(-w, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        if not res.success or res.x is None:
            res = linprog(-w, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs-ds", options={"presolve": False})
        if not res.success or res.x is None:
            res = linprog(-w, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs-ipm")
        return res

    def build_A():
        n_cuts = len(rows_idx)
        indptr = np.zeros(n_cuts + 1, dtype=np.int32)
        total_nnz = sum(len(r) for r in rows_idx)
        indices = np.empty(total_nnz, dtype=np.int32)
        data = np.empty(total_nnz, dtype=np.float64)
        pos = 0
        for i in range(n_cuts):
            ln = len(rows_idx[i])
            indices[pos : pos + ln] = rows_idx[i]
            data[pos : pos + ln] = rows_val[i]
            pos += ln
            indptr[i + 1] = pos
        return csr_matrix((data, indices, indptr), shape=(n_cuts, k)), n_cuts

    for it in range(max_iter):
        A_ub, n_cuts = build_A()
        b_ub = np.ones(n_cuts, dtype=np.float64)
        unrestricted = (not use_box) or (it == 0) or (it % 4 == 3) or (it == max_iter - 1)
        if unrestricted:
            bounds = [(0.0, float(ub[r])) for r in range(k)]
        else:
            bounds = [
                (max(0.0, float(center[r] - box_rad * ub[r])), min(float(ub[r]), float(center[r] + box_rad * ub[r])))
                for r in range(k)
            ]

        res = solve_lp_safe(A_ub, b_ub, bounds)
        if not res.success or res.x is None:
            if not unrestricted:
                bounds = [(0.0, float(ub[r])) for r in range(k)]
                unrestricted = True
                res = solve_lp_safe(A_ub, b_ub, bounds)
            if not res.success or res.x is None:
                break
        c_lp = np.maximum(res.x, 0.0)
        lp_val = float(np.dot(w, c_lp))

        if unrestricted and lp_val < best_dual_ub and res.ineqlin is not None and res.ineqlin.marginals is not None:
            best_dual_ub = lp_val
            upper_m = -res.upper.marginals if (res.upper is not None and res.upper.marginals is not None) else np.zeros(k)
            last_dual_mults = (-res.ineqlin.marginals, upper_m)
            last_lp_cuts = n_cuts

        max_n = 0.0
        violating = []
        for b in range(k):
            L = Ls[b]
            nrm, vec = top_eig_tridiag(c_lp[b : b + L] * sw_full[:L])
            if nrm > max_n:
                max_n = nrm
            if nrm > 1.0 + 1e-8:
                violating.append((nrm, b, vec))

        primal_val = lp_val / max_n
        improved = False
        if primal_val > best_primal_val:
            best_primal_val = primal_val
            best_c = c_lp / max_n
            center = best_c.copy()
            improved = True

        if use_box and not improved:
            for alpha_ls in (0.5, 0.2):
                c_mid = (1.0 - alpha_ls) * center + alpha_ls * (c_lp / max_n)
                m_nrm = 0.0
                for b in range(k):
                    L = Ls[b]
                    nrm_m, vec_m = top_eig_tridiag(c_mid[b : b + L] * sw_full[:L])
                    if nrm_m > m_nrm:
                        m_nrm = nrm_m
                    if nrm_m > 1.0 + 1e-7:
                        violating.append((nrm_m, b, vec_m))
                mid_val = float(np.dot(w, c_mid)) / m_nrm
                if mid_val > best_primal_val:
                    best_primal_val = mid_val
                    best_c = c_mid / m_nrm
                    center = best_c.copy()
                    improved = True
                    break

        if use_box and not unrestricted:
            box_rad = min(1.0, box_rad * 1.2) if improved else max(0.005, box_rad * 0.55)

        gap = (best_dual_ub / best_primal_val - 1.0) if best_dual_ub < float("inf") else float("inf")
        if gap <= tol or not violating:
            if not unrestricted:
                bounds_u = [(0.0, float(ub[r])) for r in range(k)]
                res_u = solve_lp_safe(A_ub, b_ub, bounds_u)
                if res_u.success and res_u.x is not None and res_u.ineqlin is not None and res_u.ineqlin.marginals is not None:
                    u_val = float(np.dot(w, np.maximum(res_u.x, 0.0)))
                    if u_val < best_dual_ub:
                        best_dual_ub = u_val
                        upper_m = -res_u.upper.marginals if (res_u.upper is not None and res_u.upper.marginals is not None) else np.zeros(k)
                        last_dual_mults = (-res_u.ineqlin.marginals, upper_m)
                        last_lp_cuts = n_cuts
                    gap = best_dual_ub / best_primal_val - 1.0
                    if gap <= tol or not violating:
                        break
            else:
                break

        violating.sort(key=lambda x: x[0], reverse=True)
        max_add = 48 if k <= 128 else (40 if k <= 512 else 32)
        seen_b = set()
        added = 0
        for nrm, b, vec in violating:
            if b in seen_b:
                continue
            seen_b.add(b)
            add_cut(b, vec)
            added += 1
            if added >= max_add:
                break

    if last_dual_mults is None:
        A_ub, n_cuts = build_A()
        b_ub = np.ones(n_cuts, dtype=np.float64)
        bounds_u = [(0.0, float(ub[r])) for r in range(k)]
        res_u = solve_lp_safe(A_ub, b_ub, bounds_u)
        if res_u.success and res_u.x is not None and res_u.ineqlin is not None and res_u.ineqlin.marginals is not None:
            u_val = float(np.dot(w, np.maximum(res_u.x, 0.0)))
            if u_val < best_dual_ub:
                best_dual_ub = u_val
                upper_m = -res_u.upper.marginals if (res_u.upper is not None and res_u.upper.marginals is not None) else np.zeros(k)
                last_dual_mults = (-res_u.ineqlin.marginals, upper_m)
                last_lp_cuts = n_cuts

    _, max_n, _, _ = eval_all(best_c)
    best_c = best_c / max_n

    alpha_f, beta_f = last_dual_mults
    dual_cuts = []
    for j in range(last_lp_cuts):
        aj = float(alpha_f[j])
        if aj > 1e-15:
            dual_cuts.append({
                "b": int(cuts_b[j]),
                "alpha": f"{aj:.17g}",
                "v": [f"{float(x):.17g}" for x in cuts_v[j]],
            })
    dual_beta = [[r, f"{float(beta_f[r]):.17g}"] for r in range(k) if float(beta_f[r]) > 1e-15]

    return {
        "c_arr": best_c,
        "c": [f"{max(0.0, float(x)):.17g}" for x in best_c],
        "dual_cuts": dual_cuts,
        "dual_beta": dual_beta,
        "sec": round(time.monotonic() - t0, 2),
    }


def main():
    t_all = time.monotonic()
    ivs_45 = json.loads((HERE / "low_density_45_intervals.json").read_text(encoding="utf-8"))
    grid = [2**i for i in range(11)]

    witnesses = {}
    k_ge_m_prev: dict[tuple[int, int], np.ndarray] = {}

    for m in grid:
        for k in grid:
            if k == 1:
                continue
            key = f"{m},{k}"
            if m == 1:
                witnesses[key] = {"mode": "exact_1slot"}
            elif k <= m // 2:
                witnesses[key] = {"mode": "balanced_interval", "interval": ivs_45[key]}
            else:
                warm = upsample_c(k_ge_m_prev[(m // 2, k // 2)], k) if (m // 2, k // 2) in k_ge_m_prev else None
                sol = solve_k_ge_m(m, k, warm_c=warm)
                k_ge_m_prev[(m, k)] = sol["c_arr"]
                witnesses[key] = {
                    "mode": "multiblock_sturm_lp",
                    "c": sol["c"],
                    "dual_cuts": sol["dual_cuts"],
                    "dual_beta": sol["dual_beta"],
                }
                print(
                    f"  ({m:4d},{k:4d}): cuts={len(sol['dual_cuts']):4d}, beta={len(sol['dual_beta']):3d} [{sol['sec']:.2f}s]",
                    flush=True,
                )

    out_path = HERE / "arb_110_witnesses.json"
    out_path.write_text(json.dumps(witnesses, separators=(",", ":")), encoding="utf-8")
    print(f"Wrote {out_path.name} ({out_path.stat().st_size:,} bytes) in {time.monotonic() - t_all:.1f}s")


if __name__ == "__main__":
    main()
