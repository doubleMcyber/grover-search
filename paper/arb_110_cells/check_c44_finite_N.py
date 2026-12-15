#!/usr/bin/env python3
"""Zero-dependency reproducible check of the finite-N operator norm excess of unscaled c44.

Computes max_{|B| <= 4} ||M_B^(N)(c44)||_op for the rational (4,4) witness
  c44 = (4083, 1953, 1511, 3736) / 10000
whose limiting shifted tridiagonal block norms satisfy max_b ||T_4^(0,b)(c44)|| <= 0.99957 < 1,
using floating-point Jacobi eigendecompositions of the exact S_B x S_{B^c} tridiagonal ladder
matrices of Appendix B.3 (Proposition 12). Verifies the remark in Section 8.3 that the unscaled
finite-N norm exceeds 1.02 for every even N from 10 to 18 (1.0656 at N = 10 down to 1.0280 at
N = 18) and is still above 1 at N = 20, 30, and 50 (1.0226, 1.0085, 1.0009).
"""
from __future__ import annotations

import math

C44 = (4083 / 10000, 1953 / 10000, 1511 / 10000, 3736 / 10000)


def jacobi_sym_eigh(A: list[list[float]], tol: float = 1e-14, max_sweeps: int = 200) -> tuple[list[float], list[list[float]]]:
    """Elementary Jacobi eigendecomposition of a small real symmetric matrix (stdlib only)."""
    n = len(A)
    M = [row[:] for row in A]
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps * max(1, n * n)):
        p, q, mx = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(M[i][j])
                if v > mx:
                    mx, p, q = v, i, j
        if mx < tol:
            break
        app, aqq, apq = M[p][p], M[q][q], M[p][q]
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 / (tau + math.hypot(1.0, tau))) if tau >= 0 else (-1.0 / (-tau + math.hypot(1.0, tau)))
        c = 1.0 / math.hypot(1.0, t)
        s = t * c
        for i in range(n):
            if i != p and i != q:
                mip, miq = M[i][p], M[i][q]
                M[i][p] = M[p][i] = c * mip - s * miq
                M[i][q] = M[q][i] = s * mip + c * miq
        M[p][p] = app - t * apq
        M[q][q] = aqq + t * apq
        M[p][q] = M[q][p] = 0.0
        for i in range(n):
            vip, viq = V[i][p], V[i][q]
            V[i][p] = c * vip - s * viq
            V[i][q] = s * vip + c * viq
    evals = [M[i][i] for i in range(n)]
    evecs = [[V[row][col] for row in range(n)] for col in range(n)]
    return evals, evecs


def max_finite_N_norm(N: int, m: int = 4, k: int = 4, c: tuple[float, ...] = C44) -> tuple[float, tuple[int, int, int]]:
    d = [c[r] * (N - 2 * r) / (2.0 * math.sqrt((k - r) * (N - k - r))) for r in range(k)]
    w = [sum(d[i] for i in range(r, k)) for r in range(k + 1)]
    lam_k = [(k - r) * (N - k - r + 1) for r in range(k + 1)]

    best_norm = 0.0
    best_lbl = (0, 0, 0)
    for s in range(1, m + 1):
        for a in range(s // 2 + 1):
            for b in range(k - a + 1):
                jmin = max(a, k - (N - s - b))
                jmax = min(s - a, k - b)
                ell = jmax - jmin
                if ell <= 0:
                    continue
                dim = ell + 1
                K = [[0.0] * dim for _ in range(dim)]
                for idx, j in enumerate(range(jmin, jmax + 1)):
                    K[idx][idx] = float((j - a) * (s - a - j + 1) + (k - j - b) * (N - s - k + j - b + 1))
                    if idx + 1 < dim:
                        val = math.sqrt((j + 1 - a) * (s - a - j) * (k - j - b) * (N - s - k + j - b + 1))
                        K[idx][idx + 1] = K[idx + 1][idx] = val
                evals, evecs = jacobi_sym_eigh(K)
                Gamma = [[0.0] * dim for _ in range(dim)]
                for ev, vec in zip(evals, evecs):
                    r_best = min(range(k + 1), key=lambda r: abs(lam_k[r] - ev))
                    assert abs(lam_k[r_best] - ev) < 1e-8, f"eigenvalue mismatch at N={N}: {ev}"
                    wr = w[r_best]
                    for i in range(dim):
                        for j in range(dim):
                            Gamma[i][j] += wr * vec[i] * vec[j]
                Mblk = [[(2.0 * Gamma[i][j] if (i - j) % 2 != 0 else 0.0) for j in range(dim)] for i in range(dim)]
                m_evals, _ = jacobi_sym_eigh(Mblk)
                nrm = max(abs(x) for x in m_evals)
                if nrm > best_norm:
                    best_norm = nrm
                    best_lbl = (s, a, b)
    return best_norm, best_lbl


def main() -> None:
    print("Finite-N dominant block norms (Jacobi eigendecomposition) for unscaled c44 = (4083, 1953, 1511, 3736)/10000:")
    for N in [10, 12, 14, 16, 18, 20, 30, 50, 100, 500, 2000]:
        nrm, lbl = max_finite_N_norm(N)
        print(f"  N = {N:4d}: max_|B|<=4 ||M_B^(N)(c44)||_op = {nrm:.6f}  (attained at (s,a,b)={lbl})")
        if N <= 18:
            assert nrm > 1.02, f"Expected norm > 1.02 at N={N}, got {nrm}"
        elif N in (20, 30, 50):
            assert nrm > 1.0, f"Expected norm > 1.0 at N={N}, got {nrm}"
    print("PASS: unscaled c44 finite-N norm > 1.02 for every even N in [10, 18], and > 1 at N = 20, 30, 50.")


if __name__ == "__main__":
    main()
