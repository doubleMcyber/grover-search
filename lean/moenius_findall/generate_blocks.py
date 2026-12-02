"""Candidate formulas only. Run in the build environment, never used by the checker."""
import json
import math
import sys
from fractions import Fraction as Q


def multiply(A, B):
    n = len(A)
    return [[sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def projectors_parity(H, N):
    n = len(H)
    nodes = [(4-j)*(N-4-j)-j for j in range(5)]
    P = [[Q(0) for _ in range(n)] for _ in range(n)]
    for j in range(5):
        E = [[Q(int(r == c)) for c in range(n)] for r in range(n)]
        for k in range(5):
            if k == j:
                continue
            factor = [[Q(H[r][c]-nodes[k]*int(r == c), nodes[j]-nodes[k])
                       for c in range(n)] for r in range(n)]
            E = multiply(E, factor)
        value = sum(range(j+1,5))
        P = [[P[r][c]+value*E[r][c] for c in range(n)] for r in range(n)]
    return [[str(P[r][c]*(1-(-1)**(r+c))) for c in range(n)] for r in range(n)]


def dim(n, a):
    return math.comb(n, a) - (math.comb(n, a-1) if a else 0)


records = []
for N in [12, 13, 14]:
    for s in range(5):
        v = N-s
        for a in range(s//2+1):
            for b in range(5-a):
                L = min(s-2*a, 4-a-b)
                H = [[0]*(L+1) for _ in range(L+1)]
                norms = []
                for t in range(L+1):
                    p = a+t
                    H[t][t] = (p*(s-p)+(4-p)*(v-4+p)
                               -a*(s-a+1)-b*(v-b+1))
                    norms.append(2**(a+b)*math.comb(s-2*a, p-a)
                                 *math.comb(v-2*b, 4-p-b))
                    if t < L:
                        H[t][t+1] = (s-a-p)*(4-p-b)
                        H[t+1][t] = (p-a+1)*(v-b-3+p)
                records.append(dict(N=N, s=s, a=a, b=b, L=L, matrix=H,
                                    parity=projectors_parity(H,N),
                                    norms=norms, multiplicity=dim(s,a)*dim(v,b)))
with open(sys.argv[1], "w") as f:
    json.dump(records, f, indent=2)
    f.write("\n")
print(f"Generated {len(records)} candidate split blocks")
