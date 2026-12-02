"""Independent exact subset-space checker. Python standard library only.

The candidate producer is not imported. Adjacency is built by swapping actual
addresses, and primitive test vectors are paired membership differences.
No decimal tolerance is used in any acceptance decision.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb
from pathlib import Path
import copy
import json
import sys


def adjacency(N):
    sets = [frozenset(x) for x in combinations(range(N), 4)]
    index = {S: i for i, S in enumerate(sets)}
    neighbors = []
    for S in sets:
        neighbors.append([index[(S-{x}) | {y}]
                          for x in S for y in range(N) if y not in S])
    return sets, neighbors


def apply_A(neighbors, x):
    return [sum(x[j] for j in row) for row in neighbors]


def paired(S, offset, r):
    result = 1
    for j in range(r):
        result *= int(offset+2*j in S)-int(offset+2*j+1 in S)
    return result


def mm(A, B):
    return [[sum(x*y for x, y in zip(row, col))
             for col in zip(*B)] for row in A]


def ident(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def charpoly(A):
    # Faddeev-LeVerrier, independent of any tridiagonal recurrence.
    n = len(A)
    B = ident(n)
    answer = [F(1)]
    for k in range(1, n+1):
        B = mm(A, B)
        c = -sum(B[i][i] for i in range(n))/F(k)
        answer.append(c)
        B = [[x+(c if i == j else 0) for j, x in enumerate(row)]
             for i, row in enumerate(B)]
    return answer


def rootpoly(roots):
    coeff = [F(1)]
    for r in roots:
        out = [F(0)]*(len(coeff)+1)
        for j, c in enumerate(coeff):
            out[j] += c
            out[j+1] -= r*c
        coeff = out
    return coeff


def interpolate(nodes, values):
    # Ascending coefficients, Lagrange construction from actual full-space roots.
    result = [F(0)]*len(nodes)
    for j, z in enumerate(nodes):
        p = [F(1)]
        den = F(1)
        for k, w in enumerate(nodes):
            if k == j:
                continue
            q = [F(0)]*(len(p)+1)
            for t, c in enumerate(p):
                q[t] -= w*c
                q[t+1] += c
            p = q
            den *= z-w
        for t, c in enumerate(p):
            result[t] += values[j]*c/den
    return result


def polynomial_matrix(A, coeff):
    I = ident(len(A))
    P = [[F(0) for _ in A] for _ in A]
    for c in reversed(coeff):
        P = mm(P, A)
        P = [[x+c*I[i][j] for j, x in enumerate(row)]
             for i, row in enumerate(P)]
    return P


def check_record(r, data, counts):
    N,s,a,b,L = (r[k] for k in ['N','s','a','b','L'])
    sets, neighbors = data
    vectors = [[paired(S,0,a)*paired(S,s,b) if len(S & set(range(s))) == p else 0
                for S in sets] for p in range(a,a+L+1)]
    H = r['matrix']
    for t, x in enumerate(vectors):
        norm = sum(z*z for z in x)
        assert norm == r['norms'][t] and norm > 0, ('norm',N,s,a,b,t)
        Ax = apply_A(neighbors, x)
        for j in range(len(sets)):
            assert Ax[j] == sum(H[u][t]*vectors[u][j] for u in range(L+1)), (
                'actual adjacency action',N,s,a,b,t,j)
            counts['action_entries'] += 1
    for i in range(L+1):
        for j in range(L+1):
            assert r['norms'][i]*H[i][j] == r['norms'][j]*H[j][i]
    roots = [(4-j)*(N-4-j)-j for j in range(a+b,a+b+L+1)]
    assert charpoly(H) == rootpoly(roots), ('characteristic polynomial',N,s,a,b)
    # Every individual rational gap is checked. Linearity then covers any gaps.
    nodes = [(4-j)*(N-4-j)-j for j in range(5)]
    aggregate = [[F(0) for _ in range(L+1)] for _ in range(L+1)]
    for gap in range(4):
        coeff = interpolate(nodes, [int(j <= gap) for j in range(5)])
        P = polynomial_matrix(H, coeff)
        K = [[P[i][j]*(1-(-1)**(i+j)) for j in range(L+1)]
             for i in range(L+1)]
        for i in range(L+1):
            for j in range(L+1):
                assert K[i][j] == 0 or (i-j) % 2, ('parity',N,s,a,b,i,j)
                assert r['norms'][i]*K[i][j] == r['norms'][j]*K[j][i]
                aggregate[i][j] += (gap+1)*K[i][j]
                counts['parity_entries'] += 1
    assert aggregate == [[F(z) for z in row] for row in r['parity']], ('actual parity polynomial',N,s,a,b)
    counts['blocks'] += 1


def main():
    records = json.loads(Path(sys.argv[1]).read_text())
    counts = dict(blocks=0, action_entries=0, parity_entries=0)
    data = {N: adjacency(N) for N in sorted({r['N'] for r in records})}
    for r in records:
        check_record(r, data[r['N']], counts)
    # Multiplicity completeness is checked separately from adjacency action.
    for N in data:
        for s in range(5):
            rows = [r for r in records if r['N'] == N and r['s'] == s]
            assert sum(r['multiplicity']*(r['L']+1) for r in rows) == comb(N,4)
    controls = []
    for name, mutate in [
        ('wrong diagonal', lambda r: r['matrix'][0].__setitem__(0,r['matrix'][0][0]+1)),
        ('wrong off-diagonal', lambda r: r['matrix'][0].__setitem__(1,r['matrix'][0][1]+1)),
        ('wrong norm', lambda r: r['norms'].__setitem__(0,r['norms'][0]+1)),
        ('dropped distance-three entry', lambda r: r['parity'][0].__setitem__(3,'0'))]:
        bad = copy.deepcopy(next(r for r in records if r['L'] >= 3))
        mutate(bad)
        try:
            check_record(bad, data[bad['N']], dict(blocks=0,action_entries=0,parity_entries=0))
        except AssertionError as e:
            controls.append(dict(control=name,rejected=True,reason=str(e)))
        else:
            raise AssertionError(('wrong control accepted',name))
    result = dict(verdict='PASS',counts=counts,controls=controls,
                  sizes=sorted(data),multiplicity_dimension_checks=5*len(data),
                  limitation='Exact candidate block action and dimension counts; not a Lean completeness proof or a uniform C/N bound.')
    Path(sys.argv[2]).write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    main()
