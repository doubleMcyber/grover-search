"""Exact small-size completeness and lifting checks, independent of candidates.

Kernel bases are found by rational row reduction of actual subset incidence.
They are not the paired test vectors used in check_blocks.py.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path
import json
import sys


counts = dict(primitive_spaces=0, primitive_vectors=0, gram_entries=0,
              raising_entries=0, lowering_entries=0, level_dimensions=0)


def kernel(rows, ncols):
    pivots = {}
    for original in rows:
        row = {j: Q(v) for j,v in original.items() if v}
        while row:
            p = min(row)
            c = row[p]
            if p not in pivots:
                pivots[p] = {j: v/c for j,v in row.items()}
                break
            for j,v in pivots[p].items():
                z = row.get(j,Q(0))-c*v
                if z:
                    row[j] = z
                elif j in row:
                    del row[j]
    # Back substitution makes the selected free coordinates the identity.
    basis = []
    free = [j for j in range(ncols) if j not in pivots]
    for f in free:
        vec = {f: Q(1)}
        for p in sorted(pivots,reverse=True):
            z = -sum(v*vec.get(j,Q(0)) for j,v in pivots[p].items() if j != p)
            if z:
                vec[p] = z
        assert all(sum(v*vec.get(j,Q(0)) for j,v in r.items()) == 0 for r in rows)
        assert all(vec.get(g,0) == int(g == f) for g in free)
        basis.append(vec)
    return basis


def dot(a,b):
    return sum(v*b.get(i,0) for i,v in a.items())


def factor_check(n,drop=False):
    levels = {p:[frozenset(S) for S in combinations(range(n),p)] for p in range(min(n,4)+1)}
    index = {p:{S:i for i,S in enumerate(sets)} for p,sets in levels.items()}
    primitives = {}
    lifts = {}
    for a in range(min(n//2,4)+1):
        if a == 0:
            rows = []
        else:
            rows = [{j:1 for j,S in enumerate(levels[a]) if T <= S} for T in levels[a-1]]
        basis = kernel(rows,len(levels[a]))
        if drop and n == 8 and a == 4:
            basis = basis[:-1]
        expected = comb(n,a)-(comb(n,a-1) if a else 0)
        assert len(basis) == expected,(n,a,'kernel dimension')
        primitives[a] = basis
        counts['primitive_spaces'] += 1
        counts['primitive_vectors'] += len(basis)
        for p in range(a,min(n-a,4)+1):
            cols = []
            for u in basis:
                col = {}
                for j,S in enumerate(levels[p]):
                    z = sum(u.get(index[a][frozenset(T)],0) for T in combinations(S,a))
                    if z:
                        col[j] = z
                cols.append(col)
            lifts[a,p] = cols
    for p,sets in levels.items():
        groups = [(a,lifts[a,p]) for a in primitives if (a,p) in lifts]
        assert sum(len(cols) for a,cols in groups) == len(sets),(n,p,'complete level dimension')
        counts['level_dimensions'] += 1
        for a,cols in groups:
            for b,others in groups:
                for i,u in enumerate(cols):
                    for j,v in enumerate(others):
                        expected = comb(n-2*a,p-a)*dot(primitives[a][i],primitives[a][j]) if a == b else 0
                        assert dot(u,v) == expected,(n,p,a,b,i,j,'orthogonal lifted Gram')
                        counts['gram_entries'] += 1
        for a,cols in groups:
            if (a,p+1) not in lifts:
                continue
            for col,nextcol in zip(cols,lifts[a,p+1]):
                for j,S in enumerate(levels[p+1]):
                    up = sum(col.get(index[p][frozenset(T)],0) for T in combinations(S,p))
                    assert up == (p+1-a)*nextcol.get(j,0),(n,a,p,j,'raising')
                    counts['raising_entries'] += 1
                for j,T in enumerate(sets):
                    down = sum(nextcol.get(index[p+1][T|{x}],0) for x in range(n) if x not in T)
                    assert down == (n-a-p)*col.get(j,0),(n,a,p,j,'lowering')
                    counts['lowering_entries'] += 1
    return dict(n=n,primitive_dimensions={a:len(v) for a,v in primitives.items()})


results = [factor_check(n) for n in [0,1,2,3,4,8,9,10,11]]
positive_counts = dict(counts)
# A missing primitive vector must fail the actual check.
try:
    factor_check(8,drop=True)
except AssertionError as exc:
    rejected = str(exc)
else:
    raise AssertionError('missing primitive vector accepted')
result = dict(verdict='PASS',factors=results,counts=positive_counts,
              rejected_controls=[rejected],
              interpretation='Exact rational small-size completeness and incidence lifting, not an all-N Lean decomposition.')
Path(sys.argv[1]).write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
