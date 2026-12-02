"""Independent exact objective check from original gaps and binomial counts."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json
import sys
from radical import Radical, root, invroot


C = [Q(4083,10000),Q(1953,10000),Q(1511,10000),Q(467,1250)]


def original(N,c):
    result = Radical({})
    for i in range(4):
        result += c[i]*Q(N-2*i,2)*invroot((4-i)*(N-4-i))*(1-Q(comb(N,i),comb(N,4)))
    return result*invroot(N)


def transformed(N,c,wrong=False):
    x = Q(1,N)
    ratios = [24*x**4/((1-x)*(1-2*x)*(1-3*x)),
              24*x**3/((1-x)*(1-2*x)*(1-3*x)),
              12*x*x/((1-2*x)*(1-3*x)), 4*x/(1-3*x)]
    if wrong:
        ratios[3] *= 2
    return sum((c[i]*Q(1,2)*(1-2*i*x)*invroot(4-i)*invroot(1-(4+i)*x)*(1-ratios[i])
                for i in range(4)), Radical({}))


sizes = list(range(8,41))+[64,128,256,1024,4096,65536,1048576]
weights = [C,[Q(1,3),Q(-2,7),Q(3,5),Q(-4,11)],[Q(0),Q(0),Q(0),Q(1)]]
for N in sizes:
    for c in weights:
        assert original(N,c) == transformed(N,c), (N,c)
try:
    assert original(256,C) == transformed(256,C,wrong=True), 'doubled degree-three multiplicity ratio'
except AssertionError as exc:
    rejected = str(exc)
else:
    raise AssertionError('wrong objective accepted')
objective = sum((C[i]*Q(1,2)*invroot(4-i) for i in range(4)),Radical({}))
h = Radical({1:Q(3,2)})+invroot(2)+invroot(3)
flo,fhi = objective.interval()
hlo,hhi = h.interval()
plo = Q(314159265358979323846,10**20)
phi = Q(314159265358979323847,10**20)
jlo,jhi = 8*flo/(phi*hhi),8*fhi/(plo*hlo)
clo,chi = 1/phi,1/plo
dlo,dhi = (Q(1,2)+1/phi)/hhi,(Q(1,2)+1/plo)/hlo
assert jlo > Q(11454,10000)*chi and dlo < dhi < clo
result = dict(verdict='PASS',exact_cases=len(sizes)*len(weights),sizes=sizes,
              controls_rejected=[rejected],objective_limit_interval=[str(flo),str(fhi)],
              objective_limit_approx=[float(flo),float(fhi)],
              johnson44_interval=[str(jlo),str(jhi)],johnson44_approx=[float(jlo),float(jhi)],
              allC_approx=[float(clo),float(chi)],allD_approx=[float(dlo),float(dhi)],
              improvement_allC_approx=float(jlo/chi-1),
              pi_interval_role='Numerical comparison only. Lean proves the exact inequalities.')
Path(sys.argv[1]).write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
