#!/usr/bin/env python3
"""Independent exact radical arithmetic for the objective, without Lean formulas.

Run in the build environment. This is a formula check, not a replacement for the kernel proof.
The original objective is assembled from binomial multiplicities and spectral
gaps. The alternative expression is evaluated separately in a radical field.
"""
from fractions import Fraction as Q
from math import comb, isqrt
from pathlib import Path
import json
import sys


def split_square(n):
    assert n > 0
    a, b, p = 1, 1, 2
    while p*p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        a *= p**(e//2)
        if e % 2:
            b *= p
        p += 1
    return a, b*n


class Radical:
    def __init__(self, terms):
        self.terms = {r: Q(c) for r, c in terms.items() if c}

    def __add__(self, other):
        if not isinstance(other, Radical):
            other = Radical({1: other})
        terms = dict(self.terms)
        for r, c in other.terms.items():
            terms[r] = terms.get(r, Q(0)) + c
        return Radical(terms)

    __radd__ = __add__

    def __neg__(self):
        return Radical({r: -c for r, c in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if not isinstance(other, Radical):
            other = Radical({1: other})
        terms = {}
        for r, c in self.terms.items():
            for s, d in other.terms.items():
                a, b = split_square(r*s)
                terms[b] = terms.get(b, Q(0)) + a*c*d
        return Radical(terms)

    __rmul__ = __mul__

    def __eq__(self, other):
        return isinstance(other, Radical) and self.terms == other.terms

    def interval(self, digits=35):
        scale = 10**digits
        lo = hi = Q(0)
        for r, c in self.terms.items():
            floor = isqrt(r*scale*scale)
            l = Q(floor, scale)
            u = l if floor*floor == r*scale*scale else Q(floor+1, scale)
            lo += c*(l if c >= 0 else u)
            hi += c*(u if c >= 0 else l)
        return lo, hi


def root(q):
    q = Q(q)
    assert q > 0
    a, b = split_square(q.numerator*q.denominator)
    return Radical({b: Q(a, q.denominator)})


def invroot(q):
    q = Q(q)
    return root(q) * (1/q)


def original(N, c0, c1):
    # Directly follows the unnormalized spectral-gap and multiplicity definitions.
    d0 = c0 * N * Q(1, 2) * invroot(2) * invroot(N-2)
    d1 = c1 * Q(N-2, 2) * invroot(N-3)
    size = comb(N, 2)
    return (d0*Q(size-1, size)+d1*Q(size-N, size))*invroot(N)


def transformed(N, c0, c1, wrong=False):
    t = Q(1, N)
    first = c0*Q(1, 2)*invroot(2)*(1-2*t*t/(1-t))*invroot(1-2*t)
    second = c1*Q(1, 2)*(1-2*t)*invroot(1-3*t)*(1-2*t/(1-t))
    if wrong:
        second = second*2
    return first+second


def main():
    sizes = list(range(4, 41))+[64, 128, 256, 1024, 4096, 65536, 1048576]
    weights = [(Radical({1: Q(1, 3)}), Radical({1: Q(2, 5)})),
               (Radical({1: Q(-3, 7)}), Radical({1: Q(1, 11)})),
               (invroot(6), invroot(3))]
    count = 0
    for N in sizes:
        for c0, c1 in weights:
            assert original(N, c0, c1) == transformed(N, c0, c1), N
            count += 1
    c0, c1 = weights[-1]
    optimum = (c0*invroot(2)+c1)*Q(1, 2)
    assert optimum == root(3)*Q(1, 4)
    assert c0*c0*2+c1*c1*2 == Radical({1: 1})
    rejected = []
    try:
        assert original(256, c0, c1) == transformed(256, c0, c1, wrong=True), \
            'doubled second objective coefficient'
    except AssertionError as exc:
        assert str(exc) == 'doubled second objective coefficient'
        rejected.append(str(exc))
    else:
        raise AssertionError('wrong objective accepted')
    pi_lo = Q(3141592653589793238462643383279502884197, 10**39)
    pi_hi = pi_lo + Q(1, 10**39)
    h_lo, h_hi = (Radical({1: 1})+invroot(2)).interval()
    s6_lo, s6_hi = root(6).interval()
    j_lo, j_hi = s6_lo/(pi_hi*h_hi), s6_hi/(pi_lo*h_lo)
    c_lo, c_hi = [2/(p*s) for p, s in [(pi_hi, root(2).interval()[1]),
                                       (pi_lo, root(2).interval()[0])]]
    d_lo, d_hi = (Q(1, 2)+1/pi_hi)/h_hi, (Q(1, 2)+1/pi_lo)/h_lo
    assert c_hi < j_lo < j_hi < d_lo
    rows = []
    for N in sizes[-7:]:
        lo, hi = original(N, c0, c1).interval()
        rows.append({'N': N, 'normalized_objective_interval': [str(lo), str(hi)],
                     'approx': [float(lo), float(hi)]})
    result = {'status': 'PASS', 'exact_cases': count, 'sizes': sizes,
              'wrong_controls_rejected': rejected,
              'objective_limit': 'sqrt(3)/4',
              'relative_constant_interval': [str(j_lo), str(j_hi)],
              'relative_constant_approx': [float(j_lo), float(j_hi)],
              'allC_approx': [float(c_lo), float(c_hi)],
              'allD_approx': [float(d_lo), float(d_hi)],
              'relative_improvement_over_allC_approx': float(j_lo/c_hi-1),
              'samples': rows,
              'pi_interval_role': 'Numerical cross-check only; Lean proves comparisons independently.'}
    Path(sys.argv[1]).write_text(json.dumps(result, indent=2)+'\n')
    print('PASS:', count, 'exact radical cases; wrong objective coefficient rejected')
    print('relative constant:', float(j_lo), 'allC:', float(c_hi), 'allD:', float(d_lo))


if __name__ == '__main__':
    main()
