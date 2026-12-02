# Exact radical arithmetic shared with the two-target objective checker.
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

