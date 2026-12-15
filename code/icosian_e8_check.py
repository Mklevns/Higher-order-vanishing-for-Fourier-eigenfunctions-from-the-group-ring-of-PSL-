#!/usr/bin/env python3
"""Check that the icosian ring with q(x) = mu * nrd(x), mu = 2*phi/sqrt(5), is the E8 lattice, and q(x) lies in 2*d^{-1}.

The Z-span of the 120 unit icosians (the binary icosahedral group) is the icosian ring I, a Z[phi]-order of rank 4.
With the bilinear form B(x, y) = Tr_{K/Q}(mu * <x, y>), K = Q(sqrt5), the Gram matrix of a Z-basis is computed exactly.
Even + unimodular + rank 8 + positive definite (mu is totally positive) => the lattice is E8.
Also mu*sqrt(5)/2 = phi is a unit, so q(x) * sqrt(5)/2 = phi * nrd(x) lies in Z[phi], i.e. q(x) lies in 2*d^{-1}.
"""
if not __debug__:
    raise SystemExit("Run without -O: this script's checks are assert statements.")
import itertools

import flint
import sympy as sp
from sympy.combinatorics import Permutation

s5 = sp.sqrt(5)
phi = (1 + s5) / 2
units = set()
for i in range(4):
    for sg in (1, -1):
        v = [0] * 4
        v[i] = sg
        units.add(tuple(sp.Integer(x) for x in v))
for sg in itertools.product((1, -1), repeat=4):
    units.add(tuple(sp.Rational(x, 2) for x in sg))
base = (0, 1, phi - 1, phi)
for p in itertools.permutations(range(4)):
    if not Permutation(list(p)).is_even:
        continue
    for sg in itertools.product((1, -1), repeat=4):
        units.add(tuple(sp.expand(sp.Rational(sg[k], 2) * base[p[k]]) for k in range(4)))
units = list(units)
assert len(units) == 120
assert all(sp.simplify(sum(c * c for c in u) - 1) == 0 for u in units), "every unit icosian has norm 1"


def rc(x):
    x = sp.expand(x)
    b = x.coeff(s5)
    return [sp.expand(x - b * s5), b]


H = flint.fmpz_mat([[int(4 * c) for c in sum((rc(c) for c in u), [])] for u in units]).hnf()
assert all(int(H[j, c]) == 0 for j in range(8, H.nrows()) for c in range(8))
B = [[(sp.Integer(int(H[j, 2 * k])) + sp.Integer(int(H[j, 2 * k + 1])) * s5) / 4 for k in range(4)] for j in range(8)]

mu = 2 * phi / s5


def tr(x):
    x = sp.radsimp(x)
    return sp.nsimplify(sp.expand(x + x.subs(s5, -s5)))


G = sp.Matrix(8, 8, lambda a, b: tr(mu * sum(B[a][k] * B[b][k] for k in range(4))))
assert all(x.is_integer for x in G), "Gram matrix not integral"
assert all(x % 2 == 0 for x in G.diagonal()), "lattice not even"
assert G.det() == 1, "lattice not unimodular"
assert all(m > 0 for m in (G[:k, :k].det() for k in range(1, 9))), "not positive definite"
assert sp.expand(sp.radsimp(mu * s5 / 2) - phi) == 0
print("icosian ring with q = (2 phi / sqrt5) * nrd: even, unimodular, rank 8, positive definite  =>  E8")
print("mu * sqrt5 / 2 = phi (a unit), so q(x) lies in 2 d^{-1} for every icosian x")
