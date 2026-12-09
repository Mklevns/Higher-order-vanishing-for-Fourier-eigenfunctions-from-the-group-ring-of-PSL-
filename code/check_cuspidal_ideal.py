"""Independent check of code/check_cuspidal_sweep.py (contributed), with no characters or Fourier transforms.

Let G = PSL_2(F_q), U the upper unipotent subgroup, e_U = sum of U, and J = Q[G] e_U Q[G] (two-sided ideal).
J is the sum of the isotypic parts of the irreducibles with a U-fixed vector, so Q[G]/J is the sum of End(V)
over the cuspidal irreducibles V. Hence: W is invertible on every cuspidal irreducible  <=>  W Q[G] + J = Q[G].
We test this as a rank, modulo a large prime l (full rank mod l implies full rank over Q).
Usage: python code/check_cuspidal_ideal.py 3 11 13 19
"""
import csv, itertools, sys
from pathlib import Path
import flint

rows = [list(map(int, r)) for r in csv.reader(open(Path(__file__).resolve().parent.parent / "certificates/cert_D5_H3_order2_epsminus_fullcuspidal.csv")) if r[0] != "coefficient" and not r[0].startswith("#")]
ELL = 2**61 - 1

def run(p):
    inert = p != 5 and pow(5, (p - 1) // 2, p) != 1  # 5 is ramified: phi -> 3 in F_5
    nr = next(n for n in range(2, p) if pow(n, (p - 1) // 2, p) == p - 1) if inert else 0
    F = [(x, y) for x in range(p) for y in (range(p) if inert else [0])]
    add = lambda a, b: ((a[0] + b[0]) % p, (a[1] + b[1]) % p)
    mul = lambda a, b: ((a[0] * b[0] + nr * a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)
    neg = lambda a: (-a[0] % p, -a[1] % p)
    one, zero = (1, 0), (0, 0)
    roots = [r for r in F if mul(r, r) == add(r, one)]
    if inert:
        roots = roots[:1]  # the two roots are Frobenius conjugate: one prime ideal
    can = lambda g: min(g, tuple(neg(x) for x in g))
    G = sorted({can(g) for g in itertools.product(F, repeat=4) if add(mul(g[0], g[3]), neg(mul(g[1], g[2]))) == one})
    n = len(G); idx = {g: i for i, g in enumerate(G)}
    def gm(g, h):
        a, b, c, d = g; e, f, x, y = h
        return can((add(mul(a, e), mul(b, x)), add(mul(a, f), mul(b, y)), add(mul(c, e), mul(d, x)), add(mul(c, f), mul(d, y))))
    U = [can((one, t, zero, one)) for t in F]
    # coset representatives of G/U and U\G
    left, seen = [], set()
    for g in G:
        if g not in seen: left.append(g); seen.update(gm(g, u) for u in U)
    right, seen = [], set()
    for g in G:
        if g not in seen: right.append(g); seen.update(gm(u, g) for u in U)
    for r in roots:
        W = {}
        for v, *g in rows:
            h = can(tuple(add((a % p, 0), mul((b % p, 0), r)) for a, b in zip(g[::2], g[1::2])))
            W[h] = W.get(h, 0) + v
        vecs = []
        for g in G:  # W g spans W Q[G]
            v = [0] * n
            for h, w in W.items(): v[idx[gm(h, g)]] += w
            vecs.append(v)
        for x in left:  # x e_U y spans J
            xU = [gm(x, u) for u in U]
            for y in right:
                v = [0] * n
                for t in xU: v[idx[gm(t, y)]] += 1
                vecs.append(v)
        rank = flint.nmod_mat(vecs, ELL).rank()
        print(f"p = {p} ({'inert' if inert else 'ramified' if p == 5 else 'split'}), |G| = {n}, phi -> {r}: rank of W Q[G] + J = {rank} of {n}"
              f"  ->  {'invertible on every cuspidal irreducible' if rank == n else 'NOT certified'}", flush=True)

for p in map(int, sys.argv[1:]):
    run(p)
