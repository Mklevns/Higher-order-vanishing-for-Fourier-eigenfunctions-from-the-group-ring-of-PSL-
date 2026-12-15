"""Independent check of code/check_small_prime_cuspidal.py (contributed): no Newton identities.

For p = 2 (F_4) and p = 5 (F_5), reduce W_-^(36) (rows of the full-cuspidal certificate, phi -> a root of x^2 = x + 1)
into PSL_2(F_q) = A_5 and check, for each cuspidal character chi used there:
  chi is a class function with <chi, chi> = 1 and chi(1) > 0 (so an irreducible character), and
  sum over the unipotent subgroup U of chi is 0 (no U-fixed vectors: cuspidal);
then the exact rank of (left multiplication by W) restricted to the chi-isotypic part of Q(sqrt5)[G] is d * rank rho(W).
"""
if not __debug__:
    raise SystemExit("Run without -O: this script's checks are assert statements.")
import csv, itertools
from pathlib import Path
import sympy as sp
from sympy.polys.matrices import DomainMatrix

rows = [list(map(int, r)) for r in csv.reader(open(Path(__file__).resolve().parent.parent / "certificates/cert_D5_H3_order2_epsminus_fullcuspidal.csv")) if r[0] != "coefficient" and not r[0].startswith("#")]
s5 = sp.sqrt(5)
K = sp.QQ.algebraic_field(s5)

def field(p):
    if p == 5:
        return list(range(5)), (lambda a, b: (a + b) % 5), (lambda a, b: a * b % 5), (lambda a: -a % 5), 3
    def mul(a, b):  # F_4 = F_2[x]/(x^2 + x + 1), elements 0..3 as bit vectors
        z = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
        return z ^ 7 if z & 4 else z
    return list(range(4)), (lambda a, b: a ^ b), mul, (lambda a: a), 2

for p in (2, 5):
    F, add, mul, neg, phi = field(p)
    assert mul(phi, phi) == add(phi, 1)  # phi^2 = phi + 1
    can = lambda g: min(g, tuple(neg(x) for x in g))
    G = sorted({can(g) for g in itertools.product(F, repeat=4) if add(mul(g[0], g[3]), neg(mul(g[1], g[2]))) == 1})
    assert len(G) == 60
    idx = {g: i for i, g in enumerate(G)}
    def gm(g, h):
        a, b, c, d = g; e, f, x, y = h
        return can((add(mul(a, e), mul(b, x)), add(mul(a, f), mul(b, y)), add(mul(c, e), mul(d, x)), add(mul(c, f), mul(d, y))))
    inv = lambda g: can((g[3], neg(g[1]), neg(g[2]), g[0]))
    order = lambda g: next(k for k in range(1, 61) if (lambda h: h)(gpow(g, k)) == can((1, 0, 0, 1)))
    def gpow(g, k):
        h = can((1, 0, 0, 1))
        for _ in range(k): h = gm(h, g)
        return h
    # characters of A_5 defined by element order (class of 5-cycles split by trace)
    def chis():
        if p == 5:
            yield "deg 4", lambda g: {1: 4, 2: 0, 3: 1, 5: -1}[order(g)]
        else:
            for j in (2, 3):
                yield f"deg 3, trace {j}", (lambda j: lambda g: {1: 3, 2: -1, 3: 0}.get(order(g), ((1 + s5) / 2) if add(g[0], g[3]) == j else ((1 - s5) / 2)))(j)
    W = {}
    for v, *g in rows:
        h = can(tuple(add(a % p if p == 5 else a % 2, mul(b % p if p == 5 else b % 2, phi)) for a, b in zip(g[::2], g[1::2])))
        W[h] = W.get(h, 0) + v
    U = [can((1, t, 0, 1)) for t in F]
    for name, chi in chis():
        vals = {g: sp.nsimplify(chi(g)) for g in G}
        assert all(sp.simplify(vals[gm(gm(h, g), inv(h))] - vals[g]) == 0 for g in G for h in G)
        assert sp.simplify(sum(v**2 for v in vals.values()) - 60) == 0
        assert sp.simplify(sum(vals[u] for u in U)) == 0, "not cuspidal"
        d = int(vals[can((1, 0, 0, 1))])
        E = DomainMatrix([[K.from_sympy(vals[gm(g, inv(h))]) for h in G] for g in G], (60, 60), K)
        L = DomainMatrix([[K.from_sympy(sp.Integer(sum(w for hh, w in W.items() if gm(hh, h) == g))) for h in G] for g in G], (60, 60), K)
        r = (L * E).rank()
        assert r % d == 0
        print(f"p = {p}, {name}: irreducible, cuspidal; rank rho(W) = {r // d} of {d}  ->  kernel dimension {d - r // d}")
