"""Verify the exceptional kernels over Q(zeta_5) and Q(zeta_15).
Contributed by Gemini Neon, a Google Gemini AI model (see docs/question63_notes.md).
"""
if not __debug__:
    raise SystemExit("Run without -O: this script's checks are assert statements.")

import csv
import itertools
import sys
from collections import Counter

import sympy as s
from sympy.polys.matrices import DomainMatrix


def check(rows, p):
    q = 4 if p == 2 else 5
    phi = 2 if p == 2 else 3
    elems = range(q)
    nonzero = range(1, q)

    def add(a, b):
        return a ^ b if p == 2 else (a + b) % p

    def neg(a):
        return a if p == 2 else -a % p

    def mul(a, b):
        if p == 5:
            return a * b % 5
        c = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
        return c ^ 7 if c & 4 else c

    def trace(a):
        return add(a, mul(a, a)) if p == 2 else a

    def ext(x, y):
        a, b = x
        c, d = y
        bd = mul(b, d)
        imag = add(mul(a, d), mul(b, c))
        return (add(mul(a, c), mul(2, bd)), add(imag, bd) if p == 2 else imag)

    def conjugate(z):
        a, b = z
        return (add(a, b), b) if p == 2 else (a, neg(b))

    def norm(z):
        n, b = ext(z, conjugate(z))
        assert b == 0
        return n

    points = list(itertools.product(elems, repeat=2))
    torus = [z for z in points if norm(z) == 1]
    reps = {n: next(z for z in points if norm(z) == n) for n in nonzero}
    gen = min(
        z
        for z in torus
        if z != (1, 0) and ext(z, z) != (1, 0) and ext(ext(z, z), z) != (1, 0)
    )
    powers = [(1, 0)]
    for i in range(q):
        powers.append(ext(powers[-1], gen))
    assert set(powers) == set(torus)
    index = {z: i for i, z in enumerate(powers)}
    scale = lambda c, z: (mul(c, z[0]), mul(c, z[1]))

    def can(g):
        return min(g, tuple(map(neg, g)))

    def product(g, h):
        a, b, c, d = g
        e, f, i, j = h
        dot = lambda a, b, c, d: add(mul(a, b), mul(c, d))
        return can((dot(a, e, b, i), dot(a, f, b, j), dot(c, e, d, i), dot(c, f, d, j)))

    W = Counter()
    for w, *g in rows:
        W[can(tuple(add(a % p, mul(b % p, phi)) for a, b in zip(g[::2], g[1::2])))] += w
    W = {g: w for g, w in W.items() if w}
    I = can((1, 0, 0, 1))
    S = can((0, neg(1), 1, 0))
    U = can((0, neg(1), 1, neg(1)))
    N = [can((1, b, 0, 1)) for b in elems]
    G = sorted(
        {
            can(g)
            for g in itertools.product(elems, repeat=4)
            if add(mul(g[0], g[3]), neg(mul(g[1], g[2]))) == 1
        }
    )
    assert len(G) == 60
    print("p", p, "W support", len(W), "torus generator", gen, "reps", reps)
    for side in ("left", "right"):
        stabilizer = [
            h
            for h in G
            if all(
                W.get(product(g, h) if side == "right" else product(h, g), 0)
                == W.get(g, 0)
                for g in G
            )
        ]
        print(side, "translation stabilizer", stabilizer)
    if p == 5:
        # The canonical lexicographic A4 in these field coordinates.
        def subgroup(gens):
            found = {I}
            frontier = [I]
            for g in frontier:
                for h in gens:
                    gh = product(g, h)
                    if gh not in found:
                        found.add(gh)
                        frontier.append(gh)
            return frozenset(found)

        H = min(
            tuple(sorted(h)) for g in G for j in G if len(h := subgroup((g, j))) == 12
        )
        cosets = sorted({tuple(sorted(product(g, h) for h in H)) for g in G})
        idcs = {g: i for i, C in enumerate(cosets) for g in C}
        P = s.zeros(5)
        for g, w in W.items():
            for j, C in enumerate(cosets):
                P[idcs[product(g, C[0])], j] += w
        print("A4", H, "coset reps", [C[0] for C in cosets])
        print("permutation matrix", P.tolist(), "integer kernel", P.nullspace()[0].T)
        assert P.rank() == 4 and P * s.Matrix([24, -5, -29, -7, 17]) == s.zeros(5, 1)
        origin = idcs[I]
        assert len({idcs[product(h, cosets[(origin + 1) % 5][0])] for h in H}) == 4
        assert len({idcs[n] for n in N}) == 5
        print("check: kernel sum", sum(P.nullspace()[0]))
    for k in ([1, 2] if p == 2 else [1]):
        order = 5 if p == 2 else 3
        K = s.QQ.cyclotomic_field(order if p == 2 else 15)
        z = K.unit
        psi = lambda a: K.convert((-1) ** trace(a)) if p == 2 else z ** (3 * trace(a))
        chi = lambda a: z ** ((1 if p == 2 else 5) * k * index[a])

        def matrix(g):
            a, b, c, d = g
            result = []
            for r in nonzero:
                row = []
                for t in nonzero:
                    if c:
                        ci = next(j for j in nonzero if mul(j, c) == 1)
                        x = scale(ci, ext(reps[r], conjugate(reps[t])))
                        phase = mul(ci, add(mul(a, r), mul(d, t)))
                        val = K.zero
                        for u in torus:
                            y = ext(x, conjugate(u))
                            field_trace = add(y[0], conjugate(y)[0])
                            val += psi(add(phase, neg(field_trace))) * chi(u)
                        val *= K.convert(-s.Rational(1, q))
                    elif t == mul(mul(a, a), r):
                        rt = conjugate(reps[t])
                        ti = next(j for j in nonzero if mul(t, j) == 1)
                        val = psi(mul(mul(a, b), r)) * chi(
                            scale(mul(a, ti), ext(reps[r], rt))
                        )
                    else:
                        val = K.zero
                    row.append(val)
                result.append(row)
            return DomainMatrix(result, (q - 1, q - 1), K)

        matrices = {g: matrix(g) for g in G}
        assert matrices[I] == DomainMatrix.eye(q - 1, K).to_dense()
        assert all(
            matrices[g] * matrices[h] == matrices[product(g, h)]
            for g in G
            for h in [S, *N]
        )
        A = matrices[I] * 0
        for g, w in W.items():
            A += matrices[g] * w
        if p == 2:
            r = z ** (2 * k) + z ** (3 * k)
            expected = DomainMatrix(
                [[K.convert(4)], [K.convert(5)], [K.convert(5) + r]], (3, 1), K
            )
            assert (A * expected).is_zero_matrix
        kernel = A.nullspace().to_list()
        assert len(kernel) == 1
        v = [a / next(b for b in kernel[0] if b) for a in kernel[0]]
        V = DomainMatrix([[a] for a in v], (q - 1, 1), K)
        fix = [g for g in G if matrices[g] * V == V]
        line = [g for g in G if (matrices[g] * V).hstack(V).rank() == 1]
        print("character exponent", k, "kernel", [K.to_sympy(a) for a in v])
        if p == 2 and k == 1:
            print("F4 matrix", A.to_Matrix().applyfunc(s.expand).tolist())
        print(
            "S action",
            (matrices[S] * V).hstack(V).rank() == 1,
            "U action",
            (matrices[U] * V).hstack(V).rank() == 1,
        )
        print("fix", fix, "line", line)


if __name__ == "__main__":
    with open(sys.argv[1]) as f:
        rows = [list(map(int, r)) for r in list(csv.reader(f))[1:]]
    for p in (2, 5):
        check(rows, p)
