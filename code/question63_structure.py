"""Exact group-ring checks for the two certificates.
Contributed by Gemini Neon, a Google Gemini AI model (see docs/question63_notes.md).
"""
if not __debug__:
    raise SystemExit("Run without -O: this script's checks are assert statements.")

import csv
import itertools
import sys
from collections import Counter
from pathlib import Path


def read(path):
    with Path(path).open() as stream:
        return [
            (row[0], tuple(zip(row[1::2], row[2::2])))
            for row in (list(map(int, r)) for r in list(csv.reader(stream))[1:])
        ]


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def mul(x, y):
    a, b = x
    c, d = y
    return a * c + b * d, a * d + b * c + b * d


def neg(x):
    return -x[0], -x[1]


def can(g):
    return min(g, tuple(map(neg, g)))


def prod(g, h):
    a, b, c, d = g
    e, f, i, j = h
    dot = lambda a, b, c, d: add(mul(a, b), mul(c, d))
    return can((dot(a, e, b, i), dot(a, f, b, j), dot(c, e, d, i), dot(c, f, d, j)))


def inv(g):
    a, b, c, d = g
    return can((d, neg(b), neg(c), a))


def transform(W, mapping):
    out = Counter()
    for g, w in W.items():
        out[mapping(g)] += w
    return {g: w for g, w in out.items() if w}


def tagged_boundary(W):
    reps = []
    buckets = []
    for g, w in W.items():
        for i, r in enumerate(reps):
            h = prod(g, inv(r))
            if all(b == 0 for a, b in h):
                break
        else:
            i = len(reps)
            reps.append(g)
            buckets.append([])
            h = prod(g, inv(g))
        buckets[i].append((h, w))

    def point(x, y):
        return min((x, y), (-x, -y))

    result = {}
    for r, bucket in zip(reps, buckets):
        boundary = Counter()
        for ((a, _), (b, _), (c, _), (d, _)), w in bucket:
            boundary[point(d, -c)] += 2 * w
            boundary[point(-b, a)] -= 2 * w
        result[r] = (
            len(bucket),
            sum(w for _, w in bucket),
            {x: v for x, v in boundary.items() if v},
        )
    return result


def moments(X):
    """Verify X in I(N)^2 Z[Gamma] using exact bottom-row moments."""
    buckets = {}
    for g, w in X.items():
        a, b, c, d = g
        bottom = min((c, d), (neg(c), neg(d)))
        if (c, d) != bottom:
            a, b, c, d = map(neg, g)
        origin, terms = buckets.setdefault(bottom, ((a, b), []))
        u, v = origin
        beta = add(mul(b, u), neg(mul(a, v)))
        assert a == add(u, mul(beta, c)) and b == add(v, mul(beta, d))
        terms.append((w, beta))
    return [
        tuple(
            sum(w * h for w, b in terms for h in [1 if k == 0 else b[k - 1]])
            for k in range(3)
        )
        for _, terms in buckets.values()
    ]


def global_checks(rows):
    W = transform(dict((g, w) for w, g in rows), can)
    J = lambda g: can((g[0], neg(g[1]), neg(g[2]), g[3]))
    gal = lambda g: can(tuple((a + b, -b) for a, b in g))
    zero = (0, 0)
    unit = ((-1, 1), zero, zero, (0, 1))
    S = can((zero, (-1, 0), (1, 0), zero))
    leftS = lambda g: prod(S, g)
    X = Counter(W)
    X.subtract(transform(W, leftS))
    X = {g: w for g, w in X.items() if w}
    assert all(add(mul(a, d), neg(mul(b, c))) == (1, 0) for a, b, c, d in W)
    checked = moments(X)
    assert all(m == (0, 0, 0) for m in checked)
    print("augmentation", sum(W.values()), "verified moment triples", len(checked))
    for name, F in [
        ("J", J),
        ("Galois", gal),
        ("unit", lambda g: prod(prod(unit, g), inv(unit))),
        ("inverse", inv),
    ]:
        V = transform(W, F)
        Y = transform(X, F)
        print(
            name, "support overlap", len(W.keys() & V.keys()), "W", W == V, "X", X == Y
        )
    odd = Counter(transform(W, J))
    odd.subtract(W)
    odd = {g: w for g, w in odd.items() if w}
    assert transform(odd, leftS) == odd
    half = {g: w for g, w in odd.items() if g < leftS(g)}
    print("J defect (1+S)B, B terms", list(half.items()))
    diag = Counter()
    big = Counter()
    for (a, b, c, d), w in W.items():
        if c != zero:
            assert abs(c[0] * c[0] + c[0] * c[1] - c[1] * c[1]) == 1
        (big if c != zero else diag)[
            min(c, neg(c)) if c != zero else min(a, neg(a))
        ] += 1
    print("Bruhat", dict(sorted(diag.items())), dict(sorted(big.items())))
    boundary = tagged_boundary(W)
    print(
        "left cosets (support, weight, boundary nnz)",
        sorted((n, w, len(b)) for n, w, b in boundary.values()),
    )
    return W, X


if __name__ == "__main__":
    checks = []
    for path in sys.argv[1:]:
        print(path)
        W, _ = global_checks(read(path))
        checks.append(W)
    if len(checks) == 2:
        W, V = checks
        combined = tagged_boundary(dict(W) | dict(V))
        w_tags = {
            i
            for i, r in enumerate(combined)
            if any(all(b == 0 for a, b in prod(g, inv(r))) for g in W)
        }
        v_tags = {
            i
            for i, r in enumerate(combined)
            if any(all(b == 0 for a, b in prod(g, inv(r))) for g in V)
        }
        print("shared tags", len(w_tags & v_tags))
        aligned = []
        for A in (W, V):
            B = {}
            for g, w in A.items():
                r = next(r for r in combined if all(b == 0 for a, b in prod(g, inv(r))))
                (a, _), (b, _), (c, _), (d, _) = prod(g, inv(r))
                for (x, y), sign in [((d, -c), 1), ((-b, a), -1)]:
                    key = (r, min((x, y), (-x, -y)))
                    B[key] = B.get(key, 0) + 2 * sign * w
            aligned.append({key: v for key, v in B.items() if v})
        b, c = aligned
        assert any(
            b.get(key, 0) * next(iter(c.values()))
            != c.get(key, 0) * b.get(next(iter(c)), 0)
            for key in b.keys() | c.keys()
        )
        print(
            "boundary supports",
            len(b),
            len(c),
            "shared entries",
            len(b.keys() & c.keys()),
        )
