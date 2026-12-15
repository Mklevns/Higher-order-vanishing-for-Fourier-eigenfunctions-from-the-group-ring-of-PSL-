"""Reconstruct exact cuspidal characteristic polynomials from the certificate.

Run with the certificate CSV path. The output is JSON Lines, with coefficients
in descending degree and torus-character labels taken up to inversion.
Contributed by Gemini Neon, a Google Gemini AI model (see docs/question63_notes.md).
"""
if not __debug__:
    raise SystemExit("Run without -O: this script's checks are assert statements.")

import csv
import itertools
import json
import math
import sys
from pathlib import Path

import numpy as np
import sympy as s


def read_rows(path):
    with Path(path).open() as stream:
        reader = csv.reader(stream)
        assert next(reader) == [
            "coefficient",
            "a0",
            "a1",
            "b0",
            "b1",
            "c0",
            "c1",
            "d0",
            "d1",
        ]
        rows = [list(map(int, row)) for row in reader]
    assert len(rows) == 36 and sum(abs(row[0]) for row in rows) == 56
    return rows


def models(p):
    assert s.isprime(p) and p != 2
    inert = p != 5 and pow(5, (p - 1) // 2, p) != 1
    q = p * p if inert else p
    Q = np.arange(q)
    i, j = Q[:, None], Q[None, :]
    add = (i % p + j % p) % p + p * ((i // p + j // p) % p)
    mul = ((i % p) * (j % p) + (i // p) * (j // p)) % p + p * (
        (i % p * (j // p) + j % p * (i // p) + (i // p) * (j // p)) % p
    )
    neg = np.argmin(add, axis=1)
    inv = np.argmax(mul == 1, axis=1)
    tr = (2 * (Q % p) + Q // p) % p if inert else Q
    roots = [p] if inert else [r for r in range(p) if (r * r - r - 1) % p == 0]
    D = next(d for d in Q[1:] if d not in mul[Q, Q])

    # Quadratic extension over the residue field, with generator squared equal to D.
    def ext(x, y):
        a, b = x
        c, d = y
        return add[mul[a, c], mul[D, mul[b, d]]], add[mul[a, d], mul[b, c]]

    norm = lambda a, b: add[mul[a, a], neg[mul[D, mul[b, b]]]]
    norms = norm(i, j)
    last = np.zeros(q, dtype=np.int64)
    np.maximum.at(last, norms.ravel(), np.arange(q * q))
    reps = np.stack((last[1:] // q, last[1:] % q), axis=1)
    generators = np.argwhere(norms == 1)
    del norms
    for z in generators:
        seq = [(1, 0)]
        for k in range(q + 1):
            y = ext(seq[-1], z)
            if y == (1, 0):
                break
            seq.append(y)
        if len(seq) == q + 1:
            break

    assert len(seq) == q + 1
    tor = np.array(seq)
    # Label every nonzero extension element by (norm, torus exponent).
    ya, yb = ext((reps[:, 0, None], reps[:, 1, None]), tor.T)
    index_type = np.uint16 if q < 2**16 else np.int64
    exponent = np.zeros((q, q), dtype=index_type)
    exponent[ya, yb] = np.arange(q + 1)
    # Real parts of reps[n]*conjugate(z); for the Bessel sums below.
    real = add[
        mul[reps[:, 0, None], tor[:, 0]], neg[mul[D, mul[reps[:, 1, None], tor[:, 1]]]]
    ]
    args = tr[neg[mul[2, real]]].astype(index_type)
    del ya, yb, real
    x, y = reps.T
    realxy, imagxy = ext((x[:, None], y[:, None]), (x, neg[y]))

    def build(root, source):
        terms = []
        for w, *g in source:
            a, b, c, d = [add[u % p, mul[v % p, root]] for u, v in zip(g[::2], g[1::2])]
            assert add[mul[a, d], neg[mul[b, c]]] == 1
            if c:
                h, k = mul[inv[c], realxy], mul[inv[c], imagxy]
                phase = tr[mul[inv[c], add[mul[a, Q[1:, None]], mul[d, Q[None, 1:]]]]]
                terms.append(
                    (
                        w,
                        phase.astype(index_type),
                        exponent[h, k],
                        (norm(h, k) - 1).astype(index_type),
                        None,
                    )
                )
            else:
                phase = tr[mul[mul[b, a], Q[1:]]]
                terms.append(
                    (
                        w,
                        phase,
                        exponent[mul[a, x], mul[a, y]],
                        None,
                        mul[mul[a, a], Q[1:]] - 1,
                    )
                )

        def matrix(ell, gen, order, k):
            psi = np.array([pow(gen, (ell - 1) // p * t, ell) for t in range(p)])
            chi = np.array(
                [
                    pow(gen, (ell - 1) // order * (k * t % order), ell)
                    for t in range(q + 1)
                ]
            )
            radial = (psi[args] @ chi) % ell
            W = np.zeros((q - 1, q - 1), dtype=np.int64)
            for w, phase, angle, n, dest in terms:
                kernel = psi[phase] * chi[angle] % ell
                if dest is None:
                    kernel = kernel * radial[n] % ell
                    W += w * ((-pow(q, -1, ell) * kernel) % ell)
                else:
                    W[Q[1:] - 1, dest] += w * kernel
            return W % ell

        return matrix, terms, args

    return q, roots, build, mul


def coefficients(matrix, ell):
    n = len(matrix)
    power = matrix
    traces = []
    result = [1]
    for k in range(1, n + 1):
        traces.append(int(np.trace(power)) % ell)
        result.append(
            -sum(a * b for a, b in zip(result, reversed(traces)))
            * pow(k, -1, ell)
            % ell
        )
        if k < n:
            power = power @ matrix % ell
    return result


def exact(p, q, order, matrix):
    n = q - 1
    ks = [k for k in range(1, order) if math.gcd(k, order) == 1]
    degree = len(ks)
    # Integrality and the unitary norm bound justify signed CRT.
    bound = degree * max(math.comb(n, k) * 56**k for k in range(n + 1))
    M = 1
    acc = [[0] * degree for _ in range(n + 1)]
    L = p * (q + 1)
    for t in itertools.count(1):
        ell = t * L + 1
        if not s.isprime(ell):
            continue
        assert max(n, q + 1) * ell**2 < 2**63
        gen = int(s.primitive_root(ell))
        z = pow(gen, (ell - 1) // order, ell)
        inv = pow(M, -1, ell)
        raw = [[0] * degree for _ in range(n + 1)]
        for k in ks:
            a = matrix(ell, gen, order, k)
            for i, c in enumerate(coefficients(a, ell)):
                for j in range(degree):
                    raw[i][j] += c * pow(z, -k * j, ell)
        newM = M * ell
        for i, row in enumerate(acc):
            for j, v in enumerate(row):
                row[j] = v + M * ((raw[i][j] - v) * inv % ell)
        M = newM
        if M > 2 * bound:
            break

    def trace_pairing(j, l):
        reduced_order = order // math.gcd(order, l - j)
        return s.mobius(reduced_order) * degree / s.totient(reduced_order)

    gram = s.Matrix(degree, degree, trace_pairing)
    signed = lambda a: a if 2 * a <= M else a - M
    basis = gram.inv() * s.Matrix([[signed(v) for v in row] for row in acc]).T
    assert all(v.is_Integer for v in basis)
    return [[int(v) for v in row] for row in basis.T.tolist()]


def quadratic(p, q, matrix, squares):
    n = (q - 1) // 2
    blocks = [
        [i - 1 for i in range(1, q) if (i in squares) == sq] for sq in (True, False)
    ]
    # For conjugate coefficients u,v, the integers u+v and (u-v)/G
    # are bounded by twice the bound on either complex coefficient.
    bound = 2 * max(math.comb(n, k) * 56**k for k in range(n + 1))
    acc = [[0, 0] for _ in range(n + 1)]
    M = 1
    for t in itertools.count(1):
        ell = t * p * (q + 1) + 1
        if not s.isprime(ell):
            continue
        gen = int(s.primitive_root(ell))
        a = matrix(ell, gen, 2, 1)
        assert not np.any(a[np.ix_(*blocks)]) and not np.any(a[np.ix_(*blocks[::-1])])
        first, second = [coefficients(a[np.ix_(ii, ii)], ell) for ii in blocks]
        gauss = (
            sum(
                (1 if k in squares else -1) * pow(gen, (ell - 1) // p * k, ell)
                for k in range(1, p)
            )
            % ell
        )
        assert gauss * gauss % ell == -p % ell and q == p
        inv = pow(M, -1, ell)
        for row, u, v in zip(acc, first, second):
            for j, r in enumerate(((u + v) % ell, (u - v) * pow(gauss, -1, ell) % ell)):
                row[j] += M * ((r - row[j]) * inv % ell)
        M *= ell
        if M > 2 * bound:
            break
    return [
        [
            [(a if 2 * a <= M else a - M), sign * (b if 2 * b <= M else b - M)]
            for a, b in acc
        ]
        for sign in (1, -1)
    ]


def main(rows):
    z = s.Symbol("z")
    for p in (3, 11, 19, 29, 31, 41, 7):
        q, roots, build, mul = models(p)
        squares = set(mul[np.arange(1, q), np.arange(1, q)])
        for root in roots:
            matrix, _, _ = build(root, rows)
            for order in s.divisors((q + 1) // 2)[1:]:
                polys = (
                    quadratic(p, q, matrix, squares)
                    if order == 2
                    else [exact(p, q, order, matrix)]
                )
                for i, co in enumerate(polys):
                    det = [(-1) ** (len(co) - 1) * v for v in co[-1]]
                    field = z * z + p if order == 2 else s.cyclotomic_poly(order, z)
                    norm = int(
                        s.resultant(field, sum(v * z**j for j, v in enumerate(det)), z)
                    )
                    if order == 2:
                        assert norm % 4 == 0
                        norm //= 4
                    else:
                        norm, ok = s.integer_nthroot(norm, 2)
                        assert ok
                    block = (
                        None if order != 2 else ("square" if i == 0 else "nonsquare")
                    )
                    basis = (
                        "(1,z,...), cyclotomic"
                        if order != 2
                        else "(A+B*g)/2, g^2=-p, g=sum Legendre(t)*psi(t)"
                    )
                    print(
                        json.dumps(
                            dict(
                                q=q,
                                root=int(root),
                                order=order,
                                block=block,
                                basis=basis,
                                charpoly=co,
                                det=det,
                                norm=int(norm),
                            )
                        ),
                        flush=True,
                    )


if __name__ == "__main__":
    main(read_rows(sys.argv[1]))
