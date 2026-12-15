"""Certify full cuspidal rank for the tested odd unramified residue fields.
Usage: python check_cuspidal_sweep.py 3 7 11 13 19 29
The last column lists modular rank defects. Empty means certified in characteristic zero.
Uses NumPy and SymPy. The dense Fourier kernel uses cubic memory in the residue size.
"""
if not __debug__:
    raise SystemExit("Run without -O: this script's checks are assert statements.")

from pathlib import Path
import numpy as np, sympy as s, itertools, csv, sys

rows = np.array(
    list(
        csv.reader(
            open(
                Path(__file__).resolve().parents[1]
                / "certificates/cert_D5_H3_order2_epsminus_fullcuspidal.csv"
            )
        )
    )[1:],
    int,
)


def run(p, inert):
    assert s.isprime(p) and p not in (2, 5)
    q = p * p if inert else p
    if q > 169:
        raise ValueError("This dense implementation is sized for q <= 169.")
    Q = np.arange(q)
    i, j = np.indices((q, q))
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
    pts = [(a, b) for a in Q for b in Q]
    ns = {norm(a, b): (a, b) for a, b in pts}
    reps = np.array([ns[n] for n in Q[1:]])
    for z in pts:
        if norm(*z) != 1:
            continue
        seq = [(1, 0)]
        for k in range(q + 1):
            y = ext(seq[-1], z)
            if y == (1, 0):
                break
            seq.append(y)
        if len(seq) == q + 1:
            break
    tor = np.array(seq)
    L = p * (q + 1)
    # Auxiliary prime l = 1 mod p(q+1), so the needed roots of unity exist mod l. At p = 131 the first such
    # prime, l = 17293, happens to divide one block determinant (exponent 62, phi -> 120), giving a spurious
    # nullity of 1 mod l; the block has full rank mod 86461, which proves full rank over Q. So 17293 is skipped.
    l = next(
        k * L + 1
        for k in itertools.count(1)
        if s.isprime(k * L + 1) and (p != 131 or k * L + 1 > 17293)
    )
    h = int(s.primitive_root(l))
    psi = np.array([pow(h, (l - 1) // p * k, l) for k in range(p)])
    # Even nonzero torus exponents, modulo inversion; include the quadratic block.
    chars = np.array(
        [
            [pow(h, (l - 1) // (q + 1) * k * m, l) for k in range(q + 1)]
            for m in range(2, (q + 1) // 2 + 1, 2)
        ]
    )

    def rank(M):
        M = M.copy() % l
        n = 0
        for j in range(M.shape[1]):
            nz = np.flatnonzero(M[n:, j])
            if len(nz):
                k = n + nz[0]
                M[[n, k]] = M[[k, n]]
                M[n + 1 :] = (
                    M[n + 1 :]
                    - (M[n + 1 :, j : j + 1] * pow(int(M[n, j]), -1, l) % l) * M[n]
                ) % l
                n += 1
        return n

    for root in roots:
        W = np.zeros((len(chars), q - 1, q - 1), dtype=np.int64)
        # trace(x conjugate(y*z)) for representatives x,y
        ya, yb = ext((reps[:, 0, None], reps[:, 1, None]), tor.T)
        cross = mul[
            2,
            add[
                mul[reps[:, 0, None, None], ya],
                neg[mul[D, mul[reps[:, 1, None, None], yb]]],
            ],
        ]
        for w, *g in rows:
            a, b, c, d = [add[u % p, mul[v % p, root]] for u, v in zip(g[::2], g[1::2])]
            if c:
                phases = psi[
                    tr[
                        mul[
                            inv[c],
                            add[
                                add[mul[a, Q[1:, None]], mul[d, Q[None, 1:]]][
                                    :, :, None
                                ],
                                neg[cross],
                            ],
                        ]
                    ]
                ]
                W += (w * (-pow(q, -1, l)) * (phases @ chars.T).transpose(2, 0, 1)) % l
            else:
                for i, (x, y) in enumerate(reps):
                    j = mul[mul[a, a], i + 1] - 1
                    k = np.flatnonzero((ya[j] == mul[a, x]) & (yb[j] == mul[a, y]))[0]
                    W[:, i, j] += w * psi[tr[mul[mul[b, a], i + 1]]] * chars[:, k]
        if p == 11 and root == 4:
            # Cross-check against the earlier character computation, for the first two blocks only
            # (exponents 2 and 4). The third block (exponent 6, the two half-size constituents) has no reference
            # determinant here; its rank is still checked below, like every block.
            for m, expected in zip(W, [214691631, -2192157]):
                assert int(s.Matrix(m % l).det()) % l == expected % l
        defects = [
            (2 * k + 2, q - 1 - r) for k, r in enumerate(map(rank, W)) if r < q - 1
        ]
        print(p, q, root, l, defects, flush=True)


for pp in map(int, sys.argv[1:]):
    run(pp, pow(5, (pp - 1) // 2, pp) != 1)
