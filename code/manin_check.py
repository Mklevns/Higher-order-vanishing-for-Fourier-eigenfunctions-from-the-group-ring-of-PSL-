#!/usr/bin/env python3
"""
Exact test of X = (1 + eps S) W  against the Manin-type right ideal
        M := (1 - S)(1 + U + U^2) R,      U = S T  (U = T S gives the same ideal),
by reduction modulo a split prime  p = P * P'  of O_K = Z[phi]:

    pi_P : R = C[PSL_2(O)]  ->  C[G],   G = PSL_2(O/P) = PSL_2(F_p)   (ring homomorphism)

pi_P(M) ⊆ a C[G] with a = (1 - s)(1 + u + u^2), so
    pi_P(X) not in a C[G]  ==>  X not in M     (rigorous escape certificate).
Membership is decided by EXACT integer ranks:  rank[L_a | x] == rank[L_a] + (x escapes).
(If pi_P(X) IS in a C[G], that is only consistent with X in M, not a proof of it.)

Input CSV: either the integer format of cert_extract.py (a0,a1,b0,b1,c0,c1,d0,d1) or the
string format "coefficient,a,b,c,d" with entries like "-1+1φ". Rows are W; X = W + eps*S*W.
"""
if not __debug__:
    raise SystemExit("Run without -O: this script's checks are assert statements.")
import argparse
import csv
import re
import sys
import time

import flint


def parse_elem(s):
    m = re.fullmatch(r"\s*(-?\d+)([+-])(\d+)\S+\s*", s)
    return (int(m[1]), int(m[3]) * (1 if m[2] == "+" else -1))


def read_W(path):
    W = []
    with open(path, encoding="utf-8-sig") as f:
        for row in csv.reader(f):
            if not row or row[0].startswith("#") or row[0] == "coefficient":
                continue
            w = int(row[0])
            if len(row) >= 9 and all(re.fullmatch(r"-?\d+", x) for x in row[1:9]):
                v = list(map(int, row[1:9]))
                g = ((v[0], v[1]), (v[2], v[3]), (v[4], v[5]), (v[6], v[7]))
            else:
                g = tuple(parse_elem(x) for x in row[1:5])
            W.append((w, g))
    return W


def sqrt5_roots(p):
    """Roots r of x^2 - x - 1 mod p (the images of phi under the two primes above p)."""
    return [r for r in range(p) if (r * r - r - 1) % p == 0]


class PSL2:
    def __init__(self, p):
        self.p = p
        elems = []
        seen = {}
        for a in range(p):
            for b in range(p):
                for c in range(p):
                    for d in range(p):
                        if (a * d - b * c) % p == 1:
                            k = self.canon((a, b, c, d))
                            if k not in seen:
                                seen[k] = len(elems)
                                elems.append(k)
        self.elems, self.idx = elems, seen

    def canon(self, m):
        p = self.p
        n = tuple((-x) % p for x in m)
        m = tuple(x % p for x in m)
        return min(m, n)

    def mul(self, x, y):
        p = self.p
        a, b, c, d = x
        e, f, g, h = y
        return self.canon((a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("csv", nargs="+")
    ap.add_argument("--eps", type=int, choices=[-1, 1], default=-1)
    ap.add_argument("--primes", type=int, nargs="+", default=[11, 19])
    args = ap.parse_args()

    Ws = {path: read_W(path) for path in args.csv}
    for p in args.primes:
        roots = sqrt5_roots(p)
        if len(roots) != 2:
            print(f"p={p}: not split in Z[phi], skipping")
            continue
        t0 = time.perf_counter()
        G = PSL2(p)
        n = len(G.elems)
        S = G.canon((0, p - 1, 1, 0))
        T = G.canon((1, 1, 0, 1))
        U = G.mul(S, T)
        U2 = G.mul(U, U)
        assert G.mul(U, U2) == G.canon((1, 0, 0, 1)), "U must have order 3"
        terms = [(1, G.canon((1, 0, 0, 1))), (1, U), (1, U2),
                 (-1, S), (-1, G.mul(S, U)), (-1, G.mul(S, U2))]   # a = (1 - s)(1 + u + u^2)
        L = flint.fmpz_mat(n, n)
        for j, g in enumerate(G.elems):
            for coeff, b in terms:
                i = G.idx[G.mul(b, g)]
                L[i, j] = int(L[i, j]) + coeff
        rL = L.rank()
        print(f"p={p}: |G|={n}, exact rank of a*C[G] = {rL} ({time.perf_counter()-t0:.1f}s)")
        for r in roots:
            red = lambda e: (e[0] + e[1] * r) % p
            for path, W in Ws.items():
                x = [0] * n
                for w, (a, b, c, d) in W:
                    g = G.canon((red(a), red(b), red(c), red(d)))
                    Sg = G.mul(S, g)
                    x[G.idx[g]] += w
                    x[G.idx[Sg]] += args.eps * w
                A = flint.fmpz_mat(n, n + 1)
                for i in range(n):
                    for j in range(n):
                        if L[i, j]:
                            A[i, j] = L[i, j]
                    A[i, n] = x[i]
                rA = A.rank()
                verdict = "ESCAPES  =>  X not in (1-S)(1+U+U^2)R  [proof]" if rA > rL \
                    else "in a*C[G] (consistent with Manin membership; not a proof)"
                print(f"  phi -> {r:2d}  {path.split(chr(92))[-1]}: pi(X) nonzero={any(x)}, {verdict}")


if __name__ == "__main__":
    main()
