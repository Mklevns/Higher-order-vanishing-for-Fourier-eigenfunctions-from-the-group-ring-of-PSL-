#!/usr/bin/env python3
"""
Independent verifier (shares no code with the search) for a certificate CSV.

Checks, in exact integer arithmetic, directly from the definitions:
  (0) every listed g = [[a, b], [c, d]] has entries in O_K and det g = 1;
  (1) X := sum_g w_g (g + eps * S g) in C[PSL_2(O_K)], with S = [[0,-1],[1,0]],
      is nonzero and satisfies S X = eps X  (so X in (1 + eps S) R);
  (2) for every right coset Gamma_inf h (= bottom row up to sign), with a fixed
      representative h_0 and h = T^beta h_0, the moments
          sum w * P(beta)  vanish for all P in the moment space:
        order2: {1, b0, b1}                          (deg <= 1)
        mixed:  {1, b0, b1, N(beta)}                 (= {1, x1, x2, x1*x2})
        order3: {1, b0, b1, b0^2, b0*b1, b1^2}       (deg <= 2)
        orderM: all b0^i b1^j with i + j <= M-1
      where beta = b0 + b1*omega; also checks top(h) - top(h_0) == beta*bottom
      exactly, i.e. h really equals T^beta h_0.
      ((2) is equivalent to X in J_m = Delta^m R by the polynomial-moment lemma;
       linear change of coordinates (b0, b1) <-> (sigma1, sigma2) preserves
       the degree filtration, and N(beta) = sigma1(beta)*sigma2(beta).)
Usage: python verify_cert.py CERT.csv --D 5 --mode order3 --eps 1
"""
import argparse
import csv
from collections import defaultdict


class Ring:
    def __init__(self, D):
        self.half = D % 4 == 1
        self.k = (D - 1) // 4 if self.half else D   # omega^2 = omega + k  or  omega^2 = D

    def mul(self, x, y):
        a, b = x
        c, d = y
        if self.half:
            return (a * c + self.k * b * d, a * d + b * c + b * d)
        return (a * c + self.k * b * d, a * d + b * c)

    def sub(self, x, y):
        return (x[0] - y[0], x[1] - y[1])

    def norm(self, x):
        a, b = x
        return a * a + a * b - self.k * b * b if self.half else a * a - self.k * b * b

    def div_exact(self, x, y):
        """x / y in O_K if it exists (y != 0)."""
        # x / y = x * conj(y) / N(y)
        a, b = y
        conj = (a + b, -b) if self.half else (a, -b)
        num = self.mul(x, conj)
        n = self.norm(y)
        if num[0] % n or num[1] % n:
            return None
        return (num[0] // n, num[1] // n)


def neg(x):
    return (-x[0], -x[1])


def canon(m):
    """PSL_2 canonical form of matrix ((a,b),(c,d)) with entries in O: make bottom row's first nonzero int coord > 0."""
    a, b, c, d = m
    for x in (c[0], c[1], d[0], d[1]):
        if x:
            return m if x > 0 else (neg(a), neg(b), neg(c), neg(d))
    raise ValueError("zero bottom row")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("csv")
    ap.add_argument("--D", type=int, required=True)
    ap.add_argument("--mode", required=True, help="orderM (M>=2) or mixed")
    ap.add_argument("--eps", type=int, choices=[-1, 1], required=True)
    args = ap.parse_args()
    R = Ring(args.D)

    X = defaultdict(int)
    n_g = 0
    with open(args.csv, encoding="utf-8-sig") as f:
        for row in csv.reader(f):
            if not row or row[0].startswith("#") or row[0] == "coefficient":
                continue
            w = int(row[0])
            a0, a1, b0, b1, c0, c1, d0, d1 = map(int, row[1:9])
            a, b, c, d = (a0, a1), (b0, b1), (c0, c1), (d0, d1)
            det = R.sub(R.mul(a, d), R.mul(b, c))
            assert det == (1, 0), f"det != 1 for {row}"
            g = canon((a, b, c, d))
            Sg = canon((neg(c), neg(d), a, b))
            X[g] += w
            X[Sg] += args.eps * w
            n_g += 1
    X = {h: w for h, w in X.items() if w}
    print(f"(0) {n_g} matrices, all det = 1 in O_K")
    assert X, "X is zero"
    for h, w in X.items():
        a, b, c, d = h
        assert X.get(canon((neg(c), neg(d), a, b)), 0) == args.eps * w, "S X != eps X"
    print(f"(1) X has {len(X)} group elements in its support, X != 0, and S X = {args.eps:+d} X")

    cosets = defaultdict(list)
    for h, w in X.items():
        cosets[(h[2], h[3])].append((h, w))
    worst = 0
    for (c, d), elems in cosets.items():
        h0 = elems[0][0]
        mom = defaultdict(int)
        for (a, b, _, _), w in elems:
            da, db = R.sub(a, h0[0]), R.sub(b, h0[1])
            # beta from whichever bottom entry is nonzero, then check both rows
            beta = R.div_exact(da, c) if c != (0, 0) else R.div_exact(db, d)
            assert beta is not None and R.mul(beta, c) == da and R.mul(beta, d) == db, "not in same coset"
            x, y = beta
            if args.mode == "mixed":
                mons = (1, x, y, R.norm(beta))
            else:
                M = int(args.mode[5:])
                mons = tuple(x ** i * y ** j for i in range(M) for j in range(M - i))  # all i+j <= M-1
            for i, m in enumerate(mons):
                mom[i] += w * m
        worst = max(worst, max(abs(v) for v in mom.values()))
        assert all(v == 0 for v in mom.values()), f"moment failure at coset bottom row {(c, d)}: {dict(mom)}"
    print(f"(2) all {len(cosets)} cosets: every moment vanishes exactly  =>  X in J_m & (1 {'+' if args.eps > 0 else '-'} S) R")
    print("VERIFIED")


if __name__ == "__main__":
    main()
