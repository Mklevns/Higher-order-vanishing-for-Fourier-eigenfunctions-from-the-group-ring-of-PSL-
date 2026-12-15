#!/usr/bin/env python3
"""Independent checker for the fourth-order counting certificates (Theorem D).

Written separately from cert_order4_counting.py and shares no code with it.

Input: an edge list (CSV or CSV.gz, columns a0,a1,b0,b1,c0,c1,d0,d1) of matrices
g = (a b; c d) over Z[phi], x = x0 + x1*phi, and a height H.

Checks, in exact integer arithmetic:
  * det g = 1 and every entry lies in the H-box;
  * the edges {top row, bottom row} (rows up to sign) are distinct and not loops;
  * the raw count |E| - 10|V|  (10 = number of monomials of degree <= 3);
  * for the group A = <sigma, theta, rho> ~ (Z/2)^3, where sigma is Galois
    conjugation, theta(g) = JgJ with J = diag(-1, 1), and rho(g) = gS:
    that the edge set is A-stable, and for every character chi and sign eps
    the count  dim span(E)_chi - dim(target)_chi,  a lower bound for the
    dimension of the chi-part of I(N)^4 R cap (1 + eps S)R on these edges.

Trace on the target: if tau fixes the coset N g_v, it acts on C[N]/I(N)^4 as
the automorphism tau_0 of N (sigma: eigenvalues 1, -1; theta: -1, -1; rho:
trivial) followed by a translation, which is unipotent for the I(N)-adic
filtration.  So the trace is sum_{k<=3} tr Sym^k(tau_0).

Every check raises an explicit error on failure (no assert statements), so
the verdict does not depend on whether Python runs with -O.

Usage: python verify_counting_cert.py EDGES.csv.gz H [KEY=VALUE ...]
"""
import csv
import gzip
import sys


class CheckFailed(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise CheckFailed(msg)


def mul(x, y):
    a, b = x
    c, d = y
    return (a * c + b * d, a * d + b * c + b * d)


def neg(x):
    return (-x[0], -x[1])


def gal(x):  # phi -> 1 - phi
    return (x[0] + x[1], -x[1])


def inbox(x, H):
    # 2x = (2a+b) + b*sqrt5 ; both embeddings bounded by H  <=>  |2a+b| + sqrt5|b| <= 2H
    a, b = x
    s = 2 * H - abs(2 * a + b)
    return s >= 0 and 5 * b * b <= s * s


def row_key(r):
    return min(r, (neg(r[0]), neg(r[1])))


def edge_key(g):
    a, b, c, d = g
    r1, r2 = row_key((a, b)), row_key((c, d))
    return (r1, r2) if r1 < r2 else (r2, r1)


def tau_mat(g, s, t, r):
    a, b, c, d = g
    if s:
        a, b, c, d = gal(a), gal(b), gal(c), gal(d)
    if t:
        b, c = neg(b), neg(c)
    if r:  # g S = (b, -a; d, -c)
        a, b, c, d = b, neg(a), d, neg(c)
    return (a, b, c, d)


def tau_row(v, s, t, r):
    g = tau_mat((v[0], v[1], (0, 0), (0, 0)), s, t, r)
    return row_key((g[0], g[1]))


def same_pm(g, h):
    return g == h or g == tuple(neg(x) for x in h)


def fiber_trace(s, t):
    l1, l2 = (1, -1) if s else (1, 1)
    if t:
        l1, l2 = -l1, -l2
    return sum(l1 ** i * l2 ** (k - i) for k in range(4) for i in range(k + 1))


def main():
    try:
        run()
    except CheckFailed as e:
        raise SystemExit(f"FAILED: {e}")


def run():
    path, H = sys.argv[1], int(sys.argv[2])
    expect = dict(a.split("=", 1) for a in sys.argv[3:] if "=" in a)
    opener = gzip.open if path.endswith(".gz") else open
    mats, keys, verts = [], set(), set()
    with opener(path, "rt", encoding="utf-8") as f:
        rd = csv.reader(f)
        require(next(rd, None) == ["a0", "a1", "b0", "b1", "c0", "c1", "d0", "d1"], "bad header")
        for row in rd:
            v = [int(x) for x in row]
            g = ((v[0], v[1]), (v[2], v[3]), (v[4], v[5]), (v[6], v[7]))
            a, b, c, d = g
            ad, bc = mul(a, d), mul(b, c)
            require((ad[0] - bc[0], ad[1] - bc[1]) == (1, 0), f"det != 1: {row}")
            require(all(inbox(x, H) for x in g), f"outside box: {row}")
            k = edge_key(g)
            require(k[0] != k[1], f"loop: {row}")
            require(k not in keys, f"duplicate edge: {row}")
            keys.add(k)
            verts.update(k)
            mats.append(g)
    nV, nE = len(verts), len(mats)
    require(nE > 0, "no edges")

    taus = [(m & 1, (m >> 1) & 1, (m >> 2) & 1) for m in range(8)]
    trV = [0] * 8
    trE = {+1: [0] * 8, -1: [0] * 8}
    for i, (s, t, r) in enumerate(taus):
        ft = fiber_trace(s, t)
        for v in verts:
            w = tau_row(v, s, t, r)
            require(w in verts, "vertex set not A-stable")
            if w == v:
                trV[i] += ft
        for g in mats:
            h = tau_mat(g, s, t, r)
            require(edge_key(h) in keys, "edge set not A-stable")
            if same_pm(h, g):
                trE[1][i] += 1
                trE[-1][i] += 1
            else:
                a, b, c, d = g
                if same_pm(h, (neg(c), neg(d), a, b)):  # h = +-Sg
                    trE[1][i] += 1
                    trE[-1][i] -= 1

    def chi(c, i):
        return -1 if bin(c & i).count("1") % 2 else 1

    print(f"H = {H}: |V| = {nV}, |E| = {nE}, |E| - 10|V| = {nE - 10 * nV}")
    best = {}
    totV, totE = 0, {1: 0, -1: 0}
    for c in range(8):
        dV = sum(chi(c, i) * trV[i] for i in range(8))
        require(dV % 8 == 0, f"vertex character sum for chi{c} not divisible by 8")
        dV //= 8
        totV += dV
        line = []
        for eps in (1, -1):
            dE = sum(chi(c, i) * trE[eps][i] for i in range(8))
            require(dE % 8 == 0, f"edge character sum for chi{c}, eps={eps:+d} not divisible by 8")
            dE //= 8
            totE[eps] += dE
            best[(c, eps)] = dE - dV
            line.append(f"eps={eps:+d}: {dE} - {dV} = {dE - dV:+d}")
        sig = ["+-"[(c >> j) & 1] for j in range(3)]
        print(f"  chi{c} (sigma{sig[0]}, theta{sig[1]}, rho{sig[2]}): " + ";  ".join(line))
    require(totV == 10 * nV and totE[1] == nE and totE[-1] == nE, "isotypic dimensions do not add up")
    for eps in (1, -1):
        c = max(range(8), key=lambda c: best[(c, eps)])
        print(f"  best eps={eps:+d}: chi{c}, nullity >= {best[(c, eps)]:+d}")
    for k, v in expect.items():
        if k == "raw":
            got = nE - 10 * nV
        else:  # e.g. chi1m = chi1, eps = -1
            got = best[(int(k[3]), 1 if k[4] == "p" else -1)]
        require(got == int(v), f"expected {k}={v}, got {got}")
    print("PASS")


if __name__ == "__main__":
    main()
