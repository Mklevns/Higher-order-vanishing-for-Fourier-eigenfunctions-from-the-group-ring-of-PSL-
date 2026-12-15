#!/usr/bin/env python3
"""Exact checks of claims in unimodular_box_second_order_certificates.tex."""
if not __debug__:
    raise SystemExit("Run without -O: this script's checks are assert statements.")
import csv
import re
import subprocess
import sys
from collections import defaultdict

import flint

import unimodular_kernel_search as u
from manin_check import read_W, PSL2, sqrt5_roots

ring = u.QuadraticRing(5)
from pathlib import Path
CODE = Path(__file__).resolve().parent
CERTS = CODE.parent / "certificates"
HERE = str(CERTS) + "/"


def P(s):
    """Parse '-2+φ', '-1-φ', 'φ', '-φ', '0', '1', '2-φ' into (u, v) meaning u + v*phi."""
    s = s.replace(" ", "").replace("\\varphi", "φ")
    m = re.fullmatch(r"(-?\d+)?([+-]?)(\d*)(φ?)", s)
    if not m[4]:
        return (int(s), 0)
    u0 = int(m[1]) if m[1] else 0
    if m[1] is None and s.startswith("-"):
        return (0, -int(m[3] or 1))
    sign = -1 if m[2] == "-" else 1
    return (u0, sign * int(m[3] or 1))


T36 = """1|-2+φ|-1+φ|-1-φ|φ
-1|-2+φ|-1+φ|-1|-1
-1|-2+φ|-1+φ|-φ|0
1|-2+φ|-1+φ|0|-1-φ
1|-2+φ|0|-φ|-1-φ
1|-2+φ|0|φ|-1-φ
-2|-2+φ|0|0|-1-φ
1|-2+φ|1-φ|1+φ|φ
-1|-2+φ|1-φ|1|-1
-1|-2+φ|1-φ|φ|0
1|-2+φ|1-φ|0|-1-φ
2|-1-φ|-φ|-1+φ|0
-1|-1-φ|-φ|φ|-1+φ
2|-1-φ|φ|1-φ|0
-1|-1-φ|φ|-φ|-1+φ
-2|-1|-1|1|0
-1|-1|-1|-φ|-1-φ
2|-1|-1|0|-1
2|-1|0|1|-1
-4|-1|0|0|-1
-1|-1|1|φ|-1-φ
2|-1|1|0|-1
1|-1+φ|-2+φ|φ|-1+φ
1|-1+φ|-2+φ|-φ|1+φ
-2|-1+φ|-2+φ|0|φ
4|-1+φ|0|0|φ
1|-1+φ|2-φ|φ|1+φ
1|-1+φ|2-φ|-φ|-1+φ
-2|-1+φ|2-φ|0|φ
1|-φ|-1-φ|0|1-φ
2|-φ|-1+φ|-φ|0
-2|-φ|-1+φ|0|1-φ
-2|-φ|0|-φ|1-φ
2|-φ|0|0|1-φ
-2|-φ|1-φ|0|1-φ
1|-φ|1+φ|0|1-φ"""


def write_int_csv(path, W):
    with open(path, "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f, lineterminator="\n")  # match the committed LF file, so reruns leave it unchanged
        w.writerow(["coefficient", "a0", "a1", "b0", "b1", "c0", "c1", "d0", "d1"])
        for c, g in W:
            w.writerow([c, *[x for e in g for x in e]])


# ---- exact PSL2(Z[phi]) group-ring helpers ----
def neg(x):
    return (-x[0], -x[1])


def canon(g):
    a, b, c, d = g
    for x in (*c, *d, *a, *b):
        if x:
            return g if x > 0 else tuple(neg(y) for y in g)


def gmul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    M = ring.mul
    add = lambda p, q: (p[0] + q[0], p[1] + q[1])
    return canon((add(M(a, e), M(b, g)), add(M(a, f), M(b, h)), add(M(c, e), M(d, g)), add(M(c, f), M(d, h))))


S = canon(((0, 0), (-1, 0), (1, 0), (0, 0)))
T = canon(((1, 0), (1, 0), (0, 0), (1, 0)))
Tinv = canon(((1, 0), (-1, 0), (0, 0), (1, 0)))
I = canon(((1, 0), (0, 0), (0, 0), (1, 0)))
U_ST = gmul(S, T)
U3 = gmul(S, Tinv)
assert U3 == canon(((0, 0), (-1, 0), (1, 0), (-1, 0))), "U3 should be [[0,-1],[1,-1]] = S T^-1"


def X_of(W, eps):
    X = defaultdict(int)
    for c, g in W:
        g = canon(g)
        X[g] += c
        X[gmul(S, g)] += eps * c
    return {g: c for g, c in X.items() if c}


def J(g):
    a, b, c, d = g
    return canon((a, neg(b), neg(c), d))


def galois(g):
    return canon(tuple((x[0] + x[1], -x[1]) for x in g))


def ga_elem(terms):
    return [(c, t) for c, t in terms]


def manin_terms(V):
    V2 = gmul(V, V)
    return [(1, I), (1, V), (1, V2), (-1, S), (-1, gmul(S, V)), (-1, gmul(S, V2))]


def exact_factor(X, terms, rounds=2):
    """Search B (finite support) with sum_t c_t * t * B = X exactly over Q. Grow the candidate
    support by left-translates t^-1 * (current support) for `rounds` rounds."""
    inv = {}
    for c, t in terms:
        a, b, cc, d = t
        inv[t] = canon((d, neg(b), neg(cc), a))
    cand = set()
    frontier = set(X)
    for _ in range(rounds):
        new = {gmul(inv[t], h) for _, t in terms for h in frontier}
        cand |= new
        frontier = {gmul(t, g) for _, t in terms for g in new}
    cand = sorted(cand)
    rows = {}
    entries = []
    for j, g in enumerate(cand):
        for c, t in terms:
            h = gmul(t, g)
            i = rows.setdefault(h, len(rows))
            entries.append((i, j, c))
    for h in X:
        rows.setdefault(h, len(rows))
    A = flint.fmpq_mat(len(rows), len(cand) + 1)
    for i, j, c in entries:
        A[i, j] = A[i, j] + c
    for h, c in X.items():
        A[rows[h], len(cand)] = c
    rA = A.rank()
    M = flint.fmpq_mat(len(rows), len(cand), [A[i, j] for i in range(len(rows)) for j in range(len(cand))])
    rM = M.rank()
    if rA != rM:
        return None, len(cand)
    # solve: least-structure particular solution via rref of augmented matrix
    R, rank = A.rref()
    sol = [flint.fmpq(0)] * len(cand)
    for r in range(rank):
        piv = next(j for j in range(len(cand) + 1) if R[r, j] != 0)
        sol[piv] = R[r, len(cand)]
    B = {cand[j]: sol[j] for j in range(len(cand)) if sol[j] != 0}
    # exact verification
    chk = defaultdict(lambda: flint.fmpq(0))
    for g, v in B.items():
        for c, t in terms:
            chk[gmul(t, g)] += c * v
    assert all(chk[h] == X.get(h, 0) for h in set(chk) | set(X)), "factorization check failed"
    return B, len(cand)


def main():
    W36 = []
    for line in T36.splitlines():
        c, *m = line.split("|")
        W36.append((int(c), tuple(P(x) for x in m)))
    write_int_csv(HERE + "cert_D5_H3_order2_epsminus_fullcuspidal.csv", W36)
    W28 = read_W(HERE + "cert_D5_H3_order2_epsminus_nonmanin.csv")
    Wm2 = read_W(HERE + "cert_D5_H2_order2_epsminus.csv")
    Wp2 = read_W(HERE + "cert_D5_H2_order2_epsplus.csv")

    print("== Appendix W_-^(36) ==")
    phi, psi = (1 + 5 ** 0.5) / 2, (1 - 5 ** 0.5) / 2
    hmax = max(abs(a + b * s) for _, g in W36 for (a, b) in g for s in (phi, psi))
    print(f"  rows {len(W36)}, l1 {sum(abs(c) for c, _ in W36)}, max|w| {max(abs(c) for c, _ in W36)}, "
          f"bottom rows {len({canon(g)[2:] for _, g in W36})}, max|sigma_i| {hmax:.4f}")
    r = subprocess.run([sys.executable, str(CODE / "verify_cert.py"), HERE + "cert_D5_H3_order2_epsminus_fullcuspidal.csv",
                        "--D", "5", "--mode", "order2", "--eps", "-1"], capture_output=True, text=True, encoding="utf-8")
    print("  " + " | ".join((r.stdout + r.stderr).strip().splitlines()))

    for name, W, eps in (("H2 W_-", Wm2, -1), ("H2 W_+", Wp2, 1), ("H3 W28", W28, -1), ("H3 W36", W36, -1)):
        X = X_of(W, eps)
        JX = {J(g): c for g, c in X.items()}
        GX = {galois(g): c for g, c in X.items()}
        jsym = "+X" if JX == X else "-X" if JX == {g: -c for g, c in X.items()} else "neither"
        gsym = "+X" if GX == X else "-X" if GX == {g: -c for g, c in X.items()} else "neither"
        print(f"{name}: |supp X| = {len(X)}, sum of W coeffs = {sum(c for c, _ in W)}, JXJ = {jsym}, sigma(X) = {gsym}")

    print("\n== Theorem: exact factorization X_- = (1-S)(1+V+V^2) B in Q[PSL2(Z[phi])] ==")
    X = X_of(Wm2, -1)
    for vname, V in (("V = U3 = S T^-1 (paper)", U3), ("V = S T", U_ST)):
        B, ncand = exact_factor(X, manin_terms(V))
        if B is None:
            print(f"  {vname}: NO solution with B supported on {ncand} candidate elements (2-step neighbourhood)")
        else:
            coeffs = sorted({str(v) for v in B.values()})
            print(f"  {vname}: FOUND B with {len(B)} terms, coefficients {coeffs}; verified exactly")


if __name__ == "__main__":
    main()
