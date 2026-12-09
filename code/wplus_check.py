#!/usr/bin/env python3
"""Prove W_+ is not in I_rel = (1+S)R + (1+V+V^2)R for V = S T^-1 and V = S T, by reduction mod primes above 11, 19.

pi: C[PSL2(Z[phi])] -> C[PSL2(F_p)] is a surjective ring homomorphism, so pi(I_rel) = (1+s)C[G] + (1+v+v^2)C[G].
If pi(W_+) is outside that subspace (exact integer ranks), W_+ is outside I_rel. Also confirms pi(W_-) is inside.
"""
from pathlib import Path

import flint

from manin_check import PSL2, read_W, sqrt5_roots

CERTS = Path(__file__).resolve().parent.parent / "certificates"
Wp = read_W(str(CERTS / "cert_D5_H2_order2_epsplus.csv"))
Wm = read_W(str(CERTS / "cert_D5_H2_order2_epsminus.csv"))
ok = True
for p in (11, 19):
    G = PSL2(p)
    n = len(G.elems)
    S = G.canon((0, p - 1, 1, 0))
    I = G.canon((1, 0, 0, 1))
    for vname, T in (("S T^-1", G.canon((1, p - 1, 0, 1))), ("S T", G.canon((1, 1, 0, 1)))):
        V = G.mul(S, T)
        V2 = G.mul(V, V)
        A = flint.fmpz_mat(n, 2 * n + 1)
        for j, g in enumerate(G.elems):
            for b in (I, S):
                i = G.idx[G.mul(b, g)]
                A[i, j] = A[i, j] + 1
            for b in (I, V, V2):
                i = G.idx[G.mul(b, g)]
                A[i, n + j] = A[i, n + j] + 1
        rM = flint.fmpz_mat(n, 2 * n, [A[i, j] for i in range(n) for j in range(2 * n)]).rank()
        for r in sqrt5_roots(p):
            res = {}
            for name, W in (("W_+", Wp), ("W_-", Wm)):
                B = flint.fmpz_mat(A)
                for w, (a, b, c, d) in W:
                    red = lambda e: (e[0] + e[1] * r) % p
                    g = G.canon((red(a), red(b), red(c), red(d)))
                    B[G.idx[g], 2 * n] = B[G.idx[g], 2 * n] + w
                res[name] = B.rank() > rM
            ok &= res["W_+"] and not res["W_-"]
            print(f"p={p} phi->{r:2d} V={vname}: W_+ outside pi(I_rel): {res['W_+']}   W_- outside: {res['W_-']}")
print("W_+ NOT IN I_rel [proof]" if ok else "UNEXPECTED RESULT")
