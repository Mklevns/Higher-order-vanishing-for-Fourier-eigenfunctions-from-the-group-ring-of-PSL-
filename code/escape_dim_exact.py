#!/usr/bin/env python3
"""Exact lower bound on the Manin-escaping dimension of I(N)^2 R ∩ (1 - S)R at H = 3 over Q(sqrt5).

1. Build the second-order system on the exact 3-core and compute an exact integer kernel basis (fmpz).
2. For each basis vector form X = (1 - S)W, reduce mod a prime above p in {11, 19}, and compute
   r = rank([L | pi(X_1) ... pi(X_k)]) - rank(L) exactly, where L spans pi((1 - S)(1 + V + V^2)R).
   The reduction is a ring homomorphism, so (kernel ∩ ideal) maps into the image of the ideal, and
   dim(kernel / (kernel ∩ ideal)) >= r. This proves that at least r dimensions escape.
"""
import flint

import unimodular_kernel_search as u
from cert_extract import integer_system
from manin_check import PSL2, sqrt5_roots

ring = u.QuadraticRing(5)
verts, edges = u.build_unimodular_graph_fast(ring, 3.0)
core = u.k_core_prune(len(verts), edges, 3)
n_rows, cols = integer_system(ring, verts, core, "order2", -1)
M = flint.fmpz_mat(n_rows, len(cols))
for j, col in enumerate(cols):
    for r, v in col.items():
        M[r, j] = v
K, k = M.nullspace()
print(f"H=3 order2 eps=-1: core {len(core)} edges, exact rank {M.rank()}, exact nullity over Q = {k}")

# group elements of each edge (same convention as cert_extract.write_csv)
mats = []
for (uu, vv, s) in core:
    cu, du = verts[uu]
    cv, dv = verts[vv]
    mats.append(((-s * cv[0], -s * cv[1]), (-s * dv[0], -s * dv[1]), cu, du))

for p in (11, 19):
    G = PSL2(p)
    n = len(G.elems)
    S = G.canon((0, p - 1, 1, 0))
    I = G.canon((1, 0, 0, 1))
    for vname, T in (("U3 = S T^-1", G.canon((1, p - 1, 0, 1))), ("S T", G.canon((1, 1, 0, 1)))):
        V = G.mul(S, T)
        V2 = G.mul(V, V)
        terms = [(1, I), (1, V), (1, V2), (-1, S), (-1, G.mul(S, V)), (-1, G.mul(S, V2))]
        for root in sqrt5_roots(p):
            red = lambda e: (e[0] + e[1] * root) % p
            A = flint.fmpz_mat(n, n + k)
            for j, g in enumerate(G.elems):
                for c, b in terms:
                    i = G.idx[G.mul(b, g)]
                    A[i, j] = A[i, j] + c
            rL = flint.fmpz_mat(n, n, [A[i, j] for i in range(n) for j in range(n)]).rank()
            pg = [G.canon(tuple(red(e) for e in m)) for m in mats]
            for t in range(k):
                for e, g in enumerate(pg):
                    w = K[e, t]
                    if w:
                        A[G.idx[g], n + t] = A[G.idx[g], n + t] + w
                        A[G.idx[G.mul(S, g)], n + t] = A[G.idx[G.mul(S, g)], n + t] - w
            print(f"  p={p} phi->{root:2d}, V = {vname}: rank L = {rL}, "
                  f"escaping dimension >= {A.rank() - rL}  [exact]")
