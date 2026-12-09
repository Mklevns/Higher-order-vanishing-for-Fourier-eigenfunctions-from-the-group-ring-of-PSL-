#!/usr/bin/env python3
"""Exact nullity over Q of the second-order system on the 3-core of the H-box, for eps = -1 and +1.

Usage: python exact_nullity.py [H]   (default H = 3). The nullity is the dimension of the space of
elements of I(N)^2 R ∩ (1 + eps S)R supported in the box, computed with fmpz (no modular reduction).
"""
import sys

import flint

import unimodular_kernel_search as u
from cert_extract import integer_system

H = float(sys.argv[1]) if len(sys.argv) > 1 else 3.0
ring = u.QuadraticRing(5)
verts, edges = u.build_unimodular_graph_fast(ring, H)
core = u.k_core_prune(len(verts), edges, 3)
for eps in (-1, 1):
    n_rows, cols = integer_system(ring, verts, core, "order2", eps)
    M = flint.fmpz_mat(n_rows, len(cols))
    for j, col in enumerate(cols):
        for r, v in col.items():
            M[r, j] = v
    rank = M.rank()
    print(f"H={H:g} order2 eps={eps:+d}: core {len(core)} edges, exact rank {rank}, "
          f"exact nullity over Q = {len(cols) - rank}")
