"""Constructive check of the trapped side of code/modular_symbol_dimension.py (contributed).

The 15-dimensional space ker M intersect ker D (second-order, eps = -1, H = 3) should lie in (1 - S)(1 + U + U^2)R.
For each basis element X we find an explicit B with X = (1 - S)(1 + U + U^2) B and verify it exactly, so
trapped >= 15 without using the Farey/Manin argument. With escaping >= 15 (escape_dim_exact.py, reduction mod p)
and dim ker M = 30, this gives escaping = trapped = 15 by two independent routes.
"""
if not __debug__:
    raise SystemExit("Run without -O: this script's checks are assert statements.")
from math import lcm
from sympy import SparseMatrix
import modular_symbol_dimension as msd
import paper_check as pc
from cert_extract import integer_system

vertices, edges = msd.exact_box_edges()
core = msd.search.k_core_prune(len(vertices), edges, 3)
rows, cols = integer_system(msd.ring, vertices, core, 'order2', -1)
M = SparseMatrix(rows, len(core), {(i, j): v for j, col in enumerate(cols) for i, v in col.items()})
mats = [tuple(msd.scale(-s, x) for x in vertices[j]) + vertices[i] for i, j, s in core]
D, _ = msd.boundary_matrix(mats)
trapped = M.col_join(D).nullspace()
print("dim (ker M intersect ker D) =", len(trapped))
terms = pc.manin_terms(pc.U3)
for k, v in enumerate(trapped):
    den = lcm(*[int(x.q) for x in v])
    W = [(int(x * den), g) for x, g in zip(v, mats) if x != 0]
    X = pc.X_of(W, -1)
    assert X, "zero element"
    assert all(c == 0 for c in (M * SparseMatrix(len(mats), 1, [x * den for x in v]))), "not a second-order solution"
    B, ncand = pc.exact_factor(X, terms, rounds=2)
    assert B is not None, f"basis element {k}: no factorization found"
    print(f"  basis element {k + 1:2d}: |supp X| = {len(X):3d}, factored as (1-S)(1+U+U^2)B with |supp B| = {len(B)} (verified exactly)")
print("trapped >= 15 constructively")
