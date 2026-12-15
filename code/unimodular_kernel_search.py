#!/usr/bin/env python3
"""
Fast k-core pruner + sparse F_p nullspace solver for unimodular graphs over
real quadratic rings O_K in Q(sqrt(D)).

Supports:
  - D = 5 (Z[phi], omega = (1+sqrt(5))/2), D = 2 (Z[sqrt(2)]), D = 3 (Z[sqrt(3)]), or any squarefree D > 1
  - order2 (3 conds/vertex: 1, beta_0, beta_1)
  - mixed  (4 conds/vertex: 1, beta_0, beta_1, N(beta))
  - order3 (6 conds/vertex: 1, beta_0, beta_1, beta_0^2, beta_0*beta_1, beta_1^2)
  - Two-prime verification (61-bit Mersenne prime + 62-bit prime)
  - Optional CRT + rational reconstruction to extract an exact integer certificate CSV
"""
if not __debug__:
    raise SystemExit("Run without -O: this script's checks are assert statements.")

import argparse
import re
import csv
import math
import time
from collections import deque
from sympy.ntheory.modular import crt
from sympy.ntheory.continued_fraction import continued_fraction_convergents, continued_fraction_iterator
from sympy import Rational

try:
    from numba import njit
    HAS_NUMBA = True
except ImportError:
    HAS_NUMBA = False


# ==============================================================================
# 1. Quadratic Ring Arithmetic: O_K = Z + Z * omega
# ==============================================================================

class QuadraticRing:
    def __init__(self, D: int):
        self.D = D
        self.sqD = math.sqrt(D)
        if D % 4 == 1:
            self.half_int = True
            self.k = (D - 1) // 4
            self.w1 = 0.5 * (1.0 + self.sqD)
            self.w2 = 0.5 * (1.0 - self.sqD)
            self.omega_str = "φ" if D == 5 else "ω"
        else:
            self.half_int = False
            self.k = D
            self.w1 = self.sqD
            self.w2 = -self.sqD
            self.omega_str = f"√{D}"

    def emb(self, u: int, v: int):
        return (u + v * self.w1, u + v * self.w2)

    def mul(self, a, b):
        if self.half_int:
            return (
                a[0] * b[0] + self.k * a[1] * b[1],
                a[0] * b[1] + a[1] * b[0] + a[1] * b[1],
            )
        return (
            a[0] * b[0] + self.D * a[1] * b[1],
            a[0] * b[1] + a[1] * b[0],
        )

    def norm(self, u: int, v: int) -> int:
        if self.half_int:
            return u * u + u * v - self.k * v * v
        return u * u - self.D * v * v

    def fmt(self, a) -> str:
        u, v = a
        sign = "+" if v >= 0 else "-"
        return f"{u}{sign}{abs(v)}{self.omega_str}"

    def box_elements(self, H: float):
        vmax = int(math.floor(2.0 * H / self.sqD)) + 1
        elems = []
        for v in range(-vmax, vmax + 1):
            umin = int(math.ceil(max(-H - v * self.w1, -H - v * self.w2) - 1e-12))
            umax = int(math.floor(min(H - v * self.w1, H - v * self.w2) + 1e-12))
            for u in range(umin, umax + 1):
                x1, x2 = self.emb(u, v)
                if abs(x1) <= H + 1e-12 and abs(x2) <= H + 1e-12:
                    elems.append((u, v))
        return elems


def canon_vec(c, d):
    for x in (c[0], c[1], d[0], d[1]):
        if x != 0:
            if x < 0:
                return ((-c[0], -c[1]), (-d[0], -d[1]))
            return (c, d)
    return None


# ==============================================================================
# 2. Fast Hash-Indexed Unimodular Graph Construction (O(|V| * |box|) time)
# ==============================================================================

def find_one_lift(ring: QuadraticRing, c, d):
    """
    Find one (a0, b0) in O_K^2 such that det((a0, b0), (c, d)) = a0*d - b0*c = 1.
    Solves a 4x4 integer linear system over Z in closed form via gcd/reduction.
    """
    # Let a0 = x0 + x1*w, b0 = y0 + y1*w.
    # Equation a0*d - b0*c = (1, 0) is a 2x4 integer system M * [x0, x1, y0, y1]^T = [1, 0]^T.
    d0, d1 = d
    c0, c1 = c
    if ring.half_int:
        k = ring.k
        # row 0 (const): d0*x0 + (k*d1)*x1 - c0*y0 - (k*c1)*y1 = 1
        # row 1 (omega): d1*x0 + (d0+d1)*x1 - c1*y0 - (c0+c1)*y1 = 0
        row0 = [d0, k * d1, -c0, -k * c1]
        row1 = [d1, d0 + d1, -c1, -(c0 + c1)]
    else:
        D = ring.D
        row0 = [d0, D * d1, -c0, -D * c1]
        row1 = [d1, d0, -c1, -c0]

    # Solve 2x4 integer system via unimodular column operations (Hermite-like reduction)
    A = [row0[:], row1[:]]
    U = [[1 if i == j else 0 for j in range(4)] for i in range(4)]

    def col_swap(i, j):
        if i == j:
            return
        for r in range(2):
            A[r][i], A[r][j] = A[r][j], A[r][i]
        for r in range(4):
            U[r][i], U[r][j] = U[r][j], U[r][i]

    def col_add(src, dst, q):
        # col[dst] += q * col[src]
        for r in range(2):
            A[r][dst] += q * A[r][src]
        for r in range(4):
            U[r][dst] += q * U[r][src]

    # Reduce row 0 to [g0, 0, 0, 0]
    for col in range(1, 4):
        while A[0][col] != 0:
            # Euclid: keep the smaller-magnitude nonzero entry as pivot
            if A[0][0] == 0 or abs(A[0][col]) < abs(A[0][0]):
                col_swap(0, col)
            q = A[0][col] // A[0][0]
            col_add(0, col, -q)
    if A[0][0] < 0:
        col_add(0, 0, -2)

    # Reduce row 1 across cols 1..3 to [..., g1, 0, 0]
    for col in range(2, 4):
        while A[1][col] != 0:
            if A[1][1] == 0 or abs(A[1][col]) < abs(A[1][1]):
                col_swap(1, col)
            q = A[1][col] // A[1][1]
            col_add(1, col, -q)
    if A[1][1] < 0:
        col_add(1, 1, -2)

    if A[0][0] != 1 or A[1][1] != 1:
        return None  # Not unimodularly completable

    # Need A[0][0]*z0 = 1 => z0 = 1; A[1][0]*z0 + A[1][1]*z1 = 0 => z1 = -A[1][0]
    z0 = 1
    z1 = -A[1][0]
    sol = [U[r][0] * z0 + U[r][1] * z1 for r in range(4)]
    a0 = (sol[0], sol[1])
    b0 = (sol[2], sol[3])
    # Verify
    p1 = ring.mul(a0, d)
    p2 = ring.mul(b0, c)
    assert (p1[0] - p2[0], p1[1] - p2[1]) == (1, 0)
    return a0, b0


def build_unimodular_graph_fast(ring: QuadraticRing, H: float):
    """
    Constructs vertices +-v in box [-H, H]^2 and all unimodular edges det(v, w) = +-1
    in O(|V| * |box|) time using direct coset translation enumeration.
    """
    elems = ring.box_elements(H)
    zero = (0, 0)
    verts_set = set()
    for c in elems:
        for d in elems:
            if c == zero and d == zero:
                continue
            if math.gcd(math.gcd(abs(c[0]), abs(c[1])), math.gcd(abs(d[0]), abs(d[1]))) != 1:
                continue
            verts_set.add(canon_vec(c, d))

    verts = sorted(verts_set)
    v2idx = {v: i for i, v in enumerate(verts)}
    edges = []

    # For each vertex v_i = (c, d), any neighbor w = (a, b) with det(w, v_i) = +1
    # has the exact form (a0 + beta*c, b0 + beta*d) for beta in O_K.
    # Bounding |a|, |b| <= H in both embeddings restricts beta to a small O(1) interval!
    for i, (c, d) in enumerate(verts):
        lift = find_one_lift(ring, c, d)
        if lift is None:
            continue
        a0, b0 = lift

        # Determine tight bounds on beta_1, beta_2 in the two embeddings:
        # |a0_m + beta_m * c_m| <= H  and  |b0_m + beta_m * d_m| <= H  for m in {1, 2}
        a0_1, a0_2 = ring.emb(*a0)
        b0_1, b0_2 = ring.emb(*b0)
        c_1, c_2 = ring.emb(*c)
        d_1, d_2 = ring.emb(*d)

        lo1, hi1 = -1e18, 1e18
        lo2, hi2 = -1e18, 1e18
        for base, step, idx in ((a0_1, c_1, 1), (b0_1, d_1, 1), (a0_2, c_2, 2), (b0_2, d_2, 2)):
            if abs(step) > 1e-12:
                r1 = (-H - base) / step
                r2 = (H - base) / step
                if r1 > r2:
                    r1, r2 = r2, r1
                if idx == 1:
                    lo1 = max(lo1, r1 - 1e-9)
                    hi1 = min(hi1, r2 + 1e-9)
                else:
                    lo2 = max(lo2, r1 - 1e-9)
                    hi2 = min(hi2, r2 + 1e-9)

        if lo1 > hi1 or lo2 > hi2:
            continue

        # Enumerate integer pairs (bu, bv) such that beta = bu + bv * omega satisfies
        # lo1 <= bu + bv*w1 <= hi1 and lo2 <= bu + bv*w2 <= hi2
        bv_min = int(math.floor((lo1 - hi2) / ring.sqD)) - 1
        bv_max = int(math.ceil((hi1 - lo2) / ring.sqD)) + 1
        for bv in range(bv_min, bv_max + 1):
            bu_min = int(math.ceil(max(lo1 - bv * ring.w1, lo2 - bv * ring.w2) - 1e-9))
            bu_max = int(math.floor(min(hi1 - bv * ring.w1, hi2 - bv * ring.w2) + 1e-9))
            for bu in range(bu_min, bu_max + 1):
                beta = (bu, bv)
                bc = ring.mul(beta, c)
                bd = ring.mul(beta, d)
                a = (a0[0] + bc[0], a0[1] + bc[1])
                b = (b0[0] + bd[0], b0[1] + bd[1])
                w_canon = canon_vec(a, b)
                j = v2idx.get(w_canon)
                if j is not None and j > i:
                    # Compute exact det(v_i, v_j) in {+1, -1}
                    cj, dj = verts[j]
                    p1 = ring.mul(c, dj)
                    p2 = ring.mul(d, cj)
                    det0 = p1[0] - p2[0]
                    edges.append((i, j, det0))

    return verts, edges


# ==============================================================================
# 3. Linear-Time k-Core Graph Pruner
# ==============================================================================

def k_core_prune(nV: int, edges, min_deg: int):
    adj = [set() for _ in range(nV)]
    for eid, (u, v, _) in enumerate(edges):
        adj[u].add(eid)
        adj[v].add(eid)

    active_e = [True] * len(edges)
    active_v = [True] * nV
    q = deque(v for v in range(nV) if len(adj[v]) < min_deg)
    for v in q:
        active_v[v] = False

    while q:
        v = q.popleft()
        for eid in list(adj[v]):
            if active_e[eid]:
                active_e[eid] = False
                u, w, _ = edges[eid]
                other = w if u == v else u
                adj[other].discard(eid)
                if active_v[other] and len(adj[other]) < min_deg:
                    active_v[other] = False
                    q.append(other)

    return [edges[i] for i in range(len(edges)) if active_e[i]]


# ==============================================================================
# 4. Sparse Matrix Assembly & Markowitz Sparse Gaussian Elimination mod p
# ==============================================================================

def _coloops_exact(vectors):
    """Indices of coloops among `vectors` (integer tuples, all same length) over Q:
    i is a coloop iff vectors[i] is not in the Q-span of the others.
    RREF of the matrix whose columns are the vectors: a column is a coloop iff it is a
    pivot column and its pivot row is zero in every free (non-pivot) column."""
    from fractions import Fraction
    n = len(vectors)
    r_dim = len(vectors[0])
    A = [[Fraction(vectors[j][i]) for j in range(n)] for i in range(r_dim)]
    pivots = []  # (row, col)
    row = 0
    for col in range(n):
        if row == r_dim:
            break
        piv = next((i for i in range(row, r_dim) if A[i][col] != 0), None)
        if piv is None:
            continue
        A[row], A[piv] = A[piv], A[row]
        inv = 1 / A[row][col]
        A[row] = [x * inv for x in A[row]]
        for i in range(r_dim):
            if i != row and A[i][col] != 0:
                f = A[i][col]
                A[i] = [a - f * b for a, b in zip(A[i], A[row])]
        pivots.append((row, col))
        row += 1
    pivot_cols = {c for _, c in pivots}
    free_cols = [c for c in range(n) if c not in pivot_cols]
    return [c for r, c in pivots if all(A[r][f] == 0 for f in free_cols)]


def coloop_prune(ring, verts, edges, mode: str, log=None):
    """
    Exact pruning: in any kernel vector, the beta-points used at each vertex carry a
    dependency with all-nonzero coefficients among their moment vectors, so a point that is a
    coloop (not in the span of the other active points at that vertex) must carry weight 0.
    Remove such edges and iterate to a fixed point. Subsumes the (m+1)-core.
    """
    inc = [[] for _ in range(len(verts))]
    point = {}  # (edge_id, endpoint) -> moment vector
    for eid, (u, v, s) in enumerate(edges):
        inc[u].append(eid)
        inc[v].append(eid)
    tops = {}
    for eid, (u, v, s) in enumerate(edges):
        cu, du = verts[u]
        cv, dv = verts[v]
        tops[(eid, u)] = ((-s * cv[0], -s * cv[1]), (-s * dv[0], -s * dv[1]))
        tops[(eid, v)] = ((s * cu[0], s * cu[1]), (s * du[0], s * du[1]))
    for x in range(len(verts)):
        if not inc[x]:
            continue
        base = tops[(inc[x][0], x)]
        for eid in inc[x]:
            t = tops[(eid, x)]
            p1 = ring.mul(base[0], t[1])
            p2 = ring.mul(base[1], t[0])
            point[(eid, x)] = mode_values(ring, p1[0] - p2[0], p1[1] - p2[1], mode)
    del tops

    active = [True] * len(edges)
    act_inc = [set(l) for l in inc]
    queue = deque(x for x in range(len(verts)) if act_inc[x])
    queued = [bool(act_inc[x]) for x in range(len(verts))]
    removed = 0
    while queue:
        x = queue.popleft()
        queued[x] = False
        eids = list(act_inc[x])
        if not eids:
            continue
        col = _coloops_exact([point[(e, x)] for e in eids])
        for ci in col:
            eid = eids[ci]
            if not active[eid]:
                continue
            active[eid] = False
            removed += 1
            u, v, _ = edges[eid]
            for y in (u, v):
                act_inc[y].discard(eid)
                if y != x and not queued[y]:
                    queued[y] = True
                    queue.append(y)
        if col and not queued[x] and act_inc[x]:
            queued[x] = True
            queue.append(x)
    if log:
        log(f"  coloop prune: removed {removed} of {len(edges)} edges")
    return [edges[i] for i in range(len(edges)) if active[i]]


def mode_order(mode: str) -> int:
    if mode == "mixed":
        return 0
    m = re.fullmatch(r"order(\d+)", mode)
    if not m or int(m.group(1)) < 2:
        raise ValueError(f"mode must be 'mixed' or 'orderM' with M >= 2, got {mode!r}")
    return int(m.group(1))


def mode_cond_count(mode: str) -> int:
    m = mode_order(mode)
    return 4 if m == 0 else m * (m + 1) // 2


def mode_core_k(mode: str) -> int:
    """Provably exact k-core threshold: any m distinct points impose independent conditions on
    polynomials of degree <= m-1, so vertices of degree <= m can be pruned; mixed: 3 points are
    always independent on {1, x1, x2, x1*x2}."""
    m = mode_order(mode)
    return 4 if m == 0 else m + 1


def mode_values(ring, b0: int, b1: int, mode: str):
    m = mode_order(mode)
    if m == 0:
        return (1, b0, b1, ring.norm(b0, b1))
    # all monomials b0^i b1^j with i + j <= m-1, graded (matches old order2/order3 ordering)
    return tuple(b0 ** (d - j) * b1 ** j for d in range(m) for j in range(d + 1))


def build_sparse_system(ring: QuadraticRing, verts, core_edges, mode: str, eps: int, p: int):
    cond_count = mode_cond_count(mode)
    v_map = {}
    for u, v, _ in core_edges:
        if u not in v_map:
            v_map[u] = len(v_map)
        if v not in v_map:
            v_map[v] = len(v_map)

    base_top = {}
    cols = []
    for u, v, s in core_edges:
        cu, du = verts[u]
        cv, dv = verts[v]
        top_u = ((-s * cv[0], -s * cv[1]), (-s * dv[0], -s * dv[1]))
        top_v = ((s * cu[0], s * cu[1]), (s * du[0], s * du[1]))

        if u not in base_top:
            base_top[u] = top_u
        if v not in base_top:
            base_top[v] = top_v

        col = {}
        for vid, top, weight in ((u, top_u, 1), (v, top_v, eps)):
            t0 = base_top[vid]
            p1 = ring.mul(t0[0], top[1])
            p2 = ring.mul(t0[1], top[0])
            b0 = p1[0] - p2[0]
            b1 = p1[1] - p2[1]
            r0 = v_map[vid] * cond_count

            vals = mode_values(ring, b0, b1, mode)

            for offset, val in enumerate(vals):
                v_mod = (weight * val) % p
                if v_mod:
                    col[r0 + offset] = v_mod
        cols.append(col)

    n_rows = len(v_map) * cond_count
    return n_rows, cols


def eliminate_mod_p(n_rows: int, cols, p: int):
    """
    Markowitz-ordered sparse elimination over F_p.
    Pivots on the active row of minimum degree (bucket queue), choosing the
    column in that row with fewest active rows. A column -> active-rows index
    makes each elimination step touch only the rows that actually contain the
    pivot column (no full scan over all rows).
    Returns (pivot_rows, is_pivot_col) where pivot_rows is a list of
    (row, piv_col, normalized_row_dict) in elimination order.
    """
    n_cols = len(cols)
    rows = [dict() for _ in range(n_rows)]
    col_rows = [set() for _ in range(n_cols)]
    for c_idx, col in enumerate(cols):
        for r_idx, val in col.items():
            v = val % p
            if v:
                rows[r_idx][c_idx] = v
                col_rows[c_idx].add(r_idx)

    max_deg = max((len(r) for r in rows), default=0)
    buckets = [set() for _ in range(max_deg + 2)]
    row_deg = [len(r) for r in rows]
    for r_idx, d in enumerate(row_deg):
        if d > 0:
            buckets[d].add(r_idx)

    pivot_rows = []
    is_pivot_col = [False] * n_cols
    min_d = 1

    while True:
        while min_d < len(buckets) and not buckets[min_d]:
            min_d += 1
        if min_d >= len(buckets):
            break

        r = buckets[min_d].pop()
        row_deg[r] = 0
        row_dict = rows[r]
        rows[r] = {}
        if not row_dict:
            continue
        for c in row_dict:
            col_rows[c].discard(r)

        piv_c = min(row_dict, key=lambda c: len(col_rows[c]))
        inv_piv = pow(row_dict[piv_c], p - 2, p)
        norm_row = {c: (v * inv_piv) % p for c, v in row_dict.items()}
        is_pivot_col[piv_c] = True
        pivot_rows.append((r, piv_c, norm_row))
        others = [(c, pv) for c, pv in norm_row.items() if c != piv_c]

        for tr in list(col_rows[piv_c]):
            t_dict = rows[tr]
            factor = t_dict.pop(piv_c)
            buckets[row_deg[tr]].discard(tr)
            for c, pv in others:
                old = t_dict.get(c)
                if old is not None:
                    nv = (old - factor * pv) % p
                    if nv:
                        t_dict[c] = nv
                    else:
                        del t_dict[c]
                        col_rows[c].discard(tr)
                else:
                    nv = (-factor * pv) % p
                    if nv:
                        t_dict[c] = nv
                        col_rows[c].add(tr)
            new_d = len(t_dict)
            row_deg[tr] = new_d
            if new_d > 0:
                if new_d >= len(buckets):
                    buckets.extend(set() for _ in range(new_d - len(buckets) + 2))
                buckets[new_d].add(tr)
                if new_d < min_d:
                    min_d = new_d
        col_rows[piv_c].clear()

    return pivot_rows, is_pivot_col


def kernel_vector_from_free_col(n_cols: int, pivot_rows, free_col: int, p: int):
    """Back-substitute the nullspace basis vector with vec[free_col] = 1, other free cols = 0."""
    vec = [0] * n_cols
    vec[free_col] = 1
    for _, piv_c, norm_row in reversed(pivot_rows):
        acc = 0
        for c, coeff in norm_row.items():
            if c != piv_c and vec[c]:
                acc += coeff * vec[c]
        vec[piv_c] = (-acc) % p
    return vec


def sparse_nullspace_mod_p(n_rows: int, cols, p: int, find_vector: bool = False):
    n_cols = len(cols)
    if n_cols == 0:
        return 0, []
    pivot_rows, is_pivot_col = eliminate_mod_p(n_rows, cols, p)
    nullity = n_cols - len(pivot_rows)
    if not find_vector or nullity == 0:
        return nullity, []
    free_cols = [c for c in range(n_cols) if not is_pivot_col[c]]
    return nullity, kernel_vector_from_free_col(n_cols, pivot_rows, free_cols[0], p)


# ==============================================================================
# 5. Rational Reconstruction & Certificate Export
# ==============================================================================

def rational_reconstruct_crt(vec1, p1: int, vec2, p2: int):
    M = p1 * p2
    rats = []
    lcm_den = 1
    for x1, x2 in zip(vec1, vec2):
        rem, _ = crt([p1, p2], [x1, x2])
        rem = int(rem)
        if rem == 0:
            r = Rational(0)
        else:
            # Rational reconstruction via continued fractions of rem / M
            bound = math.isqrt(M // 2)
            r = None
            for conv in continued_fraction_convergents(continued_fraction_iterator(Rational(rem, M))):
                if conv.q <= bound:
                    num = (rem * int(conv.q)) % M
                    if num > M // 2:
                        num -= M
                    if abs(num) <= bound and (num * pow(int(conv.q), -1, M)) % M == rem:
                        r = Rational(num, int(conv.q))
                        break
                else:
                    break
            if r is None:
                raise ValueError("Rational reconstruction failed; increase prime modulus size.")
        rats.append(r)
        lcm_den = math.lcm(lcm_den, int(r.q))
    int_vec = [int(r * lcm_den) for r in rats]
    g = math.gcd(*[abs(x) for x in int_vec if x != 0])
    return [x // g for x in int_vec]


def export_certificate_csv(path: str, ring: QuadraticRing, verts, core_edges, int_vec):
    with open(path, "w", newline="", encoding="utf-8") as f:
        writer = csv.writer(f)
        writer.writerow(["coefficient", "a", "b", "c", "d"])
        for coeff, (u, v, s) in zip(int_vec, core_edges):
            if coeff == 0:
                continue
            cu, du = verts[u]
            cv, dv = verts[v]
            # Matrix g = [[-s*cv, -s*dv], [cu, du]] has det = +1
            a = (-s * cv[0], -s * cv[1])
            b = (-s * dv[0], -s * dv[1])
            writer.writerow([coeff, ring.fmt(a), ring.fmt(b), ring.fmt(cu), ring.fmt(du)])


# ==============================================================================
# 6. CLI Entrypoint
# ==============================================================================

def main():
    parser = argparse.ArgumentParser(description="Unimodular graph k-core pruner + sparse F_p nullspace search")
    parser.add_argument("--D", type=int, default=5, help="Squarefree D for Q(sqrt(D)) (default: 5)")
    parser.add_argument("--H-min", type=float, default=2.0, help="Starting box bound H")
    parser.add_argument("--H-max", type=float, default=12.0, help="Ending box bound H")
    parser.add_argument("--H-step", type=float, default=1.0, help="Box step size")
    parser.add_argument("--mode", default="order3",
                        help="'orderM' (M>=2: all moments of degree <= M-1, M(M+1)/2 conds) or 'mixed' (4 conds)")
    parser.add_argument("--eps", type=int, choices=[-1, 1], default=1, help="S-eigenvalue (+1 or -1)")
    parser.add_argument("--export-csv", type=str, default="", help="Export first found integer kernel vector to CSV")
    parser.add_argument("--core-k", type=int, default=0,
                        help="k-core pruning threshold. Default = provably exact threshold for the mode "
                             "(order2: 3, mixed: 4, order3: 4). A vertex of degree d can only be pruned "
                             "safely if any d distinct beta-points impose independent conditions; for "
                             "order3, 4-5 collinear points do NOT, so pruning at 6 can lose kernel vectors.")
    parser.add_argument("--coloop-prune", action="store_true",
                        help="after the k-core, iteratively delete edges whose beta-point is a coloop "
                             "of the moment matroid at a vertex (exact; subsumes the k-core)")
    args = parser.parse_args()

    P1 =2305843009213693951  # 2^61 - 1 (Mersenne prime)
    P2 = 4611686018427387847  # 62-bit prime
    cond_count = mode_cond_count(args.mode)
    ring = QuadraticRing(args.D)

    core_k_disp = args.core_k or mode_core_k(args.mode)
    print(f"Field: Q(sqrt({args.D})) | Mode: {args.mode} ({cond_count} conds/v) | eps={args.eps:+d} | core-k={core_k_disp}")
    print("-" * 82)

    H = args.H_min
    while H <= args.H_max + 1e-9:
        t0 = time.perf_counter()
        verts, edges = build_unimodular_graph_fast(ring, H)
        t_build = time.perf_counter() - t0

        t1 = time.perf_counter()
        core_k = args.core_k or mode_core_k(args.mode)
        core_edges = k_core_prune(len(verts), edges, core_k)
        if args.coloop_prune and core_edges:
            core_edges = coloop_prune(ring, verts, core_edges, args.mode)
        t_prune = time.perf_counter() - t1

        if not core_edges:
            print(f"H={H:4.1f} | |V|={len(verts):6d} | |E|={len(edges):7d} | core=      0 | nullity=0 "
                  f"(build {t_build:.2f}s, prune {t_prune:.3f}s)")
            H += args.H_step
            continue

        t2 = time.perf_counter()
        n_rows, cols1 = build_sparse_system(ring, verts, core_edges, args.mode, args.eps, P1)
        need_vec = bool(args.export_csv)
        null1, vec1 = sparse_nullspace_mod_p(n_rows, cols1, P1, find_vector=need_vec)
        t_solve = time.perf_counter() - t2

        null2 = null1
        if null1 > 0:
            _, cols2 = build_sparse_system(ring, verts, core_edges, args.mode, args.eps, P2)
            null2, vec2 = sparse_nullspace_mod_p(n_rows, cols2, P2, find_vector=need_vec)

        print(f"H={H:4.1f} | |V|={len(verts):6d} | |E|={len(edges):7d} | core={len(core_edges):7d} | "
              f"nullity={null1}/{null2} (build {t_build:.2f}s, solve {t_solve:.2f}s)")

        if null1 > 0 and null1 == null2 and args.export_csv:
            int_vec = rational_reconstruct_crt(vec1, P1, vec2, P2)
            export_certificate_csv(args.export_csv, ring, verts, core_edges, int_vec)
            print(f"  -> Exported exact integer kernel certificate to {args.export_csv}")
            break

        H += args.H_step


if __name__ == "__main__":
    main()
