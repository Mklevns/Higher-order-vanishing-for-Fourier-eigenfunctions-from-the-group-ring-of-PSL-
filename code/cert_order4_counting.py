#!/usr/bin/env python3
"""
cert_order4_counting.py
=======================
Contributed by Gemini Neon (a Google Gemini AI model). Proves Theorem D of the paper (the fourth-order
conjecture of version 1.1 is false); independently re-checked by
verify_counting_cert.py.

Standalone, zero-dependency Python 3 generator and independent verifier for
fourth-order (m = 4) counting disproof certificates of Conjecture 1.1 over
K = Q(sqrt(5)), O = Z[phi], Gamma = PSL_2(Z[phi]).

Theorem (Rank-Nullity Counting Disproof):
  For any finite subgraph (V, E) of the unimodular graph G(H), S acts freely
  on PSL_2(Z[phi]), so each undirected edge e = {u, v} in E gives one free
  unknown w_e in X = (1 + eps*S) sum_{e in E} w_e g_e, while Lemma 2.1
  imposes at most C(m+1, 2) = 10 linear equations per vertex v in V. Hence:
      dim_Q(I(N)^4 R cap (1 + eps*S) R cap span(E)) >= |E| - 10|V|.

  More sharply, decomposing (V, E) under the abelian order-8 symmetry group
  A = <sigma, theta, R_S> ~= (Z/2)^3 (Galois conjugation sigma: phi -> 1-phi,
  conjugation theta(g) = J g J with J = diag(-1, 1), and right multiplication
  R_S(g) = g S), each character chi in A^hat gives an independent lower bound:
      dim_Q(V_sol^{chi}) >= E_chi(eps) - R_chi.

Verified benchmarks (t = 100, 11-core of G_{<=t} cap G(H)):
  - H = 83: V = 52,840, E = 527,229 -> E_{chi=1} - R_{chi=1} = +7  (eps = -1)
  - H = 85: V = 56,948, E = 569,265 -> E_{chi=0} - R_{chi=0} = +99 (eps = +1),
                                       E_{chi=1} - R_{chi=1} = +132 (eps = -1)
  - H = 86: V = 62,880, E = 629,413 -> raw |E| - 10|V| = +613 (both eps = +-1)

Usage:
  # Generate and export H = 83, 85 and 86 (default) counting certificates (JSON + CSV.gz)
  python3 cert_order4_counting.py --export-dir ../certificates/order4/

  # Generate a custom (H, t) certificate
  python3 cert_order4_counting.py --H 86 --t 100 --export-dir ../certificates/order4/

  # Independently verify an exported edge-list CSV/CSV.gz from scratch
  python3 cert_order4_counting.py --verify ../certificates/order4/cert_D5_H86_order4_counting_edges.csv.gz --H 86
"""
if not __debug__:
    raise SystemExit("Run without -O: this script's checks are assert statements.")

import argparse
import csv
import gzip
import json
import math
import os
import time
from collections import defaultdict, deque

PHI = (1.0 + math.sqrt(5.0)) / 2.0
PSI = (1.0 - math.sqrt(5.0)) / 2.0
SQRT5 = math.sqrt(5.0)
LOG_PHI = math.log(PHI)

# ---------------------------------------------------------------------------
# Exact arithmetic in O = Z[phi], represented as (a, b) for a + b*phi
# ---------------------------------------------------------------------------

def z_add(x, y):
    return (x[0] + y[0], x[1] + y[1])

def z_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])

def z_neg(x):
    return (-x[0], -x[1])

def z_mul(x, y):
    a, b = x
    c, d = y
    bd = b * d
    return (a * c + bd, a * d + b * c + bd)

def z_norm(x):
    a, b = x
    return a * a + a * b - b * b

def z_sigma(x):
    # Galois conjugation: phi -> 1 - phi
    return (x[0] + x[1], -x[1])

def sig1(x):
    return x[0] + x[1] * PHI

def sig2(x):
    return x[0] + x[1] * PSI

def in_box_exact(x, H):
    """Exact integer test for |sigma_1(x)| <= H and |sigma_2(x)| <= H."""
    a, b = x
    lhs = 2 * H - abs(2 * a + b)
    if lhs < 0:
        return False
    return 5 * b * b <= lhs * lhs

def canon_row(c, d):
    """Canonical representative of the primitive row +-(c, d)."""
    if c > (0, 0) or (c == (0, 0) and d > (0, 0)):
        return (c, d)
    return (z_neg(c), z_neg(d))

def row_height_inf(v):
    c, d = v
    return max(abs(sig1(c)), abs(sig1(d))) * max(abs(sig2(c)), abs(sig2(d)))

# Precompute powers phi^k for k in [-45, 45]
PHI_POW = {0: (1, 0)}
for _k in range(1, 46):
    PHI_POW[_k] = z_mul(PHI_POW[_k - 1], (0, 1))
for _k in range(-1, -46, -1):
    PHI_POW[_k] = z_mul(PHI_POW[_k + 1], (-1, 1))

def unit_normalize(v):
    """Scale v = (c, d) by phi^k so 1 <= n1/n2 < phi^2. Returns (v_canon, k)."""
    c, d = v
    n1 = max(abs(sig1(c)), abs(sig1(d)))
    n2 = max(abs(sig2(c)), abs(sig2(d)))
    k = int(math.floor(-math.log(n1 / n2) / (2.0 * LOG_PHI) + 1e-12))
    while True:
        eta = PHI_POW[k]
        nc = z_mul(eta, c)
        nd = z_mul(eta, d)
        nn1 = max(abs(sig1(nc)), abs(sig1(nd)))
        nn2 = max(abs(sig2(nc)), abs(sig2(nd)))
        ratio = nn1 / nn2
        if ratio < 1.0 - 1e-12:
            k += 1
        elif ratio >= PHI * PHI - 1e-12:
            k -= 1
        else:
            return canon_row(nc, nd), k

def ext_gcd_zphi(c, d):
    """Return (a0, b0) with a0*d - b0*c = 1 if (c, d) is primitive, else None."""
    def divmod_z(x, y):
        ny = z_norm(y)
        cy = (y[0] + y[1], -y[1])
        num = z_mul(x, cy)
        q0 = int(round(num[0] / ny))
        q1 = int(round(num[1] / ny))
        best_q = (q0, q1)
        best_nr = abs(z_norm(z_sub(x, z_mul(best_q, y))))
        for da in (-1, 0, 1):
            for db in (-1, 0, 1):
                qq = (q0 + da, q1 + db)
                nr = abs(z_norm(z_sub(x, z_mul(qq, y))))
                if nr < best_nr:
                    best_nr = nr
                    best_q = qq
        return best_q, z_sub(x, z_mul(best_q, y))

    r0, s0, t0 = c, (1, 0), (0, 0)
    r1, s1, t1 = d, (0, 0), (1, 0)
    while r1 != (0, 0):
        q, rem = divmod_z(r0, r1)
        r0, r1 = r1, rem
        s0, s1 = s1, z_sub(s0, z_mul(q, s1))
        t0, t1 = t1, z_sub(t0, z_mul(q, t1))
    nr = z_norm(r0)
    if abs(nr) != 1:
        return None
    inv_r0 = ((r0[0] + r0[1]) // nr, (-r0[1]) // nr)
    a0 = z_mul(t0, inv_r0)
    b0 = z_neg(z_mul(s0, inv_r0))
    return a0, b0

# ---------------------------------------------------------------------------
# Order-8 abelian symmetry group A = <sigma, theta, R_S> ~= (Z/2)^3
# ---------------------------------------------------------------------------

CHAR_LABELS = [
    "chi0 (+,+,+) [sigma-even, theta-even, R_S-even]",
    "chi1 (-,+,+) [sigma-odd,  theta-even, R_S-even]",
    "chi2 (+,-,+) [sigma-even, theta-odd,  R_S-even]",
    "chi3 (-,-,+) [sigma-odd,  theta-odd,  R_S-even]",
    "chi4 (+,+,-) [sigma-even, theta-even, R_S-odd ]",
    "chi5 (-,+,-) [sigma-odd,  theta-even, R_S-odd ]",
    "chi6 (+,-,-) [sigma-even, theta-odd,  R_S-odd ]",
    "chi7 (-,-,-) [sigma-odd,  theta-odd,  R_S-odd ]",
]

def apply_tau_mat(g, mask):
    """Apply tau in A = <sigma, theta, R_S> (bit 0: sigma, bit 1: theta, bit 2: R_S)."""
    a, b, c, d = g
    if mask & 1:
        a, b, c, d = z_sigma(a), z_sigma(b), z_sigma(c), z_sigma(d)
    if mask & 2:
        b, c = z_neg(b), z_neg(c)
    if mask & 4:
        a, b, c, d = b, z_neg(a), d, z_neg(c)
    return (a, b, c, d)

def apply_tau_row(v, mask):
    c, d = v
    if mask & 1:
        c, d = z_sigma(c), z_sigma(d)
    if mask & 2:
        c = z_neg(c)
    if mask & 4:
        c, d = d, z_neg(c)
    return canon_row(c, d)

def mat_rel(g1, g2):
    """Return +1 if g1 == +-g2, -1 if g1 == +-S*g2, else 0."""
    a1, b1, c1, d1 = g1
    a2, b2, c2, d2 = g2
    if g1 == g2 or g1 == (z_neg(a2), z_neg(b2), z_neg(c2), z_neg(d2)):
        return 1
    sg2 = (z_neg(c2), z_neg(d2), a2, b2)
    if g1 == sg2 or g1 == (c2, d2, z_neg(a2), z_neg(b2)):
        return -1
    return 0

def trace_on_poly10(mask):
    """Exact trace of tau in A on C[N]/I(N)^4 (degree <= 3 polynomials in (p, q))."""
    e1, e2 = (1, -1) if (mask & 1) else (1, 1)
    if mask & 2:
        e1, e2 = -e1, -e2
    tr = 0
    for deg in range(4):
        for a in range(deg + 1):
            b = deg - a
            tr += (e1 ** a) * (e2 ** b)
    return tr

def chi_val(chi, mask):
    return -1 if (bin(chi & mask).count("1") & 1) else 1

# ---------------------------------------------------------------------------
# Graph construction: k-core of G_{<= t} cap G(H)
# ---------------------------------------------------------------------------

def build_quotient_orbits(t):
    """Enumerate all O^*-orbits with h(v) <= t and all edges in G_{<= t}."""
    H1 = PHI * math.sqrt(t) + 0.01
    H2 = math.sqrt(t) + 0.01
    b_max = int(math.ceil((H1 + H2) / SQRT5)) + 1
    elems = []
    for b in range(-b_max, b_max + 1):
        lo = max(-H1 - b * PHI, -H2 - b * PSI)
        hi = min(H1 - b * PHI, H2 - b * PSI)
        for a in range(int(math.ceil(lo - 1e-9)), int(math.floor(hi + 1e-9)) + 1):
            if abs(a + b * PHI) <= H1 and abs(a + b * PSI) <= H2:
                elems.append((a, b))

    orbits_set = set()
    ref_ab = {}
    for c in elems:
        for d in elems:
            if c == (0, 0) and d == (0, 0):
                continue
            vc = canon_row(c, d)
            if row_height_inf(vc) > t + 1e-9:
                continue
            vn, _ = unit_normalize(vc)
            if vn in orbits_set:
                continue
            ab = ext_gcd_zphi(vn[0], vn[1])
            if ab is not None:
                orbits_set.add(vn)
                ref_ab[vn] = ab

    orbits = sorted(orbits_set)
    orb_idx = {v: i for i, v in enumerate(orbits)}
    orb_n1 = [max(abs(sig1(v[0])), abs(sig1(v[1]))) for v in orbits]
    orb_n2 = [max(abs(sig2(v[0])), abs(sig2(v[1]))) for v in orbits]
    orb_edges = [[] for _ in range(len(orbits))]

    t_search = 2.0 * t
    for i, v in enumerate(orbits):
        c, d = v
        a0, b0 = ref_ab[v]
        c1, d1 = sig1(c), sig1(d)
        c2, d2 = sig2(c), sig2(d)
        a01, b01 = sig1(a0), sig1(b0)
        a02, b02 = sig2(a0), sig2(b0)
        r1 = c1 * c1 + d1 * d1
        r2 = c2 * c2 + d2 * d2
        b1s = -(a01 * c1 + b01 * d1) / r1
        b2s = -(a02 * c2 + b02 * d2) / r2
        h2v = math.sqrt(r1 * r2)
        lam = t_search / h2v
        max_x1 = t_search * math.sqrt(r2 / r1)
        max_x2 = t_search * math.sqrt(r1 / r2)
        q_lo = int(math.floor((b1s - b2s - (max_x1 + max_x2)) / SQRT5)) - 2
        q_hi = int(math.ceil((b1s - b2s + (max_x1 + max_x2)) / SQRT5)) + 2
        rad = int(math.ceil(math.sqrt(max(lam, 1.0)))) + 2

        seen = set()
        for q in range(q_lo, q_hi + 1):
            p1 = int(round(b1s - q * PHI))
            p2 = int(round(b2s - q * PSI))
            cands = set(range(p1 - rad, p1 + rad + 1)) | set(range(p2 - rad, p2 + rad + 1))
            for p in cands:
                s1b = p + q * PHI
                s2b = p + q * PSI
                hu = (max(abs(a01 + s1b * c1), abs(b01 + s1b * d1)) *
                      max(abs(a02 + s2b * c2), abs(b02 + s2b * d2)))
                if hu <= t + 1e-10:
                    beta = (p, q)
                    uraw = canon_row(z_add(a0, z_mul(beta, c)), z_add(b0, z_mul(beta, d)))
                    ucanon, k_u = unit_normalize(uraw)
                    j = orb_idx.get(ucanon)
                    if j is not None and (j, k_u) not in seen:
                        seen.add((j, k_u))
                        orb_edges[i].append((j, k_u))

    return orbits, orb_n1, orb_n2, orb_edges

def extract_kcore_matrices(orbits, orb_n1, orb_n2, orb_edges, H, kcore=11):
    """Materialize the explicit canonical vertices and det-1 matrices of the k-core of G_{<=t} cap G(H)."""
    N_orb = len(orbits)
    k_lo = [0] * N_orb
    k_hi = [0] * N_orb
    v_offset = [0] * (N_orb + 1)

    for i in range(N_orb):
        lo = int(math.ceil(math.log(orb_n2[i] / H) / LOG_PHI - 1e-12)) - 1
        hi = int(math.floor(math.log(H / orb_n1[i]) / LOG_PHI + 1e-12)) + 1
        c, d = orbits[i]
        while lo <= hi:
            eta = PHI_POW[lo]
            if in_box_exact(z_mul(eta, c), H) and in_box_exact(z_mul(eta, d), H):
                break
            lo += 1
        while hi >= lo:
            eta = PHI_POW[hi]
            if in_box_exact(z_mul(eta, c), H) and in_box_exact(z_mul(eta, d), H):
                break
            hi -= 1
        k_lo[i] = lo
        k_hi[i] = hi
        v_offset[i + 1] = v_offset[i] + max(0, hi - lo + 1)

    V = v_offset[N_orb]
    adj = [[] for _ in range(V)]
    for i in range(N_orb):
        lo, hi = k_lo[i], k_hi[i]
        base_u = v_offset[i]
        for k in range(lo, hi + 1):
            u = base_u + (k - lo)
            for j, k_u in orb_edges[i]:
                kn = -(k + k_u)
                if k_lo[j] <= kn <= k_hi[j]:
                    v = v_offset[j] + (kn - k_lo[j])
                    if v != u:
                        adj[u].append(v)

    # Peel to k-core
    deg = [len(adj[u]) for u in range(V)]
    alive = [True] * V
    q = deque(u for u in range(V) if deg[u] < kcore)
    for u in q:
        alive[u] = False
    while q:
        u = q.popleft()
        for v in adj[u]:
            if alive[v]:
                deg[v] -= 1
                if deg[v] < kcore:
                    alive[v] = False
                    q.append(v)

    # Materialize explicit canonical rows for surviving vertices
    v_row = {}
    for i in range(N_orb):
        lo, hi = k_lo[i], k_hi[i]
        base_u = v_offset[i]
        c, d = orbits[i]
        for k in range(lo, hi + 1):
            u = base_u + (k - lo)
            if alive[u]:
                eta = PHI_POW[k]
                v_row[u] = canon_row(z_mul(eta, c), z_mul(eta, d))

    # Materialize explicit det=1 matrices (a, b, c, d) for each undirected edge {u, v}
    matrices = []
    for u, ru in v_row.items():
        for v in adj[u]:
            if alive[v] and u < v:
                rv = v_row[v]
                det = z_sub(z_mul(ru[0], rv[1]), z_mul(ru[1], rv[0]))
                if det == (1, 0):
                    g = (ru[0], ru[1], rv[0], rv[1])
                elif det == (-1, 0):
                    g = (z_neg(ru[0]), z_neg(ru[1]), rv[0], rv[1])
                else:
                    raise ValueError(f"Non-unimodular edge det={det}")
                matrices.append(g)

    return list(v_row.values()), matrices

# ---------------------------------------------------------------------------
# Independent verifier (takes ONLY a list of matrices (a, b, c, d) and H)
# ---------------------------------------------------------------------------

def verify_matrices_and_count(matrices, H):
    """
    Independently verify from scratch:
      1. Every matrix has exact determinant a*d - b*c == 1 in Z[phi].
      2. Every entry satisfies |sigma_1(x)| <= H and |sigma_2(x)| <= H exactly.
      3. All undirected edges {u, v} (modulo {+-I, +-S}) are pairwise distinct.
      4. Compute exact raw counting bound |E| - 10|V|.
      5. Compute exact 8-character isotypic counting bounds E_chi(eps) - R_chi
         for all chi in (Z/2)^3 and eps in {+1, -1}, verifying sum_chi R_chi = 10|V|
         and sum_chi E_chi = |E|.
    """
    vertices = set()
    edge_keys = set()
    canon_mats = []

    for g in matrices:
        a, b, c, d = g
        # 1. Exact determinant check
        if z_sub(z_mul(a, d), z_mul(b, c)) != (1, 0):
            raise AssertionError(f"Matrix {g} does not have determinant 1!")
        # 2. Exact H-box check
        for entry in (a, b, c, d):
            if not in_box_exact(entry, H):
                raise AssertionError(f"Entry {entry} of {g} lies outside H={H} box!")
        # 3. Distinct undirected edge check
        u = canon_row(a, b)
        v = canon_row(c, d)
        if u == v:
            raise AssertionError(f"Self-loop matrix {g}!")
        ek = (u, v) if u < v else (v, u)
        if ek in edge_keys:
            raise AssertionError(f"Duplicate undirected edge {ek}!")
        edge_keys.add(ek)
        vertices.add(u)
        vertices.add(v)
        canon_mats.append(g)

    nV = len(vertices)
    nE = len(canon_mats)

    # Verify A-invariance of V and E and compute character traces
    tr_R = [0] * 8
    for v in vertices:
        for mask in range(8):
            tv = apply_tau_row(v, mask)
            if tv not in vertices:
                raise AssertionError(f"Vertex set is not A-invariant: tau_{mask}({v})={tv} missing!")
            if tv == v:
                tr_R[mask] += trace_on_poly10(mask)

    tr_Ep = [0] * 8
    tr_Em = [0] * 8
    for g in canon_mats:
        for mask in range(8):
            tg = apply_tau_mat(g, mask)
            tu = canon_row(tg[0], tg[1])
            tv = canon_row(tg[2], tg[3])
            tek = (tu, tv) if tu < tv else (tv, tu)
            if tek not in edge_keys:
                raise AssertionError(f"Edge set is not A-invariant: tau_{mask}({g}) missing!")
            rel = mat_rel(tg, g)
            if rel == 1:
                tr_Ep[mask] += 1
                tr_Em[mask] += 1
            elif rel == -1:
                tr_Ep[mask] += 1
                tr_Em[mask] -= 1

    isotypic = []
    sum_R = sum_Ep = sum_Em = 0
    for chi in range(8):
        r_c = sum(chi_val(chi, m) * tr_R[m] for m in range(8))
        ep_c = sum(chi_val(chi, m) * tr_Ep[m] for m in range(8))
        em_c = sum(chi_val(chi, m) * tr_Em[m] for m in range(8))
        assert r_c % 8 == 0 and ep_c % 8 == 0 and em_c % 8 == 0
        r_c //= 8
        ep_c //= 8
        em_c //= 8
        sum_R += r_c
        sum_Ep += ep_c
        sum_Em += em_c
        isotypic.append({
            "chi": chi,
            "label": CHAR_LABELS[chi],
            "R_chi": r_c,
            "E_chi_eps_plus": ep_c,
            "E_chi_eps_minus": em_c,
            "nullity_lb_eps_plus": ep_c - r_c,
            "nullity_lb_eps_minus": em_c - r_c,
        })

    assert sum_R == 10 * nV, f"Character orthogonality failed: {sum_R} != {10 * nV}"
    assert sum_Ep == nE and sum_Em == nE, f"Edge orthogonality failed: {sum_Ep}, {sum_Em} != {nE}"

    best_plus = max(isotypic, key=lambda x: x["nullity_lb_eps_plus"])
    best_minus = max(isotypic, key=lambda x: x["nullity_lb_eps_minus"])

    return {
        "field": "Q(sqrt(5))",
        "order_m": 4,
        "H": H,
        "num_vertices": nV,
        "num_edges": nE,
        "raw_equations_upper_bound": 10 * nV,
        "raw_nullity_lower_bound": nE - 10 * nV,
        "best_isotypic_eps_plus": {
            "chi": best_plus["chi"],
            "label": best_plus["label"],
            "E_chi": best_plus["E_chi_eps_plus"],
            "R_chi": best_plus["R_chi"],
            "nullity_lower_bound": best_plus["nullity_lb_eps_plus"],
        },
        "best_isotypic_eps_minus": {
            "chi": best_minus["chi"],
            "label": best_minus["label"],
            "E_chi": best_minus["E_chi_eps_minus"],
            "R_chi": best_minus["R_chi"],
            "nullity_lower_bound": best_minus["nullity_lb_eps_minus"],
        },
        "isotypic_table": isotypic,
    }

# ---------------------------------------------------------------------------
# Export / Load helpers
# ---------------------------------------------------------------------------

def export_certificate(matrices, summary, export_dir, tag, write_edges=True):
    os.makedirs(export_dir, exist_ok=True)
    json_path = os.path.join(export_dir, f"{tag}.json")
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
    print(f"  Wrote summary JSON: {json_path}")

    if write_edges:
        csv_path = os.path.join(export_dir, f"{tag}_edges.csv.gz")
        with gzip.open(csv_path, "wt", encoding="utf-8", newline="") as f:
            w = csv.writer(f)
            w.writerow(["a0", "a1", "b0", "b1", "c0", "c1", "d0", "d1"])
            for (a, b, c, d) in matrices:
                w.writerow([a[0], a[1], b[0], b[1], c[0], c[1], d[0], d[1]])
        print(f"  Wrote edge list:    {csv_path} ({len(matrices):,} matrices)")
        return json_path, csv_path
    return json_path, None

def load_matrices_csv(path):
    opener = gzip.open if path.endswith(".gz") else open
    matrices = []
    with opener(path, "rt", encoding="utf-8") as f:
        reader = csv.reader(f)
        header = next(reader)
        if header != ["a0", "a1", "b0", "b1", "c0", "c1", "d0", "d1"]:
            raise ValueError(f"Unexpected CSV header: {header}")
        for row in reader:
            vals = [int(x) for x in row]
            matrices.append(((vals[0], vals[1]), (vals[2], vals[3]),
                             (vals[4], vals[5]), (vals[6], vals[7])))
    return matrices

def print_summary(s):
    print(f"\n=== Counting Certificate: Q(sqrt(5)), m = 4, H = {s['H']} ===")
    print(f"  Vertices |V| = {s['num_vertices']:,},  Edges |E| = {s['num_edges']:,}")
    print(f"  Raw bound |E| - 10|V| = {s['raw_nullity_lower_bound']:+,}")
    bp = s["best_isotypic_eps_plus"]
    bm = s["best_isotypic_eps_minus"]
    print(f"  Best eps=+1 ({bp['label'].split()[0]}): E_chi={bp['E_chi']:,}, R_chi={bp['R_chi']:,} -> nullity >= {bp['nullity_lower_bound']:+,}")
    print(f"  Best eps=-1 ({bm['label'].split()[0]}): E_chi={bm['E_chi']:,}, R_chi={bm['R_chi']:,} -> nullity >= {bm['nullity_lower_bound']:+,}")
    if s["raw_nullity_lower_bound"] > 0:
        print(f"  STATUS: PROVED NONZERO for BOTH eps = +1 and eps = -1 (raw counting)!")
    elif bp["nullity_lower_bound"] > 0 and bm["nullity_lower_bound"] > 0:
        print(f"  STATUS: PROVED NONZERO for BOTH eps = +1 and eps = -1 (isotypic counting)!")
    elif bm["nullity_lower_bound"] > 0:
        print(f"  STATUS: PROVED NONZERO for eps = -1 (isotypic counting in chi={bm['chi']})!")
    elif bp["nullity_lower_bound"] > 0:
        print(f"  STATUS: PROVED NONZERO for eps = +1 (isotypic counting in chi={bp['chi']})!")
    else:
        print(f"  STATUS: Counting bound non-positive (does not prove existence by counting alone).")

def main():
    parser = argparse.ArgumentParser(
        description="Generate and independently verify the H = 83, 85, 86 fourth-order counting certificates."
    )
    parser.add_argument("--H", type=int, nargs="+", default=[83, 85, 86],
                        help="Box height(s) H to generate (default: 83 85 86)")
    parser.add_argument("--t", type=float, default=100.0,
                        help="Product-height cutoff t for G_{<=t} cap G(H) (default: 100.0)")
    parser.add_argument("--kcore", type=int, default=11,
                        help="Core degree threshold (default: 11)")
    parser.add_argument("--export-dir", type=str, default=None,
                        help="Directory to export JSON summary and gzipped CSV edge certificates")
    parser.add_argument("--no-edges", action="store_true",
                        help="Skip writing the gzipped edge-list CSV (write JSON summary only)")
    parser.add_argument("--verify", type=str, default=None,
                        help="Independently verify an existing exported CSV / CSV.gz edge list")
    args = parser.parse_args()

    if args.verify:
        if len(args.H) != 1:
            raise SystemExit("When using --verify, pass a single --H value (e.g. --H 86).")
        t0 = time.time()
        print(f"Loading matrices from {args.verify}...")
        mats = load_matrices_csv(args.verify)
        print(f"Verifying {len(mats):,} matrices from scratch against H = {args.H[0]}...")
        summary = verify_matrices_and_count(mats, args.H[0])
        print_summary(summary)
        print(f"  Independent verification PASSED in {time.time() - t0:.2f}s.")
        return

    t0 = time.time()
    print(f"Building O^*-quotient orbits for G_{{<= {args.t}}}...")
    orbits, orb_n1, orb_n2, orb_edges = build_quotient_orbits(args.t)
    print(f"  Built {len(orbits):,} vertex orbits in {time.time() - t0:.2f}s.")

    for H in args.H:
        t1 = time.time()
        _, mats = extract_kcore_matrices(orbits, orb_n1, orb_n2, orb_edges, H, kcore=args.kcore)
        summary = verify_matrices_and_count(mats, H)
        summary["t_cutoff"] = args.t
        summary["kcore"] = args.kcore
        print_summary(summary)
        print(f"  Constructed & independently verified in {time.time() - t1:.2f}s.")
        if args.export_dir:
            tag = f"cert_D5_H{H}_order4_counting"
            export_certificate(mats, summary, args.export_dir, tag, write_edges=not args.no_edges)

if __name__ == "__main__":
    main()