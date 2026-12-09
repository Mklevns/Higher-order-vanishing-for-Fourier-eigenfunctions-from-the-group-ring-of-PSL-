#!/usr/bin/env python3
"""
Extract an exact, minimal-support (circuit) kernel certificate
    X = sum_g w_g (g + eps*S*g)  in  J_m  ∩  (1 + eps S) R
from the unimodular-graph system, then write it to CSV.

Pipeline:
  1. Build the system on the k-core, eliminate mod p, sample kernel basis
     vectors from many free columns and keep the sparsest.
  2. Sparsify: restrict to the support; while the restricted nullity k > 1,
     row-reduce the k basis vectors and keep the sparsest RREF row (it has
     zeros at k-1 support positions); repeat. Ends at a circuit (nullity 1,
     full support), so the vector is unique up to scale.
  3. Exact lift: normalize one coordinate to 1, compute mod many 61-bit primes,
     CRT + rational reconstruction, clear denominators, and verify M*v == 0
     over Z with exact integer entries. More primes are added until it verifies.

Use verify_cert.py for an independent check from the definitions.
"""

import argparse
import csv
import math
import random
import time

from sympy import prevprime

import unimodular_kernel_search as u

BIG = 1 << 200  # build_sparse_system reduces mod p; with p huge we recover exact signed ints


def integer_system(ring, verts, edges, mode, eps):
    n_rows, cols = u.build_sparse_system(ring, verts, edges, mode, eps, BIG)
    half = BIG // 2
    return n_rows, [{r: (v - BIG if v > half else v) for r, v in col.items()} for col in cols]


def restrict(cols, idx):
    return [cols[i] for i in idx]


def kernel_basis_mod_p(n_rows, cols, p):
    piv, is_piv = u.eliminate_mod_p(n_rows, cols, p)
    free = [c for c in range(len(cols)) if not is_piv[c]]
    return piv, free


def support(vec):
    return [i for i, x in enumerate(vec) if x]


def rref_sparsest(vectors, p):
    """Row-reduce a list of vectors mod p; return the sparsest nonzero RREF row."""
    rows = [list(v) for v in vectors]
    n = len(rows[0])
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], p - 2, p)
        rows[r] = [(x * inv) % p for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [(a - f * b) % p for a, b in zip(rows[i], rows[r])]
        r += 1
        if r == len(rows):
            break
    nz = [row for row in rows if any(row)]
    return min(nz, key=lambda row: sum(1 for x in row if x))


def sparsify_to_circuit(n_rows, cols, idx, p, log):
    """idx: column indices (into cols) of a kernel vector's support. Returns circuit idx."""
    while True:
        sub = restrict(cols, idx)
        piv, free = kernel_basis_mod_p(n_rows, sub, p)
        k = len(free)
        if k == 0:
            raise RuntimeError("support lost its kernel vector (should not happen)")
        if k == 1:
            vec = u.kernel_vector_from_free_col(len(sub), piv, free[0], p)
            s = support(vec)
            if len(s) == len(idx):
                return idx
            idx = [idx[i] for i in s]
            continue
        # cap the number of basis vectors used per round to keep RREF cheap
        use = free if k <= 64 else random.sample(free, 64)
        vecs = [u.kernel_vector_from_free_col(len(sub), piv, f, p) for f in use]
        best = rref_sparsest(vecs, p)
        new_idx = [idx[i] for i in support(best)]
        log(f"    restricted nullity {k:4d}: support {len(idx)} -> {len(new_idx)}")
        idx = new_idx


def rat_recon(a, M):
    """Find n/d ≡ a (mod M) with |n|, d <= sqrt(M/2); None if none."""
    bound = math.isqrt(M // 2)
    r0, r1 = M, a % M
    s0, s1 = 0, 1
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        s0, s1 = s1, s0 - q * s1
    if s1 == 0 or abs(s1) > bound:
        return None
    if s1 < 0:
        r1, s1 = -r1, -s1
    if math.gcd(r1, s1) != 1:
        return None
    return r1, s1


def exact_circuit_vector(n_rows, icols, log):
    """icols: integer columns of a circuit (nullity 1 over F_p for generic p). Return integer vector."""
    n = len(icols)
    p = (1 << 61) - 1
    residues, M = None, 1
    j0 = None
    primes_used = 0
    while True:
        p = prevprime(p)
        piv, free = kernel_basis_mod_p(n_rows, icols, p)
        if len(free) != 1:
            log(f"    prime {p}: nullity {len(free)} (unlucky prime), skipping")
            continue
        vec = u.kernel_vector_from_free_col(n, piv, free[0], p)
        if j0 is None:
            j0 = next(i for i, x in enumerate(vec) if x)
        if vec[j0] == 0:
            continue
        inv = pow(vec[j0], p - 2, p)
        vec = [(x * inv) % p for x in vec]
        if residues is None:
            residues, M = vec, p
        else:
            # CRT combine
            m_inv = pow(M, -1, p)
            residues = [r + M * (((x - r) * m_inv) % p) for r, x in zip(residues, vec)]
            M *= p
        primes_used += 1
        rats = [rat_recon(r, M) for r in residues]
        if any(x is None for x in rats):
            continue
        den = 1
        for _, d in rats:
            den = den * d // math.gcd(den, d)
        iv = [nn * (den // d) for nn, d in rats]
        g = 0
        for x in iv:
            g = math.gcd(g, x)
        iv = [x // g for x in iv]
        # exact verification over Z
        res = [0] * n_rows
        for x, col in zip(iv, icols):
            for r, val in col.items():
                res[r] += x * val
        if all(r == 0 for r in res) and all(iv):
            log(f"    exact vector verified over Z after {primes_used} prime(s); max |coeff| = {max(abs(x) for x in iv)}")
            return iv


def write_csv(path, ring, verts, edges, iv, D, H, mode, eps):
    with open(path, "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow([f"# X = sum coefficient * (g + eps*S*g), eps={eps:+d}, D={D}, H={H}, mode={mode}, "
                    f"O_K basis (1, omega) with omega = {'(1+sqrt(D))/2' if ring.half_int else 'sqrt(D)'}"])
        w.writerow(["coefficient", "a0", "a1", "b0", "b1", "c0", "c1", "d0", "d1", "a", "b", "c", "d"])
        for coeff, (uu, vv, s) in zip(iv, edges):
            cu, du = verts[uu]
            cv, dv = verts[vv]
            a = (-s * cv[0], -s * cv[1])
            b = (-s * dv[0], -s * dv[1])
            w.writerow([coeff, *a, *b, *cu, *du, ring.fmt(a), ring.fmt(b), ring.fmt(cu), ring.fmt(du)])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--D", type=int, default=5)
    ap.add_argument("--H", type=float, default=12.0)
    ap.add_argument("--mode", default="order3")
    ap.add_argument("--eps", type=int, choices=[-1, 1], default=1)
    ap.add_argument("--core-k", type=int, default=0)
    ap.add_argument("--samples", type=int, default=60, help="free columns to sample for a sparse start")
    ap.add_argument("--restarts", type=int, default=3, help="independent sparsify runs; keep smallest circuit")
    ap.add_argument("--union", type=int, default=1,
                    help="start each restart from the union of this many sampled supports (>1 enables cancellation)")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--out", type=str, required=True)
    args = ap.parse_args()
    random.seed(args.seed)
    log = lambda s: print(s, flush=True)

    ring = u.QuadraticRing(args.D)
    t0 = time.perf_counter()
    verts, edges = u.build_unimodular_graph_fast(ring, args.H)
    k = args.core_k or u.mode_core_k(args.mode)
    core = u.k_core_prune(len(verts), edges, k)
    n_rows, icols = integer_system(ring, verts, core, args.mode, args.eps)
    log(f"D={args.D} H={args.H} {args.mode} eps={args.eps:+d}: core {len(core)} edges, {n_rows} rows "
        f"({time.perf_counter()-t0:.1f}s)")

    p = (1 << 61) - 1
    t0 = time.perf_counter()
    piv, free = kernel_basis_mod_p(n_rows, icols, p)
    log(f"  nullity mod p = {len(free)} ({time.perf_counter()-t0:.1f}s)")
    if not free:
        log("  no kernel")
        return

    t0 = time.perf_counter()
    cands = []
    for f in random.sample(free, min(args.samples, len(free))):
        vec = u.kernel_vector_from_free_col(len(icols), piv, f, p)
        cands.append(support(vec))
    cands.sort(key=len)
    log(f"  sampled {len(cands)} basis vectors: support sizes min {len(cands[0])}, "
        f"median {len(cands[len(cands)//2])} ({time.perf_counter()-t0:.1f}s)")

    starts = cands[: args.restarts]
    if args.union > 1:
        # union of several basis-vector supports: differences can cancel a shared bulk component
        starts = []
        for run in range(args.restarts):
            pick = random.sample(cands, min(args.union, len(cands)))
            starts.append(sorted(set().union(*map(set, pick))))
    best = None
    for run, start in enumerate(starts):
        log(f"  restart {run}: start support {len(start)}")
        circ = sparsify_to_circuit(n_rows, icols, start, p, log)
        log(f"  restart {run}: circuit of size {len(circ)}")
        if best is None or len(circ) < len(best):
            best = circ

    sub_edges = [core[i] for i in best]
    # rebuild the system on the circuit's edges alone (rows = only the vertices it touches)
    n_rows_c, icols_c = integer_system(ring, verts, sub_edges, args.mode, args.eps)
    iv = exact_circuit_vector(n_rows_c, icols_c, log)
    vs = {x for e in sub_edges for x in e[:2]}
    log(f"  certificate: {len(iv)} edges, {len(vs)} vertices, {n_rows_c} conditions, "
        f"coeffs in [{min(iv)}, {max(iv)}]")
    write_csv(args.out, ring, verts, sub_edges, iv, args.D, args.H, args.mode, args.eps)
    log(f"  -> {args.out}")


if __name__ == "__main__":
    main()
