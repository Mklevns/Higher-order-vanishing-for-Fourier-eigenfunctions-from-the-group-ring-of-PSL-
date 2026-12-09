#!/usr/bin/env python3
"""
Trace the exact coloop-pruning cascade in synchronous rounds and classify the local
configurations that keep edges alive.

Round r: at every vertex compute the coloops of its *current* active beta-point set
(moment matroid), delete all of them simultaneously. Valid because a coloop of B stays a
coloop of every subset of B.

For each vertex that has non-coloop points, test whether the non-coloop set N equals the set
C of points lying on some line with >= m+1 points of B (collinear circuits: degree <= m-1
polynomials restricted to a line have dimension m, so m+1 collinear points are dependent).
"""
import argparse
import math
import sys
from collections import Counter, defaultdict

import unimodular_kernel_search as u


def vertex_points(ring, verts, edges, mode):
    """Per vertex: dict edge_id -> (b0, b1) beta coordinates, and the moment vectors."""
    inc = defaultdict(list)
    for eid, (a, b, s) in enumerate(edges):
        inc[a].append(eid)
        inc[b].append(eid)
    beta = {}
    for x, eids in inc.items():
        def top(eid):
            a, b, s = edges[eid]
            if x == a:
                cv, dv = verts[b]
                return ((-s * cv[0], -s * cv[1]), (-s * dv[0], -s * dv[1]))
            cu, du = verts[a]
            return ((s * cu[0], s * cu[1]), (s * du[0], s * du[1]))
        base = top(eids[0])
        for eid in eids:
            t = top(eid)
            p1 = ring.mul(base[0], t[1])
            p2 = ring.mul(base[1], t[0])
            beta[(eid, x)] = (p1[0] - p2[0], p1[1] - p2[1])
    return inc, beta


def collinear_rich(points, need):
    """Indices of points lying on some line containing >= need of the points; plus line steps."""
    n = len(points)
    lines = defaultdict(set)
    for i in range(n):
        for j in range(i + 1, n):
            (x1, y1), (x2, y2) = points[i], points[j]
            dx, dy = x2 - x1, y2 - y1
            g = math.gcd(dx, dy)
            dx, dy = dx // g, dy // g
            if dx < 0 or (dx == 0 and dy < 0):
                dx, dy = -dx, -dy
            c = dy * x1 - dx * y1  # line invariant for direction (dx, dy)
            lines[(dx, dy, c)].update((i, j))
    rich = set()
    steps = []
    for (dx, dy, _), idx in lines.items():
        if len(idx) >= need:
            rich |= idx
            steps.append(((dx, dy), len(idx)))
    return rich, steps


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--D", type=int, default=5)
    ap.add_argument("--H", type=float, default=12.0)
    ap.add_argument("--mode", default="order4")
    args = ap.parse_args()
    ring = u.QuadraticRing(args.D)
    m = u.mode_order(args.mode)
    verts, edges = u.build_unimodular_graph_fast(ring, args.H)
    edges = u.k_core_prune(len(verts), edges, u.mode_core_k(args.mode))
    inc, beta = vertex_points(ring, verts, edges, args.mode)
    vec = {k: u.mode_values(ring, b[0], b[1], args.mode) for k, b in beta.items()}
    print(f"D={args.D} H={args.H} {args.mode}: (m+1)-core has {len(edges)} edges, {len(inc)} vertices")

    def height(x):
        c, d = verts[x]
        e = [ring.emb(*c), ring.emb(*d)]
        return max(abs(e[0][0]), abs(e[1][0])) * max(abs(e[0][1]), abs(e[1][1]))

    active = set(range(len(edges)))
    act_inc = {x: set(l) for x, l in inc.items()}
    rnd = 0
    while active:
        dead = set()
        stats = Counter()
        steps_ctr = Counter()
        heights = []
        for x, eids in act_inc.items():
            if not eids:
                continue
            el = list(eids)
            col = set(u._coloops_exact([vec[(e, x)] for e in el]))
            noncol = [i for i in range(len(el)) if i not in col]
            for i in col:
                dead.add(el[i])
            if noncol:
                stats["vertices with non-coloops"] += 1
                pts = [beta[(e, x)] for e in el]
                rich, steps = collinear_rich(pts, m + 1)
                if set(noncol) == rich:
                    stats["  N == points on (m+1)-rich lines"] += 1
                elif set(noncol) <= rich:
                    stats["  N ⊊ rich-line points"] += 1
                elif rich <= set(noncol):
                    stats["  N ⊋ rich-line points (non-collinear circuits too)"] += 1
                else:
                    stats["  N, rich-line points incomparable"] += 1
                for (dx, dy), k in steps:
                    steps_ctr[(dx, dy, k)] += 1
                heights.append(height(x))
        if True:
            print(f"round {rnd}: active edges {len(active)}")
            for k, v in stats.items():
                print(f"   {k}: {v}")
            if steps_ctr:
                print("   rich lines (step (db0,db1), #points on line): " +
                      ", ".join(f"{s}x{c}" for s, c in steps_ctr.most_common(8)))
                gam = Counter()
                for (dx, dy, k), c in steps_ctr.items():
                    gam[abs(ring.norm(dx, dy))] += c
                print(f"   |N(step)| of rich-line directions: {dict(sorted(gam.items()))}")
            if heights:
                hs = sorted(heights)
                print(f"   heights ||v||_1*||v||_2 of those vertices: min {hs[0]:.2f}, "
                      f"median {hs[len(hs)//2]:.2f}, max {hs[-1]:.2f}")
        survivors_both = sum(1 for e in active if e not in dead)
        print(f"round {rnd}: delete {len(dead)} -> {survivors_both} edges remain")
        if not dead:
            break
        for e in dead:
            a, b, _ = edges[e]
            act_inc[a].discard(e)
            act_inc[b].discard(e)
        active -= dead
        rnd += 1
    print("EMPTY" if not active else f"fixed point with {len(active)} edges")


if __name__ == "__main__":
    main()
