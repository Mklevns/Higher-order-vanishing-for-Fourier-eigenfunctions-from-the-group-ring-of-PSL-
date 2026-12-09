#!/usr/bin/env python3
"""
For the synchronous coloop cascade: each vertex v that dies in round r >= 1 (has a non-coloop
point at round r-1, none at round r) is killed by the deletion, in round r-1, of edges that were
NON-coloops at v but coloops at their other endpoint w (deleting coloops at v itself cannot change
the span of v's other points). Report height ratios h(v)/h(w) over those killers w.
"""
import argparse
import statistics as st
import sys
from collections import defaultdict

import unimodular_kernel_search as u
import cascade_trace as ct


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--D", type=int, default=5)
    ap.add_argument("--H", type=float, default=12.0)
    ap.add_argument("--mode", default="order4")
    args = ap.parse_args()
    ring = u.QuadraticRing(args.D)
    verts, edges = u.build_unimodular_graph_fast(ring, args.H)
    edges = u.k_core_prune(len(verts), edges, u.mode_core_k(args.mode))
    inc, beta = ct.vertex_points(ring, verts, edges, args.mode)
    vec = {k: u.mode_values(ring, b[0], b[1], args.mode) for k, b in beta.items()}

    def h(x):
        c, d = verts[x]
        e = [ring.emb(*c), ring.emb(*d)]
        return max(abs(e[0][0]), abs(e[1][0])) * max(abs(e[0][1]), abs(e[1][1]))
    H_ = {x: h(x) for x in inc}

    def pots(x):
        c, d = verts[x]
        e = [ring.emb(*c), ring.emb(*d)]
        n1 = max(abs(e[0][0]), abs(e[1][0]))
        n2 = max(abs(e[0][1]), abs(e[1][1]))
        return {"h = n1*n2": n1 * n2, "max(n1,n2)": max(n1, n2), "min(n1,n2)": min(n1, n2),
                "n1+n2": n1 + n2, "|c|^2+|d|^2 (both emb)": sum(abs(z) ** 2 for zz in e for z in zz)}
    P = {x: pots(x) for x in inc}
    pairs = []

    act = {x: set(l) for x, l in inc.items()}
    prev_noncol = None
    prev_coloop_at = None   # (edge, vertex) pairs that were coloops in previous round
    prev_alive = None       # vertices with >=1 non-coloop in previous round
    rnd = 0
    all_lo = []
    print(f"D={args.D} H={args.H} {args.mode}")
    print(" r | deaths | h(v)/h(w) over killers w:  min-ratio per v [min / median / max]  "
          "| max-ratio per v [min / median / max] | all killers higher | killers fully dead")
    while True:
        noncol, coloop_at, dead = {}, set(), set()
        for x, eids in act.items():
            if not eids:
                continue
            el = list(eids)
            col = set(u._coloops_exact([vec[(e, x)] for e in el]))
            noncol[x] = {el[i] for i in range(len(el)) if i not in col}
            for i in col:
                coloop_at.add((el[i], x))
                dead.add(el[i])
        alive = {x for x, s in noncol.items() if s}
        if prev_alive is not None:
            deaths = prev_alive - alive
            lo, hi, higher, fully = [], [], 0, [0, 0]
            for v in deaths:
                killers = []
                for e in prev_noncol[v]:
                    a, b, _ = edges[e]
                    w = b if a == v else a
                    if (e, w) in prev_coloop_at:
                        killers.append(w)
                if not killers:
                    continue
                pairs.append((v, killers))
                rs = [H_[v] / H_[w] for w in killers]
                lo.append(max(rs))   # worst case: killer closest in height (largest ratio)
                hi.append(min(rs))
                higher += all(r < 1 for r in rs)
                for w in killers:
                    fully[0] += 1
                    fully[1] += w not in prev_alive
            if lo:
                all_lo += lo
                q = lambda xs: f"{min(xs):.3f} / {st.median(xs):.3f} / {max(xs):.3f}"
                print(f"{rnd:2d} | {len(lo):6d} | closest killer: {q(lo)} | farthest killer: {q(hi)} "
                      f"| {higher}/{len(lo)} | {fully[1]}/{fully[0]}")
        if not dead:
            break
        for e in dead:
            a, b, _ = edges[e]
            act[a].discard(e)
            act[b].discard(e)
        prev_noncol, prev_coloop_at, prev_alive = noncol, coloop_at, alive
        rnd += 1
    if pairs:
        print("potential                     | deaths with ALL killers strictly larger | "
              "with SOME killer larger | worst min-ratio")
        for name in P[pairs[0][0]]:
            allk = sum(1 for v, ks in pairs if all(P[w][name] > P[v][name] + 1e-9 for w in ks))
            somek = sum(1 for v, ks in pairs if any(P[w][name] > P[v][name] + 1e-9 for w in ks))
            worst = max(P[v][name] / min(P[w][name] for w in ks) for v, ks in pairs)
            print(f"  {name:28s}| {allk:6d}/{len(pairs)} ({100*allk/len(pairs):5.1f}%)            "
                  f"| {somek:6d}/{len(pairs)}      | {worst:.3f}")
    if all_lo:
        print(f"overall: max over all deaths of h(v)/h(closest killer) = {max(all_lo):.4f}; "
              f"deaths with a killer of height <= h(v): {sum(1 for r in all_lo if r >= 1)}/{len(all_lo)}")


if __name__ == "__main__":
    main()
