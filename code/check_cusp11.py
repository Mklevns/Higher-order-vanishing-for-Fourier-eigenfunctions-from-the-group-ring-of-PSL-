# Independent exact check of lean/extra/Cuspidal11.lean: chi is irreducible, and the ranks 8, 8, 10, 10.
# Usage: python code/check_cusp11.py lean/extra/Cuspidal11.lean
if not __debug__:
    raise SystemExit("Run without -O: this script's checks are assert statements.")
import re, sys, itertools, flint
src = open(sys.argv[1], encoding="utf-8").read()
def rows(name):
    body = src.split(f"def {name} : List Row := [")[1].split("]\n")[0] + "]"
    return [(int(w), list(map(int, l.split(",")))) for w, l in re.findall(r"\((-?\d+), \[([^\]]*)\]\)", body)]
w28, w36 = rows("w28"), rows("w36")
p = 11
def canon(g):
    n = tuple((-x) % p for x in g); return min(g, n)
G = sorted({canon((a, b, c, d)) for a, b, c, d in itertools.product(range(p), repeat=4) if (a*d - b*c) % p == 1})
assert len(G) == 660
idx = {g: i for i, g in enumerate(G)}
def mul(g, h):
    a, b, c, d = g; e, f, x, y = h
    return canon(((a*e+b*x) % p, (a*f+b*y) % p, (c*e+d*x) % p, (c*f+d*y) % p))
def inv(g): a, b, c, d = g; return canon((d, -b % p, -c % p, a))
qr = {x*x % p for x in range(1, p)}
def chi(g):
    a, b, c, d = g; t = (a + d) % p
    if g == canon((1, 0, 0, 1)): return 10
    if t in (2, 9): return -1
    if t == 0: return -2
    return 0 if ((t*t + 7) % p) in qr | {0} else 1
# chi is a class function, chi(1) = 10, <chi, chi> = 1  =>  irreducible character
assert all(chi(mul(mul(h, g), inv(h))) == chi(g) for g in G for h in G[::7])
assert sum(chi(g)**2 for g in G) == 660
print("chi: class function, degree 10, norm 1 => irreducible; chi(S) =", chi(canon((0, 10, 1, 0))))
def red(rows, r):
    return [(w, canon(tuple((l[2*k] + r*l[2*k+1]) % p for k in range(4)))) for w, l in rows]
def L(op):  # matrix of left multiplication by op on Q[G]
    M = [[0]*660 for _ in range(660)]
    for w, h in op:
        for g in G: M[idx[mul(h, g)]][idx[g]] += w
    return flint.fmpz_mat(M)
E = flint.fmpz_mat([[chi(mul(g, inv(h))) for h in G] for g in G])  # 66 * e_chi as right mult (chi real)
def rk(*ops):
    blocks = [ (L(op) * E) for op in ops ]
    M = flint.fmpz_mat([[int(B[i, j]) for j in range(660)] for B in blocks for i in range(660)])
    r = M.rank(); assert r % 10 == 0; return r // 10
B = red(w28, 4); A = red(w36, 4) + [(-w, g) for w, g in red(w36, 8)]
print("rank rho(B) =", rk(B), " rank rho(A) =", rk(A), " rank of [B;A] (= rank B*B + A*A) =", rk(B, A), " rank rho(W36) =", rk(red(w36, 4)))
