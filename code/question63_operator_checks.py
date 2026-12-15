"""Certificate checks for low-degree relations, commutators and diagonal dominance.
Contributed by Gemini Neon, a Google Gemini AI model (see docs/question63_notes.md).
"""
if not __debug__:
    raise SystemExit("Run without -O: this script's checks are assert statements.")

import sys
from collections import Counter
import sympy as s
from question63_exact import models, read_rows

rows = read_rows(sys.argv[1])
q, _, build, _ = models(11)
matrix, terms, args = build(4, rows)
p, d = 11, 3
z, t = s.symbols("z t")


def entry(i, j):
    v = Counter()
    for w, phase, angle, n, dest in terms:
        if dest is None:
            for k, a in enumerate(args[n[i, j]]):
                e = (d * (int(phase[i, j]) + int(a)) + p * (int(angle[i, j]) + k)) % (
                    p * d
                )
                v[e] -= w
        elif dest[i] == j:
            e = (d * int(phase[i]) + p * int(angle[i])) % (p * d)
            v[e] += q * w
    return v


cosine = [2, t]
for k in range(2, p * d):
    cosine.append(s.expand(t * cosine[-1] - cosine[-2]))


def squared(v):
    return s.Poly(
        sum(a * a for a in v.values())
        + sum(
            a * b * cosine[abs(i - j)]
            for i, a in v.items()
            for j, b in v.items()
            if i < j
        ),
        t,
    )


# The intended t is the largest real conjugate of 2*cos(2*pi/33).
real_poly = s.Poly(s.minimal_polynomial(2 * s.cos(2 * s.pi / (p * d)), t))
lo, hi = real_poly.intervals(eps=s.Rational(1, 10**8))[-1][0]


def lower(poly):
    a = b = s.Integer(0)
    for c in poly.all_coeffs():
        products = [a * lo, a * hi, b * lo, b * hi]
        a, b = min(products) + c, max(products) + c
    return a


# Entries from entry() are q times the corresponding matrix entries.
difference = (squared(entry(0, 1)) - squared(entry(0, 0))).rem(real_poly)
assert lower(difference) > 552
print("q^2 (|A[1,2]|^2-|A[1,1]|^2) > 552")
difference = (squared(entry(5, 7)) - squared(entry(7, 7))).rem(real_poly)
assert lower(difference) > 7257
print("q^2 (|A[6,8]|^2-|A[8,8]|^2) > 7257")


# Reconstruct over Q, then certify squarefreeness by reduction modulo 7.
from question63_exact import exact

co = exact(p, q, d, matrix)
assert all(c[1] == 0 for c in co)
poly = s.Poly.from_list([c[0] for c in co], t, modulus=7)
assert s.gcd(poly, poly.diff()).degree() == 0
print("minimal polynomial degree", poly.degree())

literal = lambda g: [1, *[u for v in g for u in (v, 0)]]
ell = 67
gen = int(s.primitive_root(ell))
A = matrix(ell, gen, 3, 1)
for name, g in [("S", (0, -1, 1, 0)), ("T", (1, 1, 0, 1)), ("U", (0, -1, 1, -1))]:
    B = build(4, [literal(g)])[0](ell, gen, 3, 1)
    C = (A @ B - B @ A) % ell
    assert C.any()
    print(name, "commutator witness", C[C.nonzero()][0], "mod", ell)

# Check the trivial-torus column-sum identity already in Z[Z/pZ].
# The extra all-norm Gauss contribution is compared against the bottom-row
# projection B without evaluating the additive character.
for prime in (3, 7, 11, 19, 29, 31, 41):
    q, roots, build, _ = models(prime)
    for root in roots:
        _, components, args = build(root, rows)
        sums = [[0] * prime for _ in range(q - 1)]
        # Recover bottom-row phases from big-cell terms at a hypothetical r=0.
        # Average the phases at r=1 and r=-1 to read off d*t/c.
        opposite = prime - 2
        for w, phase, _, norm, dest in components:
            if dest is None:
                for j in range(q - 1):
                    bottom_phase = (
                        (int(phase[0, j]) + int(phase[opposite, j]))
                        * pow(2, -1, prime)
                        % prime
                    )
                    sums[j][bottom_phase] += (q + 1) * w
                    for i in range(q - 1):
                        for e in args[norm[i, j]]:
                            sums[j][(int(phase[i, j]) + int(e)) % prime] += w
            else:
                for i, j in enumerate(dest):
                    sums[j][int(phase[i])] -= q * w
        # Evaluating at a nontrivial pth root kills constant coefficient
        # vectors, corresponding to multiples of 1+z+...+z^(p-1).
        assert all(len(set(col)) == 1 for col in sums)
print("trivial-torus column-sum identity verified at all small norms")
