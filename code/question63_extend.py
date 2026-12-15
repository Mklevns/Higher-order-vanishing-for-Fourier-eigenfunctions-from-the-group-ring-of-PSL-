"""Sweep odd unramified prime ideals using nonzero modular determinants.
Contributed by Gemini Neon, a Google Gemini AI model (see docs/question63_notes.md).
"""
if not __debug__:
    raise SystemExit("Run without -O: this script's checks are assert statements.")

import itertools
import sys

from flint import nmod_mat
import sympy as s

from question63_exact import models, read_rows


def sweep(p, rows):
    q, roots, build, _ = models(p)
    L = p * (q + 1)
    for root in roots:
        matrix, _, _ = build(root, rows)
        for order in s.divisors((q + 1) // 2)[1:]:
            for t in itertools.count(1):
                ell = t * L + 1
                if not s.isprime(ell):
                    continue
                assert (q + 1) * ell**2 < 2**63
                gen = int(s.primitive_root(ell))
                a = matrix(ell, gen, order, 1)
                det = int(nmod_mat(q - 1, q - 1, a.ravel().tolist(), ell).det())
                print(p, q, root, order, ell, det, flush=True)
                if det:
                    break
                if t > 150:
                    raise RuntimeError(
                        "Repeated zeros require characteristic-zero verification"
                    )


if __name__ == "__main__":
    rows = read_rows(sys.argv[1])
    lower, upper = map(int, sys.argv[2:])
    cases = sorted(
        (p if p % 5 in (1, 4) else p * p, p)
        for p in s.primerange(3, upper + 1)
        if p != 5
    )
    for q, p in cases:
        if lower < q <= upper:
            sweep(p, rows)
