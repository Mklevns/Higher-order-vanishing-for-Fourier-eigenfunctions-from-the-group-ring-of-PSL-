# Lean 4 formalization of the finite checks

Lean 4.36.0, no Mathlib. Every theorem below is proved with `decide +kernel`: the Lean kernel itself
evaluates the check, so the proofs do **not** use `native_decide` and depend only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`; see `Axioms.lean`).

```
lake build                      # certificates for H <= 4, the Manin factorization, E8   (~1 min)
lake build Unimodular.Order3Plus    # H = 12, eps = +1: about 8 min, ~25 GB of memory
lake build Unimodular.Order3Minus   # H = 12, eps = -1: about 35 min, ~20 GB; build these one at a time
lake env lean Axioms.lean       # axioms used, plus tests that tampered data is rejected
```

| File | Theorems | Paper |
|---|---|---|
| `Unimodular/Order2.lean` | `D5_H2_plus`, `D5_H2_minus` (Q(√5), H = 2); `D5_H3_nonmanin`, `D5_H3_fullcusp`; control fields `D2_H3_*`, `D3_H4_*` | Theorem A, §4–5 |
| `Unimodular/Order2.lean` | `manin_factorization`: X₋ = (1 − S)(1 + V + V²)B with V = S T⁻¹ | Theorem 5.1 |
| `Unimodular/Order3Plus.lean`, `Order3Minus.lean` | `D5_H12_plus`, `D5_H12_minus` | Theorem B |
| `Unimodular/E8.lean` | icosian ring with q = (2φ/√5)·nrd: integral, even, det 1, positive definite | Proposition 2.4 |

## What is and is not formalized

`momentsVanish K m ε cert w = true` states, for X = Σ w (g + ε S g): every g has det g = 1 in O_K, X ≠ 0,
and in every coset Γ∞h all moments Σ w·x^i y^j (h = T^β h₀, β = x + yω, i + j ≤ m − 1) vanish, with
h = T^β h₀ checked exactly. The checker is short and written straight from the definitions (`Unimodular/Cert.lean`).
The merge sort that groups terms into cosets is proved in Lean to be a permutation (`sort_perm`).

Not formalized (argued on paper):
* the moment lemma (Lemma 2.1) linking vanishing moments to X ∈ I(N)^m, and why splitting a coset into
  several runs is harmless (translation invariance of polynomials of degree ≤ m − 1);
* the analytic lift (Theorem 2.3); the step "even unimodular positive definite rank 8 ⇒ E8";
* the nonexistence results (Theorem C), the escape computations and W₊ ∉ I_rel, which are mod-p rank
  computations in Python.

The data files in `Unimodular/Data/` are generated from `../certificates/` by `../code/make_lean_data.py`.

## `extra/Cuspidal11.lean` (contributed)

At p = 11, on the 10-dimensional cuspidal irreducible with tr ρ(S) = −2, it computes the ranks of
ρ(W₋⁽²⁸⁾), of the Galois-odd part of ρ(W₋⁽³⁶⁾), of their Gram sum and of ρ(W₋⁽³⁶⁾): 8, 8, 10, 10, so the two
kernels meet only in 0. This file uses `native_decide`, which trusts compiled code. The same ranks,
and the facts that χ is an irreducible character of degree 10 with χ(S) = −2, are re-checked independently
in exact arithmetic by `../code/check_cusp11.py`.
