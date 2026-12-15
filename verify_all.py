#!/usr/bin/env python3
"""Re-check every certified claim of the paper from the shipped data. Exits nonzero if any check fails.

Fast checks only (a few minutes; the Lean proofs are built separately, see lean/README.md). The nonexistence computations (nullity 0 mod p, coloop pruning up to H = 32)
and the construction of the fourth-order edge lists (cert_order4_counting.py) are re-run with the commands listed in README.md; their outputs are in logs/.
"""
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CODE = ROOT / "code"
CERTS = ROOT / "certificates"
failures = []


def run(args, must_contain):
    cmd = [sys.executable, *map(str, args)]
    env = {**os.environ, "PYTHONIOENCODING": "utf-8"}  # piped output on Windows otherwise defaults to cp1252
    env.pop("PYTHONOPTIMIZE", None)  # some scripts use assert; never let them run with asserts stripped
    r = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", cwd=CODE, env=env)
    out = (r.stdout + r.stderr).strip()
    ok = r.returncode == 0 and all(s in out for s in must_contain)
    label = " ".join(Path(a).name if isinstance(a, Path) else str(a) for a in args)
    print(("PASS  " if ok else "FAIL  ") + label)
    if not ok:
        failures.append(label)
        print("      " + out.replace("\n", "\n      "))
    return out


print("== 1. Certificates (independent exact verifier) ==")
EXPECTED_CERTS = {
    "cert_D2_H3_order2_epsminus.csv", "cert_D2_H3_order2_epsplus.csv",
    "cert_D3_H4_order2_epsminus.csv", "cert_D3_H4_order2_epsplus.csv",
    "cert_D5_H2_order2_epsminus.csv", "cert_D5_H2_order2_epsplus.csv",
    "cert_D5_H12_order3_epsminus.csv", "cert_D5_H12_order3_epsplus.csv",
    "cert_D5_H3_order2_epsminus_fullcuspidal.csv", "cert_D5_H3_order2_epsminus_nonmanin.csv",
}
found = {f.name for f in CERTS.glob("cert_D*_H*_order*_eps*.csv")}
if found != EXPECTED_CERTS:
    failures.append("certificate set")
    print(f"FAIL  certificate set: missing {sorted(EXPECTED_CERTS - found)}, unexpected {sorted(found - EXPECTED_CERTS)}")
for name in sorted(EXPECTED_CERTS & found):
    m = re.match(r"cert_D(\d+)_H(\d+)_(order\d+)_eps(plus|minus)", name)
    D, H, mode, sign = m.groups()
    run([CODE / "verify_cert.py", CERTS / name, "--D", D, "--mode", mode, "--eps", "1" if sign == "plus" else "-1", "--H", H],
        ["VERIFIED", f"H = {H} box"])

print("\n== 2. Manin factorization, symmetries (Theorem 5.1(1)) ==")
run([CODE / "paper_check.py"], ["FOUND B with 12 terms", "VERIFIED"])

print("\n== 3. Escape from (1-S)(1+U+U^2)R by reduction mod p (Theorem 5.1(2),(3)) ==")
run([CODE / "manin_check.py", CERTS / "cert_D5_H3_order2_epsminus_nonmanin.csv",
     CERTS / "cert_D5_H3_order2_epsminus_fullcuspidal.csv", "--eps", "-1", "--primes", "11", "19"], ["ESCAPES"])
run([CODE / "wplus_check.py"], ["W_+ NOT IN I_rel [proof]"])
run([CODE / "escape_dim_exact.py"], ["exact nullity over Q = 30", "escaping dimension >= 15"])

print("\n== 4. The icosian lattice is E8 (Proposition 2.4) ==")
run([CODE / "icosian_e8_check.py"], ["=>  E8"])

print("\n== 5. Exactly 15 of the 30 H = 3 dimensions escape (Theorem 5.1(3)) ==")
run([CODE / "modular_symbol_dimension.py"], ["escaping=15, trapped=15"])
run([CODE / "check_trapped_factor.py"], ["trapped >= 15 constructively"])
run([CODE / "exact_nullity.py", 3], ["eps=-1: core 363 edges, exact rank 333, exact nullity over Q = 30", "eps=+1: core 363 edges, exact rank 331, exact nullity over Q = 32"])

print("\n== 6. Cuspidal invertibility (Questions section) ==")
run([CODE / "check_cusp11.py", ROOT / "lean" / "extra" / "Cuspidal11.lean"],
    ["rank rho(B) = 8  rank rho(A) = 8  rank of [B;A] (= rank B*B + A*A) = 10  rank rho(W36) = 10"])
run([CODE / "check_small_prime_cuspidal.py"], ["prime 5 class label 0"])
run([CODE / "check_small_prime_rank.py"], ["p = 5, deg 4: irreducible, cuspidal; rank rho(W) = 3 of 4"])
out = run([CODE / "check_cuspidal_sweep.py", 3, 7, 11, 13, 19, 29, 31, 41, 59, 61, 71, 79, 89, 101, 109, 131, 139, 149, 151], [])
if out.count("[]") != 35:
    failures.append("check_cuspidal_sweep.py: expected 35 prime ideals with no rank defect")
    print(f"FAIL  sweep: {out.count('[]')} of 35 ideals certified")
run([CODE / "check_cuspidal_ideal.py", 3, 5, 11],
    ["phi -> (3, 0): rank of W Q[G] + J = 56 of 60", "phi -> (8, 0): rank of W Q[G] + J = 660 of 660"])
out = run([CODE / "cuspidal_order_sweep.py", "--max-norm", 529], [])
rows = [l.split() for l in out.splitlines() if l.strip()]
logged = [l.split() for l in (ROOT / "logs" / "cuspidal_order_norm529.txt").read_text().splitlines() if l.strip()]
final = {tuple(r[:4]): r[5] for r in rows}
if rows != logged or len(final) != 644 or "0" in final.values():
    failures.append("cuspidal_order_sweep.py: expected 644 nonzero witnesses matching logs/cuspidal_order_norm529.txt")
    print(f"FAIL  order sweep: {len(final)} witnesses, matches log: {rows == logged}")

CUSP36 = CERTS / "cert_D5_H3_order2_epsminus_fullcuspidal.csv"
CUSP28 = CERTS / "cert_D5_H3_order2_epsminus_nonmanin.csv"
run([CODE / "question63_kernels.py", CUSP36], ["check: kernel sum 0", "character exponent 2"])
run([CODE / "question63_structure.py", CUSP36, CUSP28],
    ["augmentation 4 verified moment triples 20", "shared tags 18", "boundary supports 46 36 shared entries 36"])
exact = run([CODE / "question63_exact.py", CUSP36], [])
import json
logged = [json.loads(l) for l in (ROOT / "logs" / "question63_small_exact.jsonl").read_text().splitlines() if l.strip()]
fresh = [json.loads(l) for l in exact.splitlines() if l.startswith("{")]
factors_ok = all(abs(r["norm"]) == __import__("math").prod(f["factor"] ** f["exponent"] for f in r["norm_factors"]) for r in logged)
if fresh != [{k: v for k, v in r.items() if k != "norm_factors"} for r in logged] or len(fresh) != 41 or not factors_ok         or any(r["norm"] == 0 for r in fresh):
    failures.append("question63_exact.py: output differs from logs/question63_small_exact.jsonl")
    print("FAIL  exact characteristic polynomials")
else:
    print("PASS  exact characteristic polynomials: 41 records match logs/question63_small_exact.jsonl, all determinants nonzero")
run([CODE / "question63_operator_checks.py", CUSP36],
    ["minimal polynomial degree 10", "U commutator witness", "trivial-torus column-sum identity verified at all small norms"])
# Extended sweep 529 < N(p) <= 1399 plus inert norms 1849, 2209, 2809: the full rerun takes ~45 minutes
# (command in docs/question63_notes.md); here we check the log's coverage and recompute two primes.
import sympy
ext = [l.split() for l in (ROOT / "logs" / "cuspidal_order_norm1399.txt").read_text().splitlines() if l.strip()]
ideals = {}
for p, q, root, order, aux, res in ext:
    ideals.setdefault((int(p), int(q), int(root)), set()).add(int(order))
expected = {(p, p, r) for p in sympy.primerange(530, 1400) if pow(5, (p - 1) // 2, p) == 1
            for r in range(p) if (r * r - r - 1) % p == 0} | {(p, p * p, p) for p in (37, 43, 47, 53)}
covered = set(ideals) == expected and all(
    o == {d for d in sympy.divisors((q + 1) // 2) if d > 1} for (p, q, r), o in ideals.items())
constituents = sum(sum(sympy.totient(d) // 2 for d in o if d > 2) + 2 * (2 in o) for o in ideals.values())
sample = run([CODE / "cuspidal_order_sweep.py", 541, 569], [])
if not covered or len(ext) != 1004 or constituents != 30982 or any(r[5] == "0" for r in ext) \
        or [l.split() for l in sample.splitlines() if l.strip()] != [r for r in ext if r[0] in ("541", "569")]:
    failures.append("logs/cuspidal_order_norm1399.txt: coverage or recomputation mismatch")
    print("FAIL  extended sweep log")
else:
    print("PASS  extended sweep log: 124 prime ideals, 1004 witnesses, 30982 constituents; 541, 569 recomputed")

print("\n== 7. Fourth-order existence by counting (Theorem D) ==")
O4 = CERTS / "order4"
for H, exp, contrib in [(83, ["chi1m=7"], "nullity >= +7"),
                        (85, ["chi0p=99", "chi1m=132"], "nullity >= +132"),
                        (86, ["raw=613"], "Raw bound |E| - 10|V| = +613")]:
    f = O4 / f"cert_D5_H{H}_order4_counting_edges.csv.gz"
    run([CODE / "verify_counting_cert.py", f, H, *exp], ["PASS"])
    run([CODE / "cert_order4_counting.py", "--verify", f, "--H", H], [contrib, "verification PASSED"])

print("\n" + ("ALL CHECKS PASSED" if not failures else f"{len(failures)} CHECK(S) FAILED"))
sys.exit(1 if failures else 0)
