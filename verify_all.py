#!/usr/bin/env python3
"""Re-check every certified claim of the paper from the shipped data. Exits nonzero if any check fails.

Fast checks only (a few minutes). The nonexistence computations (nullity 0 mod p, coloop pruning up to H = 32)
are re-run with the commands listed in README.md; their outputs are in logs/.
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
for f in sorted(CERTS.glob("cert_D*_H*_order*_eps*.csv")):
    m = re.match(r"cert_D(\d+)_H(\d+)_(order\d+)_eps(plus|minus)", f.name)
    D, _, mode, sign = m.groups()
    run([CODE / "verify_cert.py", f, "--D", D, "--mode", mode, "--eps", "1" if sign == "plus" else "-1"], ["VERIFIED"])

print("\n== 2. Manin factorization, symmetries (Theorem 5.1(1)) ==")
run([CODE / "paper_check.py"], ["FOUND B with 12 terms", "VERIFIED"])

print("\n== 3. Escape from (1-S)(1+U+U^2)R by reduction mod p (Theorem 5.1(2),(3)) ==")
run([CODE / "manin_check.py", CERTS / "cert_D5_H3_order2_epsminus_nonmanin.csv",
     CERTS / "cert_D5_H3_order2_epsminus_fullcuspidal.csv", "--eps", "-1", "--primes", "11", "19"], ["ESCAPES"])
run([CODE / "wplus_check.py"], ["W_+ NOT IN I_rel [proof]"])
run([CODE / "escape_dim_exact.py"], ["exact nullity over Q = 30", "escaping dimension >= 15"])

print("\n== 4. The icosian lattice is E8 (Proposition 2.4) ==")
run([CODE / "icosian_e8_check.py"], ["=>  E8"])

print("\n" + ("ALL CHECKS PASSED" if not failures else f"{len(failures)} CHECK(S) FAILED"))
sys.exit(1 if failures else 0)
