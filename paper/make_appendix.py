#!/usr/bin/env python3
"""Generate appendix_certificates.tex from the H = 2 certificate CSVs, so the printed tables match the data."""
import csv
from pathlib import Path

HERE = Path(__file__).resolve().parent
CERTS = HERE.parent / "certificates"


def fmt(u, v):
    """u + v*phi as LaTeX."""
    if v == 0:
        return f"${u}$"
    ph = "\\varphi" if abs(v) == 1 else f"{abs(v)}\\varphi"
    if u == 0:
        return f"${'-' if v < 0 else ''}{ph}$"
    return f"${u}{'-' if v < 0 else '+'}{ph}$"


def rows(name):
    out = []
    with open(CERTS / name, encoding="utf-8-sig") as f:
        for r in csv.reader(f):
            if not r or r[0].startswith("#") or r[0] == "coefficient":
                continue
            c, *e = (int(x) for x in r[:9])
            out.append((c, [fmt(e[2 * k], e[2 * k + 1]) for k in range(4)]))
    return out


def table(name, caption, label):
    R = rows(name)
    half = (len(R) + 1) // 2
    left, right = R[:half], R[half:]
    lines = [r"\begin{table}[!htbp]", r"\centering", r"\scriptsize",
             rf"\caption{{{caption}}}", rf"\label{{{label}}}",
             r"\begin{tabular}{@{}rcccc@{\hspace{14pt}}rcccc@{}}", r"\toprule",
             r"$w$ & $a$ & $b$ & $c$ & $d$ & $w$ & $a$ & $b$ & $c$ & $d$ \\", r"\midrule"]
    for i in range(half):
        L = [f"${left[i][0]}$", *left[i][1]]
        Rr = [f"${right[i][0]}$", *right[i][1]] if i < len(right) else [""] * 5
        lines.append(" & ".join(L + Rr) + r" \\")
    lines += [r"\bottomrule", r"\end{tabular}", r"\end{table}", ""]
    return "\n".join(lines)


tex = table("cert_D5_H2_order2_epsminus.csv",
            r"The $H = 2$ second-order certificate $W_-$ ($\varepsilon = -1$, $36$ matrices "
            r"$g = \begin{psmallmatrix} a & b \\ c & d \end{psmallmatrix}$); $X_- = (1 - S)\sum w\, g$.",
            "tab:cert-minus")
tex += table("cert_D5_H2_order2_epsplus.csv",
             r"The $H = 2$ second-order certificate $W_+$ ($\varepsilon = +1$, $39$ matrices); "
             r"$X_+ = (1 + S)\sum w\, g$.",
             "tab:cert-plus")
(HERE / "appendix_certificates.tex").write_text(tex, encoding="utf-8")
print("wrote appendix_certificates.tex")
