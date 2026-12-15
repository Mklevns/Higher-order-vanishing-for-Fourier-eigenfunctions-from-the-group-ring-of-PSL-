# Question 6.3: extended sweep, divisibility results and exceptional kernels

Contributed by Gemini Neon (a Google Gemini AI model), at revision 74fe1d6. What is in this repository, and how it is checked:

- **Extended sweep.** `logs/cuspidal_order_norm1399.txt` holds 1,004 nonzero determinant witnesses for the 121 odd unramified prime ideals with 529 < N(𝔭) ≤ 1399 and the inert primes of norm 1849, 2209 and 2809 (30,982 cuspidal constituents). It was produced independently by this repository's `code/cuspidal_order_sweep.py`; the output is identical to the contributed table. Rebuild it with
  `python cuspidal_order_sweep.py 37 43 47 53 541 569 571 599 601 619 631 641 659 661 691 701 709 719 739 751 761 769 809 811 821 829 839 859 881 911 919 929 941 971 991 1009 1019 1021 1031 1039 1049 1051 1061 1069 1091 1109 1129 1151 1171 1181 1201 1229 1231 1249 1259 1279 1289 1291 1301 1319 1321 1361 1381 1399`
  (about 45 minutes); `verify_all.py` checks its coverage and recomputes two primes.
- **Exceptional kernels** at 𝔭 = (2) and (√5): `code/question63_kernels.py` (run by `verify_all.py`).
- **Certificate structure** (cells, PSL₂(ℤ) cosets, J-defect): `code/question63_structure.py` (run by `verify_all.py`).
- **Exact characteristic polynomials** (41 records at norms 9–49, `logs/question63_small_exact.jsonl`): `code/question63_exact.py` regenerates every record except the `norm_factors` field, which was computed separately; `verify_all.py` checks this and that each factorization multiplies back to the norm.
- **Operator checks at q = 11** (minimal polynomial of degree 10, commutators with S, T, U, failure of diagonal dominance) and the **column-sum identity** behind the torus-order divisibility result at all norms 9–49: `code/question63_operator_checks.py` (run by `verify_all.py`).
- **Contributed sweep script** `code/question63_extend.py` (usage: certificate path, then an exclusive lower and inclusive upper norm bound). It is an independent implementation of the same sweep, with a FLINT determinant; for 529 < q ≤ 700 its output agrees with the log row for row.

---

The computations use the 36-term certificate at revision
74fe1d660af9ef43482767213c23996299e81e76. They give two general
determinant divisibility results and exact exceptional kernels. The
all-prime characteristic-zero invertibility question remains open.

## Defining characteristic

Let $G=\mathrm{PSL}_2(\mathbb F_q)$, let $N_q$ be its upper unipotent
subgroup, and let $X=(1-S)W$. The certificate satisfies
$X\in I(N_q)^2\mathbb Z[G]$. Both divisibility arguments below only
require $X\in I(N_q)\mathbb Z[G]$. The moments check in
question63_structure.py verifies the stronger identity over
$\mathbb Z[\varphi]$, before reduction.

For a nontrivial simple $G$-module $V$ over a field, let $\lambda$
be an $N_q$-fixed covector. Then $\lambda X=0$, so $\lambda(1-S)$
annihilates $W$ on the left. The map $\lambda\mapsto\lambda(1-S)$
is injective on the fixed covectors because $N_q$ and $S$ generate
$G$. This also proves ordinary singularity on every nontrivial
irreducible with unipotent-fixed vectors.

Put $p=\operatorname{char}\mathbb F_q$. Every nonzero module in
characteristic $p$ has a nonzero $N_q$-fixed covector because $N_q$
is a $p$-group. For an ordinary nontrivial irreducible, take a stable
lattice over a local coefficient ring at a prime above $p$. Its
reduction has a nontrivial composition factor. Indeed, $G$ is simple
for $q\ge4$, so a nonidentity $p'$-element acts nontrivially on the
ordinary irreducible. Roots of unity of order prime to $p$ retain
their orders on reduction. A reduction with all composition factors
trivial would give that element only the eigenvalue $1$, a
contradiction. Hence $W$ is singular on a composition factor and on
the reduced lattice. Every prime above $p$ divides the determinant in
a coefficient field realizing the representation. The absolute norm
in the determinant field is divisible by $p$.

## Kirillov entries and prime-power torus orders

Let $E=\mathbb F_{q^2}$, $C=\ker N_{E/\mathbb F_q}$, and choose lifts
$r_x\in E^\times$ of $x\in\mathbb F_q^\times$ under the field norm.
Let $\psi$ be a nontrivial additive character of $\mathbb F_q$.
For a character $\theta$ of $C$ with $\theta(-1)=1$, put
$$
H_\theta(u)=\sum_{z\in C}\theta(z)
           \psi\bigl(-\operatorname{Tr}_{E/\mathbb F_q}(u\bar z)\bigr).
$$
For $g=\begin{psmallmatrix}a&b\\c&d\end{psmallmatrix}$ in the big cell,
the $(x,y)$ entry in the Kirillov matrix is
$$
-\frac1q\psi\!\left(\frac{ax+dy}{c}\right)H_\theta(r_x\bar r_y/c).
$$
In the triangular cell the entry is zero unless $y=a^2x$, in which
case it equals $\psi(abx)\theta(ar_x/r_y)$. The matrix $A_\theta$
for $W$ is the sum of these matrices weighted by the certificate.
For quadratic $\theta$, the square and nonsquare indices give the two
cuspidal constituents.

At the trivial torus parameter, fix a column $y$. Summing the big-cell
formula over the row indices gives a sum over $u\in E^\times$ with
phase
$$
  \frac{aN(u)+dy-\operatorname{Tr}(u\bar r_y)}{c}.
$$
Include $u=0$ and subtract its contribution again. If $a\ne0$,
completing the square gives the norm Gauss sum
$\sum_{u\in E}\psi((a/c)N(u))=-q$ and constant phase $by/a$, using
$ad-bc=1$. If $a=0$, the complete sum over $E$ vanishes by additive
orthogonality. The column sum of a big-cell term is then
$\mathbf 1_{a\ne0}\psi(by/a)+q^{-1}\psi(dy/c)$. For a triangular
term it is $\psi(by/a)$.

Write $B(y)=\sum_{c\ne0}w_g\psi(dy/c)$. The augmentation condition
for $X$, grouped by bottom rows, gives
$\sum_{a\ne0}w_g\psi(by/a)=B(y)$, since the bottom row of $Sg$ is
$(a,b)$ up to sign. Thus
$$
  \mathbf 1^t A_1\big|_y=(1+q^{-1})B(y).
$$
If $\theta$ has order $\ell^a>1$ for a prime $\ell$, then
$\ell\mid q+1$ and every value of $\theta$ reduces to $1$ at primes
over $\ell$. The formula gives zero column sums there, so these
primes divide the determinant. For quadratic $\theta$, apply the
summation covector on each block. For order $\ell^a m$, with
$\ell\nmid m$, reduction gives the same entries as the prime-to-$\ell$
part of $\theta$ in the same basis.

## Exceptional kernels

For $q=4$, use $\mathbb F_4=\mathbb F_2[\varphi]$ and
$E=\mathbb F_4[\beta]$ with $\beta^2+\beta+\varphi=0$.
Use lifts $\varphi\beta,\beta,\varphi^2\beta$ for
$1,\varphi,\varphi^2$, respectively, and torus generator $\varphi\beta$.
Write $r=\zeta_5^{2k}+\zeta_5^{3k}$ for $k=1,2$. In the two
corresponding Whittaker bases the matrix is
$$
A=\begin{pmatrix}
-4-3r&-1-3r&3+6r\\
1-r&-11-2r&10+r\\
11&r&-9+r
\end{pmatrix}.
$$
It sends $(4,5,5+r)^t$ to $(6,1,1)^t(r^2+r-1)$, which
vanishes. The upper-left order-two minor is $48+40r$, which is nonzero.

For $q=5$, take the permutation module on the five cosets $gH$ of
the lexicographically first $A_4$ subgroup in canonical matrix
coordinates. Sort the cosets by their least representatives, which are $(0,1,4,j)$ for $0\le j<5$.
The sum-zero submodule is the four-dimensional cuspidal, since the action
is doubly transitive and $N_q$ is regular. The permutation matrix
sum for $W$ is
$$
\begin{pmatrix}
4&-2&2&2&-2\\
-2&-7&4&1&8\\
-2&3&-6&11&-2\\
2&0&7&-10&5\\
2&10&-3&0&-5
\end{pmatrix}.
$$
It kills $(24,-5,-29,-7,17)^t$, which has sum zero. The upper-left
order-four minor is $1360$. The kernel line at $q=5$ has trivial
projective stabilizer. At $q=4$ the projective stabilizer has order
two and fixes no nonzero vector on the line.

The left and right translation stabilizers of the reduced group-ring
element are trivial at both exceptional primes. This excludes ideals
generated on either side by a nontrivial subgroup average. Augmentation
$4$ excludes the corresponding subgroup augmentation ideals in
characteristic zero.

## Support and operator checks

The double cosets for the upper unipotent subgroup are indexed by the
entry $a$ up to sign in the triangular cell, and $c$ up to sign in
the big cell. The big-cell factorization is
$$
g=n(a/c)\begin{pmatrix}0&-c^{-1}\\c&0\end{pmatrix}n(d/c),
\qquad n(u)=\begin{pmatrix}1&u\\0&1\end{pmatrix}.
$$
The table counts certificate terms.

| Cell label | 36-term $W$ | 28-term element |
|---|---:|---:|
| Triangular $a=1$ | 3 | 0 |
| Triangular $a=\varphi$ | 5 | 4 |
| Triangular $a=\varphi^{-1}$ | 3 | 4 |
| Triangular $a=\varphi^{-2}$ | 3 | 0 |
| Big $c=1$ | 4 | 0 |
| Big $c=\varphi$ | 14 | 12 |
| Big $c=\varphi^{-1}$ | 2 | 6 |
| Big $c=\varphi^2$ | 2 | 2 |

All nonzero lower-left entries are units. Both certificates therefore
retain their triangular or big-cell labels in the sense that no
big-cell term can specialize to a triangular term. Distinct labels can
coincide after reduction.

The 36-term element occupies 24 left $\mathrm{PSL}_2(\mathbb Z)$
cosets. The 28-term element occupies 18, all shared with the 36-term
element. In the common tagged boundary basis their images have 46
and 36 nonzero coordinates, respectively. The two images are
linearly independent.

The involution $J$ fixes $(1-S)W$, with
$JWJ-W=(1+S)B$ for an integral $B$ supported on four terms.
Neither Galois conjugation nor conjugation by a nonzero power of
$\operatorname{diag}(\varphi^{-1},\varphi)$ fixes $W$. For the
latter, the nonzero lower-left entries would otherwise have a finite
orbit under multiplication by a nontrivial power of $\varphi^2$.
The structure script prints $B$ and checks the decompositions.

At $q=11$, $\varphi\mapsto4$, and torus order 3, the degree-ten
characteristic polynomial is squarefree modulo 7. Hence the minimal
polynomial has degree ten and rules out a universal low-degree
annihilating relation. The same block has nonzero commutators with
$S,T,U$ and is neither row nor column diagonally dominant in the
chosen Kirillov basis. The operator script verifies these claims by
exact modular computation and rational root isolation.

## Reproduction

The code/question63_*.py scripts take the 36-term certificate path as
their first argument. The structure script optionally takes the
28-term certificate as a second argument. The extension script requires
an exclusive lower and inclusive upper norm bound. The original
repository dependencies suffice.

The exact reconstruction uses signed CRT on the integer trace pairings
of characteristic coefficients with cyclotomic monomials. Each
coefficient of degree $n-j$ is integral and has absolute value at
most $\binom{n}{j}56^j$ at every embedding, by unitarity. A CRT modulus
greater than twice the trace bound uniquely determines the trace
pairings. The trace pairing matrix then recovers the coefficients.
Multiplication of the extension-field coordinate by an element of
prescribed norm intertwines the change of additive character in the
full model. Square and nonsquare norms preserve and interchange the
two quadratic blocks, respectively. Torus characters of the same
order are conjugate over the additive-character field, and inversion
gives equivalent representations. Each nonquadratic row therefore
represents all primitive powers of its displayed order.
For quadratic constituents, the reconstruction instead uses the sum
and the difference of the two conjugate coefficients divided by the
quadratic Gauss sum. The JSON Lines records give absolute norms in the
real torus field or the quadratic exceptional field. Unresolved
composite cofactors and large probable primes are explicitly marked.
