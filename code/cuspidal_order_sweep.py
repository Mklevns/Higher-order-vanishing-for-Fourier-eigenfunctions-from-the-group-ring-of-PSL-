"""Exact modular witnesses for cuspidal invertibility, one per torus character order.
Run with rational primes as arguments. Output rows give p, q, root, order, auxiliary
prime and determinant residue. In the inert case root=p denotes the basis element φ.
"""
if not __debug__:
    raise SystemExit("Run without -O: this script's checks are assert statements.")
import argparse
import csv
import itertools
from pathlib import Path
import numpy as np
import sympy as s

path = Path(__file__).resolve().parents[1]/"certificates/cert_D5_H3_order2_epsminus_fullcuspidal.csv"
with path.open() as f:
    rows = list(csv.reader(f))[1:]
rows = [list(map(int,row)) for row in rows]
assert len(rows) == 36

def determinant(matrix, ell):
    m = matrix.copy() % ell
    value = 1
    for j in range(len(m)):
        nz = np.flatnonzero(m[j:,j])
        if not len(nz):
            return 0
        k = j + nz[0]
        if j != k:
            m[[j,k]] = m[[k,j]]
            value = -value
        pivot = int(m[j,j])
        value = value*pivot % ell
        factors = m[j+1:,j:j+1]*pow(pivot,-1,ell) % ell
        tail = m[j+1:,j+1:]
        tail[:] = (tail - factors*m[j,j+1:]) % ell
    return value

def run(p):
    assert s.isprime(p) and p not in (2,5)
    inert = pow(5,(p-1)//2,p) != 1
    q = p*p if inert else p
    Q = np.arange(q)
    i, j = np.indices((q, q))
    add = (i % p + j % p) % p + p * ((i // p + j // p) % p)
    mul = ((i % p) * (j % p) + (i // p) * (j // p)) % p + p * (
        (i % p * (j // p) + j % p * (i // p) + (i // p) * (j // p)) % p
    )
    neg = np.argmin(add, axis=1)
    inv = np.argmax(mul == 1, axis=1)
    tr = (2 * (Q % p) + Q // p) % p if inert else Q
    roots = [p] if inert else [r for r in range(p) if (r * r - r - 1) % p == 0]
    D = next(d for d in Q[1:] if d not in mul[Q, Q])

    # Quadratic extension over the residue field, with generator squared equal to D.
    def ext(x, y):
        a, b = x
        c, d = y
        return add[mul[a, c], mul[D, mul[b, d]]], add[mul[a, d], mul[b, c]]

    norm = lambda a, b: add[mul[a, a], neg[mul[D, mul[b, b]]]]
    pts = [(a, b) for a in Q for b in Q]
    ns = {norm(a, b): (a, b) for a, b in pts}
    reps = np.array([ns[n] for n in Q[1:]])
    for z in pts:
        if norm(*z) != 1:
            continue
        seq = [(1, 0)]
        for k in range(q + 1):
            y = ext(seq[-1], z)
            if y == (1, 0):
                break
            seq.append(y)
        if len(seq) == q + 1:
            break

    assert len(seq) == q+1
    tor = np.array(seq)
    # Label every nonzero extension element by (norm, torus exponent).
    ya,yb = ext((reps[:,0,None], reps[:,1,None]), tor.T)
    exponent = np.zeros((q,q),dtype=int)
    exponent[ya,yb] = np.arange(q+1)
    # Real parts of reps[n]*conjugate(z); for the Bessel sums below.
    real = add[mul[reps[:,0,None],tor[:,0]],neg[mul[D,mul[reps[:,1,None],tor[:,1]]]]]
    args = tr[neg[mul[2,real]]]
    x,y = reps.T
    realxy,imagxy = ext((x[:,None],y[:,None]),(x,neg[y]))
    L = p*(q+1)
    for root in roots:
        terms = []
        for w,*g in rows:
            a,b,c,d = [add[u%p,mul[v%p,root]] for u,v in zip(g[::2],g[1::2])]
            assert add[mul[a,d],neg[mul[b,c]]] == 1
            if c:
                h,k = mul[inv[c],realxy],mul[inv[c],imagxy]
                phase = tr[mul[inv[c],add[mul[a,Q[1:,None]],mul[d,Q[None,1:]]]]]
                terms.append((w,phase,exponent[h,k],norm(h,k)-1,None))
            else:
                phase = tr[mul[mul[b,a],Q[1:]]]
                terms.append((w,phase,exponent[mul[a,x],mul[a,y]],None,
                              mul[mul[a,a],Q[1:]]-1))
        # Galois automorphisms fix the additive character and act transitively
        # on the torus characters of each order dividing (q+1)/2.
        for order in s.divisors((q+1)//2)[1:]:
            for t in itertools.count(1):
                ell = t*L+1
                if not s.isprime(ell):
                    continue
                assert (q+1)*ell**2 < 2**63
                gen = int(s.primitive_root(ell))
                psi = np.array([pow(gen,(ell-1)//p*k,ell) for k in range(p)])
                chi = np.array([pow(gen,(ell-1)//order*(k%order),ell) for k in range(q+1)])
                radial = (psi[args] @ chi) % ell
                W = np.zeros((q-1,q-1),dtype=np.int64)
                for w,phase,angle,n,dest in terms:
                    kernel = psi[phase]*chi[angle] % ell
                    if dest is None:
                        kernel = kernel*radial[n] % ell
                        W += w*((-pow(q,-1,ell)*kernel)%ell)
                    else:
                        W[Q[1:]-1,dest] += w*kernel
                det = determinant(W,ell)
                print(p,q,root,order,ell,det,flush=True)
                if p==11 and root==4 and order in (3,6):
                    assert det == {3:-2192157,6:214691631}[order]%ell
                if det:
                    break
                if t>1000:
                    raise RuntimeError("Repeated zero residues require a characteristic-zero check")
if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("primes", nargs="*", type=int)
    parser.add_argument("--max-norm", type=int)
    options = parser.parse_args()
    primes = set(options.primes)
    if options.max_norm is not None:
        for p in s.primerange(3, options.max_norm + 1):
            if p != 5 and (p % 5 in (1, 4) or p*p <= options.max_norm):
                primes.add(p)
    if not primes:
        parser.error("supply an odd unramified prime or a norm bound")
    for prime in sorted(primes):
        run(prime)
