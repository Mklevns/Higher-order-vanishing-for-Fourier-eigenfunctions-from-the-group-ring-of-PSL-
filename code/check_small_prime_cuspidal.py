if not __debug__:
    raise SystemExit("Run without -O: this script's checks are assert statements.")
import csv
from pathlib import Path
import sympy as s
from collections import Counter
path = Path(__file__).resolve().parents[1] / "certificates/cert_D5_H3_order2_epsminus_fullcuspidal.csv"
with path.open() as stream:
    rows = [list(map(int, row)) for row in csv.reader(stream) if row[0] != "coefficient"]
assert len(rows) == 36 and sum(abs(row[0]) for row in rows) == 56

for p in [2,5]:
 q=4 if p==2 else 5
 add=lambda a,b:a^b if p==2 else (a+b)%5
 neg=lambda a:a if p==2 else -a%5
 def mul(a,b):
  if p==5:return a*b%5
  z=(a if b&1 else 0)^((a<<1) if b&2 else 0)
  return z^7 if z&4 else z
 def can(g):return min(g,tuple(map(neg,g)))
 def dot(a,b,c,d):return add(mul(a,b),mul(c,d))
 def prod(g,h):
  a,b,c,d=g;e,f,i,j=h
  return can((dot(a,e,b,i),dot(a,f,b,j),dot(c,e,d,i),dot(c,f,d,j)))
 w=Counter()
 for v,*g in rows:w[can(tuple((a+3*b)%5 if p==5 else (a%2)+2*(b%2) for a,b in zip(g[::2],g[1::2])))]+=v
 I=(1,0,0,1)
 assert all(add(mul(a,d),neg(mul(b,c))) == 1 for a,b,c,d in w)
 # Ordinary A5 cuspidal character values classified by the matrix trace.
 def ch(g,j):
  if g==I:return 4 if p==5 else 3
  a,b,c,d=g;t=add(a,d)
  if p==5:return -1 if t in [2,3] else 0 if t==0 else 1
  return -1 if t==0 else 0 if t==1 else (1+(1 if t==j else -1)*s.sqrt(5))/2
 for j in ([2,3] if p==2 else [0]):
  co=[1];tr=[];vec={I:1}
  for k in range(1,ch(I,j)+1):
   z=Counter()
   for g,b in vec.items():
    for h,c in w.items():z[prod(g,h)]+=b*c
   vec=z;tr.append(s.expand(sum(ch(g,j)*v for g,v in z.items())))
   co.append(s.expand(-sum(co[-i]*tr[i-1] for i in range(1,k+1))/s.Integer(k)))
  assert co[-1] == 0 and co[-2] != 0
  print("prime", p, "class label", j, "characteristic polynomial coefficients", co)
