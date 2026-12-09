import Std

namespace Cuspidal11

-- Each row is (weight, entries), in CSV order. Entries are coefficients of 1, φ.
abbrev Row := Int × List Int
def w28 : List Row := [
  (1, [-2, 1, -1, 1, -1, -1, 0, 1]),
  (1, [-2, 1, -1, 1, 1, -1, 0, -1]),
  (-2, [-2, 1, -1, 1, 0, -1, 0, 0]),
  (1, [-2, 1, 1, -1, 1, 1, 0, 1]),
  (1, [-2, 1, 1, -1, -1, 1, 0, -1]),
  (-2, [-2, 1, 1, -1, 0, 1, 0, 0]),
  (2, [-1, -1, 0, -1, -1, 1, 0, 0]),
  (-1, [-1, -1, 0, -1, 0, 1, -1, 1]),
  (2, [-1, -1, 0, 1, 1, -1, 0, 0]),
  (-1, [-1, -1, 0, 1, 0, -1, -1, 1]),
  (1, [-1, 1, -2, 1, 0, 1, -1, 1]),
  (1, [-1, 1, -2, 1, 0, -1, 1, 1]),
  (-2, [-1, 1, -2, 1, 0, 0, 0, 1]),
  (-2, [-1, 1, 0, -1, -1, 1, 0, 0]),
  (1, [-1, 1, 0, -1, 0, 1, -1, -1]),
  (2, [-1, 1, 0, -1, 0, 0, 0, 1]),
  (2, [-1, 1, 0, 0, -1, 1, 0, 1]),
  (1, [-1, 1, 0, 1, 0, -1, -1, -1]),
  (2, [-1, 1, 0, 1, 0, 0, 0, 1]),
  (1, [-1, 1, 2, -1, 0, 1, 1, 1]),
  (1, [-1, 1, 2, -1, 0, -1, -1, 1]),
  (-2, [-1, 1, 2, -1, 0, 0, 0, 1]),
  (2, [0, -1, -1, -1, 0, 0, 1, -1]),
  (2, [0, -1, -1, 1, 0, -1, 0, 0]),
  (-2, [0, -1, -1, 1, 0, 0, 1, -1]),
  (-2, [0, -1, 0, 0, 0, -1, 1, -1]),
  (-2, [0, -1, 1, -1, 0, 0, 1, -1]),
  (2, [0, -1, 1, 1, 0, 0, 1, -1])]
def w36 : List Row := [
  (1, [-2, 1, -1, 1, -1, -1, 0, 1]),
  (-1, [-2, 1, -1, 1, -1, 0, -1, 0]),
  (-1, [-2, 1, -1, 1, 0, -1, 0, 0]),
  (1, [-2, 1, -1, 1, 0, 0, -1, -1]),
  (1, [-2, 1, 0, 0, 0, -1, -1, -1]),
  (1, [-2, 1, 0, 0, 0, 1, -1, -1]),
  (-2, [-2, 1, 0, 0, 0, 0, -1, -1]),
  (1, [-2, 1, 1, -1, 1, 1, 0, 1]),
  (-1, [-2, 1, 1, -1, 1, 0, -1, 0]),
  (-1, [-2, 1, 1, -1, 0, 1, 0, 0]),
  (1, [-2, 1, 1, -1, 0, 0, -1, -1]),
  (2, [-1, -1, 0, -1, -1, 1, 0, 0]),
  (-1, [-1, -1, 0, -1, 0, 1, -1, 1]),
  (2, [-1, -1, 0, 1, 1, -1, 0, 0]),
  (-1, [-1, -1, 0, 1, 0, -1, -1, 1]),
  (-2, [-1, 0, -1, 0, 1, 0, 0, 0]),
  (-1, [-1, 0, -1, 0, 0, -1, -1, -1]),
  (2, [-1, 0, -1, 0, 0, 0, -1, 0]),
  (2, [-1, 0, 0, 0, 1, 0, -1, 0]),
  (-4, [-1, 0, 0, 0, 0, 0, -1, 0]),
  (-1, [-1, 0, 1, 0, 0, 1, -1, -1]),
  (2, [-1, 0, 1, 0, 0, 0, -1, 0]),
  (1, [-1, 1, -2, 1, 0, 1, -1, 1]),
  (1, [-1, 1, -2, 1, 0, -1, 1, 1]),
  (-2, [-1, 1, -2, 1, 0, 0, 0, 1]),
  (4, [-1, 1, 0, 0, 0, 0, 0, 1]),
  (1, [-1, 1, 2, -1, 0, 1, 1, 1]),
  (1, [-1, 1, 2, -1, 0, -1, -1, 1]),
  (-2, [-1, 1, 2, -1, 0, 0, 0, 1]),
  (1, [0, -1, -1, -1, 0, 0, 1, -1]),
  (2, [0, -1, -1, 1, 0, -1, 0, 0]),
  (-2, [0, -1, -1, 1, 0, 0, 1, -1]),
  (-2, [0, -1, 0, 0, 0, -1, 1, -1]),
  (2, [0, -1, 0, 0, 0, 0, 1, -1]),
  (-2, [0, -1, 1, -1, 0, 0, 1, -1]),
  (1, [0, -1, 1, 1, 0, 0, 1, -1])]

structure M where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
deriving Inhabited

def encode (g : M) := ((g.a*11 + g.b)*11 + g.c)*11 + g.d
def negF (x : Nat) := (11-x)%11
def canon (g : M) := min (encode g) (encode ⟨negF g.a, negF g.b, negF g.c, negF g.d⟩)
def prod (g h : M) : M :=
  ⟨(g.a*h.a+g.b*h.c)%11,(g.a*h.b+g.b*h.d)%11,
   (g.c*h.a+g.d*h.c)%11,(g.c*h.b+g.d*h.d)%11⟩
def invM (g : M) : M := ⟨g.d,negF g.b,negF g.c,g.a⟩
def groupEls : List M := (List.range 14641).filterMap fun i =>
  let g : M := ⟨i/1331,i/121%11,i/11%11,i%11⟩
  if (g.a*g.d+121-g.b*g.c)%11 == 1 && canon g == i then some g else none

abbrev Op := List (Int × M)
def reduceAt (r : Int) (rows : List Row) : Op := rows.map fun (w,l) =>
  let atIdx := fun (i : Nat) => ((l[i]! + r*l[i+1]!)%11).toNat
  (w, ⟨atIdx 0,atIdx 2,atIdx 4,atIdx 6⟩)
def oddPart : Op := reduceAt 4 w36 ++ (reduceAt 8 w36).map fun (w,g) => (-w,g)

-- Degree-ten cuspidal character with trace -2 at the involution.
def chi (g : M) : Int :=
  let t := (g.a+g.d)%11
  if canon g == 1332 then 10
  else if t == 2 || t == 9 then -1
  else if t == 0 then -2
  else if [0,1,3,4,5,9].contains ((t*t+7)%11) then 0 else 1

def zeroVec := Array.replicate 14641 (0 : Int)
def convolve (v : Array Int) (op : Op) : Array Int := Id.run do
  let mut y := zeroVec
  for g in groupEls do
    let x := v[encode g]!
    if x != 0 then
      for (w,h) in op do
        let k := canon (prod g h)
        y := y.modify k (· + x*w)
  return y

-- Newton coefficients of the sum of Gram operators B* B.
def gramCoeffs (ops : List Op) : List Int := Id.run do
  let mut v := zeroVec.set! 1332 1
  let mut traces : List Int := []
  let mut coeffs : List Int := [1]
  for k in List.range 10 do
    let mut y := zeroVec
    for op in ops do
      let z := convolve (convolve v (op.map fun (w,g) => (w,invM g))) op
      for g in groupEls do
        let i := encode g
        y := y.modify i (· + z[i]!)
    v := y
    traces := (groupEls.foldl (fun s g => s + chi g * v[encode g]!) 0) :: traces
    let c := -((List.zipWith (· * ·) coeffs traces).foldl (· + ·) 0) / (Int.ofNat (k+1))
    coeffs := coeffs ++ [c]
  return coeffs

def lastDegree (cs : List Int) := ((List.range cs.length).filter fun i => cs[i]! != 0).getLast!
def degrees := ([ [reduceAt 4 w28], [oddPart], [reduceAt 4 w28, oddPart],
                  [reduceAt 4 w36] ] : List (List Op)).map (fun ops => lastDegree (gramCoeffs ops))
-- A full-rank sum of the two positive Gram operators certifies disjoint kernels.
theorem traceMinusTwoCertificate : degrees = [8, 8, 10, 10] := by native_decide
end Cuspidal11

