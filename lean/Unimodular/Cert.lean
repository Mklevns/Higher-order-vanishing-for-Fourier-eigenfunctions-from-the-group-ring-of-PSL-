/-
  Checkers for the group-ring certificates, written directly from the definitions in the paper.

  A certificate is a list of pairs (w, g) with w ∈ ℤ and g ∈ SL₂(O_K); it stands for
      X = Σ w · (g + ε · S g)   ∈ ℤ[PSL₂(O_K)],   S = [[0,-1],[1,0]].
  Such an X satisfies S X = ε X automatically (S² = -1 = 1 in PSL₂).

  `momentsVanish K m ε cert` checks: every listed g has det g = 1, and for every right coset Γ_∞ h
  (Γ_∞ = {±T^β}), writing each support element as h = T^β h₀ for a base point h₀ of the coset, the moments
      Σ w · x^i y^j   (β = x + y ω,  i + j ≤ m - 1)
  vanish. By the moment lemma (Lemma 2.1 of the paper) this is X ∈ I(N)^m.

  How the cosets are formed: the 2·|cert| terms are put in order by bottom row with a merge sort that is
  *proved* to be a permutation (`sort_perm`), cut into runs of equal bottom row (`runs`), and the moments of
  every run are required to vanish about the run's first element. This is sound whether or not the sort
  actually sorts: a coset split into several runs has vanishing total moments, because the space of
  polynomials of degree ≤ m-1 in β is invariant under translation β ↦ β + β₀, so vanishing about any base point
  is the same condition. Every term h is checked to equal T^β h₀ exactly, with β ∈ O_K.
-/
import Unimodular.Basic

namespace Unimodular

structure Mat where
  a : Q
  b : Q
  c : Q
  d : Q

namespace Mat
def neg (m : Mat) : Mat := ⟨m.a.neg, m.b.neg, m.c.neg, m.d.neg⟩
def beq (m n : Mat) : Bool := m.a.beq n.a && m.b.beq n.b && m.c.beq n.c && m.d.beq n.d
/-- S · g for S = [[0,-1],[1,0]]. -/
def S (m : Mat) : Mat := ⟨m.c.neg, m.d.neg, m.a, m.b⟩
def det (K : Ring) (m : Mat) : Q := Q.sub (K.mul m.a m.d) (K.mul m.b m.c)
def mul (K : Ring) (m n : Mat) : Mat :=
  ⟨Q.add (K.mul m.a n.a) (K.mul m.b n.c), Q.add (K.mul m.a n.b) (K.mul m.b n.d),
   Q.add (K.mul m.c n.a) (K.mul m.d n.c), Q.add (K.mul m.c n.b) (K.mul m.d n.d)⟩
/-- Sign normalisation in PSL₂: the first nonzero of (c.x, c.y, d.x, d.y, a.x, a.y, b.x, b.y) is made positive. -/
def canon (m : Mat) : Mat :=
  let l := [m.c.x, m.c.y, m.d.x, m.d.y, m.a.x, m.a.y, m.b.x, m.b.y]
  match l.find? (· != 0) with
  | some v => if v < 0 then m.neg else m
  | none => m
/-- lexicographic order on a list of integers -/
def lexLe : List Int → List Int → Bool
  | [], _ => true
  | _, [] => false
  | x :: xs, y :: ys => if x < y then true else if x == y then lexLe xs ys else false
def bottom (m : Mat) : List Int := [m.c.x, m.c.y, m.d.x, m.d.y]
def all (m : Mat) : List Int := [m.c.x, m.c.y, m.d.x, m.d.y, m.a.x, m.a.y, m.b.x, m.b.y]
end Mat

/-- Exact division in O_K: `x / y` if it lies in O_K. Uses y · ȳ = N(y), ȳ = (y.x + R y.y) - y.y ω. -/
def Ring.divExact (K : Ring) (x y : Q) : Option Q :=
  let n := y.x * y.x + K.R * y.x * y.y - K.P * y.y * y.y
  let num := K.mul x ⟨y.x + K.R * y.y, -y.y⟩
  if n == 0 then none
  else if num.x % n == 0 && num.y % n == 0 then some ⟨num.x / n, num.y / n⟩ else none

/-- The 2·|cert| terms (weight, canonical matrix) of X = Σ w (g + ε S g). -/
def terms (ε : Int) (cert : List (Int × Mat)) : List (Int × Mat) :=
  cert.flatMap fun p => [(p.1, p.2.canon), (ε * p.1, p.2.S.canon)]

/-- β with h = T^β h₀, checked exactly on both columns. -/
def beta (K : Ring) (h0 h : Mat) : Option Q :=
  let da := Q.sub h.a h0.a
  let db := Q.sub h.b h0.b
  let cand := if h.c.isZero then K.divExact db h.d else K.divExact da h.c
  match cand with
  | some β => if (K.mul β h.c).beq da && (K.mul β h.d).beq db then some β else none
  | none => none

/-- exponents (i, j) with i + j ≤ m - 1 -/
def monos (m : Nat) : List (Nat × Nat) :=
  (List.range m).flatMap fun i => (List.range (m - i)).map fun j => (i, j)

/-- All moments of one run vanish about its first element (and every element really is T^β h₀). -/
def runOk (K : Ring) (m : Nat) : List (Int × Mat) → Bool
  | [] => true
  | (w0, h0) :: rest =>
      let all := (w0, h0) :: rest
      let betas := all.map fun t => (t.1, beta K h0 t.2)
      if betas.any (fun p => p.2.isNone) then false
      else
        let bs := betas.map fun p => (p.1, p.2.getD Q.zero)
        (monos m).all fun ij =>
          (bs.foldl (fun acc p => acc + p.1 * p.2.x ^ ij.1 * p.2.y ^ ij.2) 0) == 0

def detsOk (K : Ring) (cert : List (Int × Mat)) : Bool :=
  cert.all fun p => (p.2.det K).beq Q.one

/-- Coset bookkeeping: sort the terms by bottom row (a proved permutation), cut into runs of equal bottom row. -/
def cosetRuns (ε : Int) (cert : List (Int × Mat)) : List (List (Int × Mat)) :=
  runs (fun s t => s.2.bottom == t.2.bottom) (sort (fun s t => Mat.lexLe s.2.bottom t.2.bottom) (terms ε cert))

/-- X ≠ 0, witnessed by a group element whose total coefficient in X is nonzero. -/
def coeffOf (ε : Int) (cert : List (Int × Mat)) (h : Mat) : Int :=
  ((terms ε cert).filter fun t => t.2.beq h.canon).foldl (fun acc t => acc + t.1) 0

/-- The full certificate check: det = 1, every coset's moments of order < m vanish, and X ≠ 0 (via `witness`). -/
def momentsVanish (K : Ring) (m : Nat) (ε : Int) (cert : List (Int × Mat)) (witness : Mat) : Bool :=
  detsOk K cert && (cosetRuns ε cert).all (runOk K m) && coeffOf ε cert witness != 0

/-! ### Equality in the group ring -/

/-- Normal form of a formal sum: sort (proved permutation), merge equal elements, drop zero coefficients.
  If two formal sums have the same normal form, they are equal (each step preserves the sum). -/
def normalForm (l : List (Int × Mat)) : List (Int × List Int) :=
  let s := sort (fun x y => Mat.lexLe x.2.all y.2.all) (l.map fun t => (t.1, t.2.canon))
  let rs := runs (fun x y => x.2.all == y.2.all) s
  (rs.filterMap fun r => match r with
    | [] => none
    | t :: _ => some ((r.foldl (fun acc u => acc + u.1) 0), t.2.all)).filter (·.1 != 0)

/-- product of two formal sums in ℤ[PSL₂(O_K)] -/
def gmul (K : Ring) (x y : List (Int × Mat)) : List (Int × Mat) :=
  x.flatMap fun s => y.map fun t => (s.1 * t.1, (Mat.mul K s.2 t.2).canon)

end Unimodular
