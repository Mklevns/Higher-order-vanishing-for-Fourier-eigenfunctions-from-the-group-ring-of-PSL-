/-
  Exact arithmetic in O_K = Z[ω] for a real quadratic field, and a sort with a proved permutation property.

  An element x + y·ω is stored as `Q.mk x y`. The ring is fixed by ω² = P + R·ω:
    Q(√5): ω = φ = (1+√5)/2, ω² = 1 + ω      (P, R) = (1, 1)
    Q(√2): ω = √2,           ω² = 2          (P, R) = (2, 0)
    Q(√3): ω = √3,           ω² = 3          (P, R) = (3, 0)
  Everything here is computable and is evaluated by the Lean kernel (`decide +kernel`), with no `native_decide`.
-/
namespace Unimodular

structure Q where
  x : Int
  y : Int

namespace Q
def add (a b : Q) : Q := ⟨a.x + b.x, a.y + b.y⟩
def neg (a : Q) : Q := ⟨-a.x, -a.y⟩
def sub (a b : Q) : Q := add a (neg b)
/-- multiplication with ω² = P + R ω -/
def mul (P R : Int) (a b : Q) : Q :=
  ⟨a.x * b.x + P * a.y * b.y, a.x * b.y + a.y * b.x + R * a.y * b.y⟩
def beq (a b : Q) : Bool := a.x == b.x && a.y == b.y
def isZero (a : Q) : Bool := a.x == 0 && a.y == 0
def one : Q := ⟨1, 0⟩
def zero : Q := ⟨0, 0⟩
end Q

/-- The ring O_K, with its embedding data. `half = true` means ω = (1+√D)/2, else ω = √D. -/
structure Ring where
  D : Int
  P : Int
  R : Int
  half : Bool

def Ring.mul (K : Ring) := Q.mul K.P K.R

def QQ5 : Ring := ⟨5, 1, 1, true⟩
def QQ2 : Ring := ⟨2, 2, 0, false⟩
def QQ3 : Ring := ⟨3, 3, 0, false⟩

/-- `a·√D ≤ b`, decided exactly. -/
def leSqrt (D a b : Int) : Bool :=
  if a ≤ 0 then (if 0 ≤ b then true else decide (b * b ≤ D * a * a))
  else (if b < 0 then false else decide (D * a * a ≤ b * b))

/-- Both real embeddings of z = x + y ω have absolute value at most H. -/
def Ring.inBox (K : Ring) (H : Int) (z : Q) : Bool :=
  if K.half then
    -- σ(z) = (2x + y ± y√D)/2 ; need -2H ≤ 2x + y ± y√D ≤ 2H
    let lo := -2 * H - 2 * z.x - z.y
    let hi := 2 * H - 2 * z.x - z.y
    leSqrt K.D z.y hi && leSqrt K.D (-z.y) hi && leSqrt K.D (-z.y) (-lo) && leSqrt K.D z.y (-lo)
  else
    -- σ(z) = x ± y√D ; need -H ≤ x ± y√D ≤ H
    let lo := -H - z.x
    let hi := H - z.x
    leSqrt K.D z.y hi && leSqrt K.D (-z.y) hi && leSqrt K.D (-z.y) (-lo) && leSqrt K.D z.y (-lo)

/-! ### A merge sort, structurally recursive on fuel, with a proved permutation property -/

section Sorting
variable {α : Type} (le : α → α → Bool)

def merge : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | n + 1, x :: xs, y :: ys =>
      if le x y then x :: merge n xs (y :: ys) else y :: merge n (x :: xs) ys

def split : List α → List α × List α
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: r => let p := split r; (x :: p.1, y :: p.2)

def msort : Nat → List α → List α
  | 0, l => l
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | n + 1, x :: y :: r =>
      let p := split (x :: y :: r)
      merge le (r.length + 2) (msort n p.1) (msort n p.2)

def sort (l : List α) : List α := msort le l.length l

theorem merge_perm : ∀ (n : Nat) (xs ys : List α), List.Perm (merge le n xs ys) (xs ++ ys)
  | 0, xs, ys => by simp [merge]
  | _ + 1, [], ys => by simp [merge]
  | _ + 1, x :: xs, [] => by simp [merge]
  | n + 1, x :: xs, y :: ys => by
      simp only [merge]
      split
      · exact (merge_perm n xs (y :: ys)).cons x
      · have h := (merge_perm n (x :: xs) ys).cons y
        exact h.trans (List.perm_middle).symm

theorem split_perm : ∀ (l : List α), List.Perm ((split l).1 ++ (split l).2) l
  | [] => by simp [split]
  | [x] => by simp [split]
  | x :: y :: r => by
      simp only [split, List.cons_append]
      have h := split_perm r
      exact ((List.perm_middle).trans (h.cons y)).cons x

theorem msort_perm : ∀ (n : Nat) (l : List α), List.Perm (msort le n l) l
  | 0, l => by simp [msort]
  | _ + 1, [] => by simp [msort]
  | _ + 1, [x] => by simp [msort]
  | n + 1, x :: y :: r => by
      simp only [msort]
      refine (merge_perm le _ _ _).trans ?_
      exact ((msort_perm n _).append (msort_perm n _)).trans (split_perm (x :: y :: r))

/-- The sort only reorders: no element is lost or duplicated. -/
theorem sort_perm (l : List α) : List.Perm (sort le l) l := msort_perm le _ l

end Sorting

/-- Group consecutive elements with equal keys into runs. Runs only ever contain equal keys. -/
def runs {α : Type} (eq : α → α → Bool) : List α → List (List α)
  | [] => []
  | x :: rest =>
      match runs eq rest with
      | (h :: t) :: rs => if eq x h then (x :: h :: t) :: rs else [x] :: (h :: t) :: rs
      | rs => [x] :: rs

end Unimodular
