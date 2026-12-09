/-
  The icosian ring with q(x) = μ · nrd(x), μ = 2φ/√5, is the E8 lattice (Proposition 2.4).

  Quaternion coordinates are elements (x + y√5)/4 of Q(√5), stored as ⟨x, y⟩ (`Q` read in the basis 1, √5).
  The lattice is the ℤ-span of the 120 unit icosians. We check, all in exact integer arithmetic:
    * every unit icosian has reduced norm 1;
    * the 8 chosen basis vectors are unit icosians, and every unit icosian is an integer combination of them
      (so the basis spans exactly the icosian ring);
    * the Gram matrix G_ij = Tr_{K/ℚ}(μ ⟨b_i, b_j⟩) is integral with even diagonal, det G = 1,
      and every leading principal minor is positive (Sylvester: positive definite).
  Even + unimodular + positive definite + rank 8 ⇒ E8.
  With ⟨x, y⟩ = (P + Q√5)/16 and μ = 1 + √5/5:  Tr(μ (P + Q√5)/16) = (P + Q)/8.
-/
import Unimodular.Data.Icosian

namespace Unimodular.E8
open Unimodular.Data

/-- product in ℤ[√5] -/
def m5 (a b : Q) : Q := ⟨a.x * b.x + 5 * a.y * b.y, a.x * b.y + a.y * b.x⟩

def dot (u v : List Q) : Q := (u.zip v).foldl (fun acc p => Q.add acc (m5 p.1 p.2)) Q.zero

/-- 8 · Tr(μ ⟨u, v⟩) -/
def tr8 (u v : List Q) : Int := (dot u v).x + (dot u v).y

def gram : List (List Int) := icosianBasis.map fun u => icosianBasis.map fun v => tr8 u v / 8

def gramIntegral : Bool := icosianBasis.all fun u => icosianBasis.all fun v => tr8 u v % 8 == 0

def gramEven : Bool := icosianBasis.all fun u => (tr8 u u / 8) % 2 == 0

/-- determinant by cofactor expansion along the first row (the definition, no division) -/
def det : Nat → List (List Int) → Int
  | 0, _ => 1
  | _ + 1, [] => 1
  | n + 1, r :: rs =>
      ((List.range r.length).zip r).foldl (fun acc p =>
        let minor := rs.map fun row => row.eraseIdx p.1
        acc + (if p.1 % 2 == 0 then 1 else -1) * p.2 * det n minor) 0

def leading (k : Nat) (M : List (List Int)) : List (List Int) := (M.take k).map (·.take k)

def unitsNormOne : Bool := icosianUnits.all fun u => (dot u u).beq ⟨16, 0⟩

def basisAreUnits : Bool := icosianBasis.all fun b => icosianUnits.any fun u => (u.zip b).all fun p => p.1.beq p.2

/-- Σ a_i b_i, coordinatewise -/
def comb (a : List Int) : List Q :=
  (a.zip icosianBasis).foldl (fun acc p => (acc.zip p.2).map fun q => Q.add q.1 ⟨p.1 * q.2.x, p.1 * q.2.y⟩)
    [Q.zero, Q.zero, Q.zero, Q.zero]

def unitsInSpan : Bool :=
  icosianUnits.length == 120 && icosianCoords.length == 120 &&
  (icosianUnits.zip icosianCoords).all fun p => ((comb p.2).zip p.1).all fun q => q.1.beq q.2

theorem units_norm_one : unitsNormOne = true := by decide +kernel
theorem basis_spans_icosians : basisAreUnits = true ∧ unitsInSpan = true := by decide +kernel
theorem gram_integral_even : gramIntegral = true ∧ gramEven = true := by decide +kernel
theorem gram_det_one : det 8 gram = 1 := by decide +kernel
theorem gram_pos_def : (List.range 8).all (fun k => decide (0 < det (k + 1) (leading (k + 1) gram))) = true := by
  decide +kernel

end Unimodular.E8
