/-
  Theorem A and the H = 3 certificates: second-order vanishing elements, checked by the Lean kernel.
  `momentsVanish K m ε cert w = true` means (see `Unimodular.Cert`): every g has det 1, X ≠ 0, and every coset's
  moments of degree ≤ m - 1 vanish, i.e. X = Σ w (g + ε S g) lies in I(N)^m ∩ (1 + ε S) R.
-/
import Unimodular.Data.D5H2plus
import Unimodular.Data.D5H2minus
import Unimodular.Data.D2H3plus
import Unimodular.Data.D2H3minus
import Unimodular.Data.D3H4plus
import Unimodular.Data.D3H4minus
import Unimodular.Data.D5H3nonmanin
import Unimodular.Data.D5H3fullcusp
import Unimodular.Data.ManinB

namespace Unimodular.Order2
open Unimodular.Data

/-- Q(√5), H = 2, ε = +1 and ε = -1 (Theorem A). -/
theorem D5_H2_plus : momentsVanish QQ5 2 1 D5H2plus D5H2plus_witness = true := by decide +kernel
theorem D5_H2_minus : momentsVanish QQ5 2 (-1) D5H2minus D5H2minus_witness = true := by decide +kernel
/-- Q(√5), H = 3: the non-Manin element W28 and the full-cuspidal element W36 (ε = -1). -/
theorem D5_H3_nonmanin : momentsVanish QQ5 2 (-1) D5H3nonmanin D5H3nonmanin_witness = true := by decide +kernel
theorem D5_H3_fullcusp : momentsVanish QQ5 2 (-1) D5H3fullcusp D5H3fullcusp_witness = true := by decide +kernel
/-- control fields Q(√2), H = 3 and Q(√3), H = 4 -/
theorem D2_H3_plus : momentsVanish QQ2 2 1 D2H3plus D2H3plus_witness = true := by decide +kernel
theorem D2_H3_minus : momentsVanish QQ2 2 (-1) D2H3minus D2H3minus_witness = true := by decide +kernel
theorem D3_H4_plus : momentsVanish QQ3 2 1 D3H4plus D3H4plus_witness = true := by decide +kernel
theorem D3_H4_minus : momentsVanish QQ3 2 (-1) D3H4minus D3H4minus_witness = true := by decide +kernel

/-! ### The Manin factorization X₋ = (1 - S)(1 + V + V²) B, V = S T⁻¹ (Theorem 5.1) -/

def one : Mat := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩
def Sm : Mat := ⟨⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩
def Tinv : Mat := ⟨⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩
def V : Mat := Mat.mul QQ5 Sm Tinv
/-- (1 - S)(1 + V + V²) -/
def maninFactor : List (Int × Mat) :=
  gmul QQ5 [(1, one), (-1, Sm)] [(1, one), (1, V), (1, Mat.mul QQ5 V V)]

theorem V_is_U3 : (V.canon).beq (Mat.canon ⟨⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩⟩) = true := by decide +kernel
theorem manin_factorization :
    normalForm (gmul QQ5 maninFactor ManinB) = normalForm (terms (-1) D5H2minus) := by decide +kernel

end Unimodular.Order2
