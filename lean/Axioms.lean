import Unimodular
open Unimodular
-- Axioms used by each theorem: only Lean's standard axioms (propext, Classical.choice, Quot.sound) may appear.
#print axioms Unimodular.Order2.D5_H2_plus
#print axioms Unimodular.Order2.D5_H2_minus
#print axioms Unimodular.Order2.D5_H3_nonmanin
#print axioms Unimodular.Order2.D5_H3_fullcusp
#print axioms Unimodular.Order2.D2_H3_plus
#print axioms Unimodular.Order2.D2_H3_minus
#print axioms Unimodular.Order2.D3_H4_plus
#print axioms Unimodular.Order2.D3_H4_minus
#print axioms Unimodular.Order2.V_is_U3
#print axioms Unimodular.Order2.manin_factorization
#print axioms Unimodular.E8.gram_det_one
#print axioms Unimodular.E8.gram_pos_def
#print axioms Unimodular.sort_perm
-- After `lake build Unimodular.Order3Plus` and `lake build Unimodular.Order3Minus` (one at a time), also:
-- #print axioms Unimodular.Order3.D5_H12_plus   and   #print axioms Unimodular.Order3.D5_H12_minus

-- Negative tests: each of the four checks below must print `false`.
-- (1) A tampered certificate: the first coefficient of the H = 2, ε = +1 certificate is changed by 1.
def bad := match Data.D5H2plus with | (w, g) :: r => (w + 1, g) :: r | [] => []
#eval momentsVanish QQ5 2 1 bad Data.D5H2plus_witness
-- (2) The wrong order: the H = 2 certificate does not vanish to order 3.
#eval momentsVanish QQ5 3 1 Data.D5H2plus Data.D5H2plus_witness
-- (3) The wrong sign: the ε = +1 certificate checked with ε = -1.
#eval momentsVanish QQ5 2 (-1) Data.D5H2plus Data.D5H2plus_witness
-- (4) The Manin factorization with the wrong sign: the theorem `manin_factorization` uses `terms (-1)`.
#eval normalForm (gmul QQ5 Order2.maninFactor Data.ManinB) == normalForm (terms 1 Data.D5H2minus)

-- The E8 Gram matrix (Proposition 2.4), for inspection.
#eval E8.gram
