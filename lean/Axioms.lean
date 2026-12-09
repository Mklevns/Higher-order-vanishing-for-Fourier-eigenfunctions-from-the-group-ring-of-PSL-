import Unimodular
open Unimodular
#print axioms Unimodular.Order2.D5_H2_plus
#print axioms Unimodular.Order2.D5_H2_minus
#print axioms Unimodular.Order2.D5_H3_fullcusp
#print axioms Unimodular.Order2.manin_factorization
#print axioms Unimodular.E8.gram_det_one
#print axioms Unimodular.E8.gram_pos_def
#print axioms Unimodular.sort_perm
-- after `lake build Unimodular.Order3`, also: #print axioms Unimodular.Order3.D5_H12_plus (and _minus)
-- negative tests: tampering must make the checks fail
def bad := match Data.D5H2plus with | (w, g) :: r => (w + 1, g) :: r | [] => []
#eval momentsVanish QQ5 2 1 bad Data.D5H2plus_witness
#eval momentsVanish QQ5 3 1 Data.D5H2plus Data.D5H2plus_witness   -- order 3 should fail at H = 2
#eval momentsVanish QQ5 2 (-1) Data.D5H2plus Data.D5H2plus_witness -- wrong sign of eps
#eval normalForm (gmul QQ5 Order2.maninFactor Data.ManinB) == normalForm (terms 1 Data.D5H2minus)
#eval E8.gram
