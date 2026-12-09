/- Theorem B: a third-order vanishing element at H = 12 over Q(√5), ε = (-1), checked by the Lean kernel. -/
import Unimodular.Data.D5H12minus

namespace Unimodular.Order3
open Unimodular.Data

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem D5_H12_minus : momentsVanish QQ5 3 (-1) D5H12minus D5H12minus_witness = true := by decide +kernel

end Unimodular.Order3
