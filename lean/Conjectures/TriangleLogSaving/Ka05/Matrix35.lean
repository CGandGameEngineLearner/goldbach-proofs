import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Matrix33

namespace RepairFamily
open Finset Extra
open JRSeven (D)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
lemma marks35 : Sound 35 := by unfold Sound;decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
lemma sums35 : solid 35 := by unfold solid;decide +kernel

end RepairFamily
