import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Matrix75

namespace RepairFamily
open Finset Extra
open JRSeven (D)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
lemma marks78 : Sound 78 := by unfold Sound;decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
lemma sums78 : solid 78 := by unfold solid;decide +kernel

end RepairFamily
