import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Matrix52

namespace RepairFamily
open Finset Extra
open JRSeven (D)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
lemma marks75 : Sound 75 := by unfold Sound;decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
lemma sums75 : solid 75 := by unfold solid;decide +kernel

end RepairFamily
