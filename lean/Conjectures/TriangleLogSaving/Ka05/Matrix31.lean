import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Matrix30

namespace RepairFamily
open Finset Extra
open JRSeven (D)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
lemma marks31 : Sound 31 := by unfold Sound;decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
lemma sums31 : solid 31 := by unfold solid;decide +kernel

end RepairFamily
