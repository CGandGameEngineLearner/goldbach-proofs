import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Common

namespace RepairFamily
open Finset Extra
open JRSeven (D)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
lemma marks29 : Sound 29 := by unfold Sound;decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
lemma sums29 : solid 29 := by unfold solid;decide +kernel

end RepairFamily
