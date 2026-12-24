import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Matrix35

namespace RepairFamily
open Finset Extra
open JRSeven (D)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
lemma marks52 : Sound 52 := by unfold Sound;decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
lemma sums52 : solid 52 := by unfold solid;decide +kernel

end RepairFamily
