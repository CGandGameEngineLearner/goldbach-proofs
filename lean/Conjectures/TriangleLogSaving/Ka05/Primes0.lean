import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Masks

namespace RepairFamily
open Finset Extra
open JRSeven (D)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 65000000 in
lemma parity28 : maskAt 28 := by unfold maskAt;decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 65000000 in
lemma parity29 : maskAt 29 := by unfold maskAt;decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 65000000 in
lemma parity30 : maskAt 30 := by unfold maskAt;decide +kernel

end RepairFamily
