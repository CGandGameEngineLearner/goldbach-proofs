import Mathlib
import Conjectures.TriangleLogSaving.Od04.Data

/- CheckedD -/

namespace Reed
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem firstPass0 : firstTest 0 = true := by
  decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem lastPass0 : lastTest 0 = true := by
  decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem firstPass1 : firstTest 1 = true := by
  decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem lastPass1 : lastTest 1 = true := by
  decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem firstPass2 : firstTest 2 = true := by
  decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem lastPass2 : lastTest 2 = true := by
  decide +kernel

end Reed

/- NumbersD -/

namespace Reed
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 65536 in
theorem countThird : (pairsD.filter fun q => yesD 2 q.1 q.2).length = 666 := by
  decide +kernel
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 65536 in
theorem countAll : (pairsD.filter fun q => allD q.1 q.2).length = 145 := by
  decide +kernel
end Reed
