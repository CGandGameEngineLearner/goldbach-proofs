import Conjectures.TriangleLogSaving.On05.Scan

namespace ON05
open Finset OA07Frame OF04 OF05 OF03

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem scan_pos : scan true = (401,true) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem scan_good : scan false = (399,true) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem extras_ok : ∀ t : Bool, extraTest t = true := by decide +kernel

theorem scan_ok (t : Bool) : scan t = (freeCount t,true) := by
  cases t
  · exact scan_good
  · exact scan_pos

end ON05
