import Conjectures.TriangleLogSaving.Gv01.VReady
import Conjectures.TriangleLogSaving.Gv01.VLink
import Conjectures.TriangleLogSaving.Gv01.VRecords
namespace GV01

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem linked_full : linked records xBits yBits (central xBits yBits) = true := by
  decide +kernel

theorem all_checks : ∀ d, (central xBits yBits).testBit d = true → inspectOne xBits yBits d = true :=
  linked_ok record_ok linked_full

end GV01
