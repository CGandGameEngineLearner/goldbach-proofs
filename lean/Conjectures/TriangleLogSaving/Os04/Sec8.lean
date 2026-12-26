import Mathlib
import Conjectures.TriangleLogSaving.Os04.Probe

namespace F.Probe
open Finset
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 65536 in
theorem sec4724 : (List.range 53).all (fun j => screen (4724+j)) = true := by decide +kernel
end F.Probe
