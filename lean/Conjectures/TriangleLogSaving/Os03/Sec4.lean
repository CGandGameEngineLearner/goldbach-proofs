import Mathlib
import Conjectures.TriangleLogSaving.Os03.Probe

namespace F.Probe
open Finset
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 65536 in
theorem sec4224 : (List.range 288).all (fun j => screen (4224+j)) = true := by decide +kernel
end F.Probe
