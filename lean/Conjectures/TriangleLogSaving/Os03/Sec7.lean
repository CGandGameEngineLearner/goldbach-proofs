import Mathlib
import Conjectures.TriangleLogSaving.Os03.Probe

namespace F.Probe
open Finset
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 65536 in
theorem sec4672 : (List.range 52).all (fun j => screen (4672+j)) = true := by decide +kernel
end F.Probe
