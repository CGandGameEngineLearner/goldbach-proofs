import Mathlib
import Conjectures.TriangleLogSaving.Os04.Probe

namespace F.Probe
open Finset
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 65536 in
theorem sec3456 : (List.range 320).all (fun j => screen (3456+j)) = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 65536 in
theorem sec3776 : (List.range 320).all (fun j => screen (3776+j)) = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 65536 in
theorem sec4096 : (List.range 128).all (fun j => screen (4096+j)) = true := by decide +kernel
end F.Probe
