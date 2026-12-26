import Mathlib
import Conjectures.TriangleLogSaving.Os03.Probe

namespace F.Probe
open Finset
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 65536 in
theorem sec1152 : (List.range 320).all (fun j => screen (1152+j)) = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 65536 in
theorem sec1472 : (List.range 320).all (fun j => screen (1472+j)) = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 65536 in
theorem sec1792 : (List.range 320).all (fun j => screen (1792+j)) = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 65536 in
theorem sec2112 : (List.range 192).all (fun j => screen (2112+j)) = true := by decide +kernel
end F.Probe
