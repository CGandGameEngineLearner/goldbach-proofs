import Mathlib
import Conjectures.TriangleLogSaving.Os03.Probe

namespace F.Probe
open Finset
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 65536 in
theorem sec0 : (List.range 320).all (fun j => screen (0+j)) = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 65536 in
theorem sec320 : (List.range 320).all (fun j => screen (320+j)) = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 65536 in
theorem sec640 : (List.range 320).all (fun j => screen (640+j)) = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 65536 in
theorem sec960 : (List.range 192).all (fun j => screen (960+j)) = true := by decide +kernel
end F.Probe
