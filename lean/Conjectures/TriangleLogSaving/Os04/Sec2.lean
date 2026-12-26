import Mathlib
import Conjectures.TriangleLogSaving.Os04.Probe

namespace F.Probe
open Finset
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 65536 in
theorem sec2304 : (List.range 320).all (fun j => screen (2304+j)) = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 65536 in
theorem sec2624 : (List.range 320).all (fun j => screen (2624+j)) = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 65536 in
theorem sec2944 : (List.range 320).all (fun j => screen (2944+j)) = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 65536 in
theorem sec3264 : (List.range 192).all (fun j => screen (3264+j)) = true := by decide +kernel
end F.Probe
