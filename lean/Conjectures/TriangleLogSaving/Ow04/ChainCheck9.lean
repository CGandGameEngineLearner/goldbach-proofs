import Conjectures.TriangleLogSaving.Ow04.ChainData

namespace OWFixed.Meet

set_option maxRecDepth 16384 in
set_option maxHeartbeats 62000000 in
theorem pass1130 : check 1130 12 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 62000000 in
theorem pass1142 : check 1142 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 62000000 in
theorem pass1152 : check 1152 21 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 62000000 in
theorem pass1173 : check 1173 23 = true := by decide +kernel

end OWFixed.Meet
