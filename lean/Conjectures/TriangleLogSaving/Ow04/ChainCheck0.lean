import Conjectures.TriangleLogSaving.Ow04.ChainData

namespace OWFixed.Meet

set_option maxRecDepth 16384 in
set_option maxHeartbeats 62000000 in
theorem pass0 : check 0 34 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 62000000 in
theorem pass34 : check 34 33 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 62000000 in
theorem pass67 : check 67 31 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 62000000 in
theorem pass98 : check 98 33 = true := by decide +kernel

end OWFixed.Meet
