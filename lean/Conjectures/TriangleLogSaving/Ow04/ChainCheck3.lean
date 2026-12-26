import Conjectures.TriangleLogSaving.Ow04.ChainData

namespace OWFixed.Meet

set_option maxRecDepth 16384 in
set_option maxHeartbeats 62000000 in
theorem pass345 : check 345 11 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 62000000 in
theorem pass356 : check 356 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 62000000 in
theorem pass366 : check 366 17 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 62000000 in
theorem pass383 : check 383 11 = true := by decide +kernel

end OWFixed.Meet
