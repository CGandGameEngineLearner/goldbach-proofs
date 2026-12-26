import Mathlib
import Conjectures.TriangleLogSaving.Os03.Guide

namespace F.Request
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 65536 in
theorem pass1 : segment 1 = true := by decide +kernel
end F.Request
