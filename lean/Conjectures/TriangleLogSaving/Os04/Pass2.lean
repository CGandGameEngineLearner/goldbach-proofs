import Mathlib
import Conjectures.TriangleLogSaving.Os04.Guide

namespace F.Request
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 65536 in
theorem pass2 : segment 2 = true := by decide +kernel
end F.Request
