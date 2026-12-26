import Mathlib
import Conjectures.TriangleLogSaving.Os04.Guide

namespace F.Request
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 65536 in
theorem pass5 : segment 5 = true := by decide +kernel
end F.Request
