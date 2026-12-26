import Conjectures.TriangleLogSaving.Ol02.Packed

namespace Slice
set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma segment21 : block 0 3 90 92 := by decide +kernel
end Slice

namespace Slice
set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma segment39 : block 3 0 90 92 := by decide +kernel
end Slice
