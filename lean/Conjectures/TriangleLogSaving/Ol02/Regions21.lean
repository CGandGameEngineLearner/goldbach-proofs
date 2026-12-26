import Conjectures.TriangleLogSaving.Ol02.Packed

namespace Slice
set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma segment12 : block 0 3 65 68 := by decide +kernel
end Slice

namespace Slice
set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma segment7 : block 0 1 43 49 := by decide +kernel
end Slice
