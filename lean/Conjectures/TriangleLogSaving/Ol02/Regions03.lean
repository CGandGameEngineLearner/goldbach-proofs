import Conjectures.TriangleLogSaving.Ol02.Packed

namespace Slice
set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma segment18 : block 0 3 83 86 := by decide +kernel
end Slice

namespace Slice
set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma segment0 : block 0 0 2 20 := by decide +kernel
end Slice
