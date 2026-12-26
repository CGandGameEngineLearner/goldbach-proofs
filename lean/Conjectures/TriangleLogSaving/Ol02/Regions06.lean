import Conjectures.TriangleLogSaving.Ol02.Packed

namespace Slice
set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma segment3 : block 0 0 32 36 := by decide +kernel
end Slice

namespace Slice
set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma segment29 : block 2 1 75 90 := by decide +kernel
end Slice
