import Conjectures.TriangleLogSaving.Ol02.Packed

namespace Slice
set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma segment1 : block 0 0 20 27 := by decide +kernel
end Slice

namespace Slice
set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma segment41 : block 4 0 93 106 := by decide +kernel
end Slice
