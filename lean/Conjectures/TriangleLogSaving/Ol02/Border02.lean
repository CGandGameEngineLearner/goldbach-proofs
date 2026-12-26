import Conjectures.TriangleLogSaving.Ol02.Strips

namespace Paired

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma wide0 : pass4 0 0 58 0 2665 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma wide1 : pass4 0 58 59 58 2607 = true := by decide +kernel

end Paired

namespace Paired

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma widePart28 : pass4 1 546 216 762 186 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma widePart29 : pass4 2 0 388 546 402 = true := by decide +kernel

end Paired
