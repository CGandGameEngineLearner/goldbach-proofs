import Conjectures.TriangleLogSaving.Ol02.Strips

namespace Paired

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma widePart16 : pass4 0 1172 104 1172 1493 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma widePart17 : pass4 0 1276 112 1276 1389 = true := by decide +kernel

end Paired

namespace Paired

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma widePart24 : pass4 0 2538 127 2538 127 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma widePart25 : pass4 1 0 241 301 647 = true := by decide +kernel

end Paired
