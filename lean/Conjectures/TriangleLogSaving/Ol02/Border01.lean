import Conjectures.TriangleLogSaving.Ol02.Strips

namespace Paired

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma widePart4 : pass4 0 240 64 240 2425 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma widePart5 : pass4 0 304 66 304 2361 = true := by decide +kernel

end Paired

namespace Paired

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma widePart26 : pass4 1 241 60 301 647 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma widePart27 : pass4 1 301 245 546 402 = true := by decide +kernel

end Paired
