import Mathlib
import Conjectures.TriangleLogSaving.Ks03.P11

namespace InteriorRank
set_option maxRecDepth 16384 in
set_option maxHeartbeats 112000000 in
lemma packed15 : run 145 23 = true := by decide +kernel
end InteriorRank
