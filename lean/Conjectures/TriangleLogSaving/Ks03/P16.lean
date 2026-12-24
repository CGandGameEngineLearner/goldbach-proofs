import Mathlib
import Conjectures.TriangleLogSaving.Ks03.P12

namespace InteriorRank
set_option maxRecDepth 16384 in
set_option maxHeartbeats 112000000 in
lemma packed16 : run 168 5 = true := by decide +kernel
end InteriorRank
