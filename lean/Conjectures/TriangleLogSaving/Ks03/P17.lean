import Mathlib
import Conjectures.TriangleLogSaving.Ks03.P13

namespace InteriorRank
set_option maxRecDepth 16384 in
set_option maxHeartbeats 112000000 in
lemma packed17 : run 173 3 = true := by decide +kernel
end InteriorRank
