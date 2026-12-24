import Mathlib
import Conjectures.TriangleLogSaving.Ks03.P6

namespace InteriorRank
set_option maxRecDepth 16384 in
set_option maxHeartbeats 112000000 in
lemma packed10 : run 69 20 = true := by decide +kernel
end InteriorRank
