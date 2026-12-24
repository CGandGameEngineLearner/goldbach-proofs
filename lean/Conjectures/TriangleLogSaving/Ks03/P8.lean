import Mathlib
import Conjectures.TriangleLogSaving.Ks03.P4

namespace InteriorRank
set_option maxRecDepth 16384 in
set_option maxHeartbeats 112000000 in
lemma packed8 : run 11 6 = true := by decide +kernel
end InteriorRank
