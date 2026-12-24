import Mathlib
import Conjectures.TriangleLogSaving.Ks03.P5

namespace InteriorRank
set_option maxRecDepth 16384 in
set_option maxHeartbeats 112000000 in
lemma packed9 : run 17 52 = true := by decide +kernel
end InteriorRank
