import Mathlib
import Conjectures.TriangleLogSaving.Ks03.P7

namespace InteriorRank
set_option maxRecDepth 16384 in
set_option maxHeartbeats 112000000 in
lemma packed11 : run 89 10 = true := by decide +kernel
end InteriorRank
