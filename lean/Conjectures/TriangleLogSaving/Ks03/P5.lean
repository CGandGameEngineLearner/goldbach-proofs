import Mathlib
import Conjectures.TriangleLogSaving.Ks03.P1

namespace InteriorRank
set_option maxRecDepth 16384 in
set_option maxHeartbeats 112000000 in
lemma packed5 : run 5 1 = true := by decide +kernel
end InteriorRank
