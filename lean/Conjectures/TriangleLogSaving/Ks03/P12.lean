import Mathlib
import Conjectures.TriangleLogSaving.Ks03.P8

namespace InteriorRank
set_option maxRecDepth 16384 in
set_option maxHeartbeats 112000000 in
lemma packed12 : run 99 18 = true := by decide +kernel
end InteriorRank
