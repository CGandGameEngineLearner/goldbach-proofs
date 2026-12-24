import Mathlib
import Conjectures.TriangleLogSaving.Ks03.Certificate

namespace InteriorRank
set_option maxRecDepth 16384 in
set_option maxHeartbeats 112000000 in
lemma packed2 : run 2 1 = true := by decide +kernel
end InteriorRank
