import Mathlib
import Conjectures.TriangleLogSaving.Ks03.Certificate

namespace InteriorRank
set_option maxRecDepth 16384 in
set_option maxHeartbeats 112000000 in
lemma packed3 : run 3 1 = true := by decide +kernel
end InteriorRank
