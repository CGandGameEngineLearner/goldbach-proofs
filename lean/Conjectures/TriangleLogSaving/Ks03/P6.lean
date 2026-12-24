import Mathlib
import Conjectures.TriangleLogSaving.Ks03.P2

namespace InteriorRank
set_option maxRecDepth 16384 in
set_option maxHeartbeats 112000000 in
lemma packed6 : run 6 2 = true := by decide +kernel
end InteriorRank
