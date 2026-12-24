import Mathlib
import Conjectures.TriangleLogSaving.Kb01.Check20

namespace PrefixRank

/- First row indices 98 through 114. Check the rectangular determinants
   for all 92 touching pairs starting here and verify the exceptional supports. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma batch21 : run 98 17 = true := by decide +kernel

lemma segment21 : Segment 23 115 := cover_next segment20 batch21

end PrefixRank
