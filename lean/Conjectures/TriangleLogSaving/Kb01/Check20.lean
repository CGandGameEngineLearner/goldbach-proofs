import Mathlib
import Conjectures.TriangleLogSaving.Kb01.Check19

namespace PrefixRank

/- First row indices 81 through 97. Check the rectangular determinants
   for all 93 touching pairs starting here and verify the exceptional supports. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma batch20 : run 81 17 = true := by decide +kernel

lemma segment20 : Segment 23 98 := cover_next segment19 batch20

end PrefixRank
