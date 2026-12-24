import Mathlib
import Conjectures.TriangleLogSaving.Kb01.Check12

namespace PrefixRank

/- First row indices 17 through 18. Check the rectangular determinants
   for all 88 touching pairs starting here and verify the exceptional supports. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma batch13 : run 17 2 = true := by decide +kernel

lemma segment13 : Segment 9 19 := cover_next segment12 batch13

end PrefixRank
