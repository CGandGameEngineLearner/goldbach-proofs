import Mathlib
import Conjectures.TriangleLogSaving.Kb01.Check3

namespace PrefixRank

/- First row indices 4 through 4. Check the rectangular determinants
   for all 59 touching pairs starting here and verify the exceptional supports. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma batch4 : run 4 1 = true := by decide +kernel

lemma segment4 : Segment 0 5 := cover_next segment3 batch4

end PrefixRank
