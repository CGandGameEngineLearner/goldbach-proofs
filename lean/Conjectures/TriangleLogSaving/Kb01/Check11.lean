import Mathlib
import Conjectures.TriangleLogSaving.Kb01.Check10

namespace PrefixRank

/- First row indices 13 through 14. Check the rectangular determinants
   for all 93 touching pairs starting here and verify the exceptional supports. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma batch11 : run 13 2 = true := by decide +kernel

lemma segment11 : Segment 9 15 := cover_next segment10 batch11

end PrefixRank
