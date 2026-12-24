import Mathlib
import Conjectures.TriangleLogSaving.Kb01.Check4

namespace PrefixRank

/- First row indices 5 through 5. Check the rectangular determinants
   for all 58 touching pairs starting here and verify the exceptional supports. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma batch5 : run 5 1 = true := by decide +kernel

lemma segment5 : Segment 0 6 := cover_next segment4 batch5

end PrefixRank
