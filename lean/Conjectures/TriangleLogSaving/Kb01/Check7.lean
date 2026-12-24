import Mathlib
import Conjectures.TriangleLogSaving.Kb01.Check6

namespace PrefixRank

/- First row indices 7 through 7. Check the rectangular determinants
   for all 51 touching pairs starting here and verify the exceptional supports. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma batch7 : run 7 1 = true := by decide +kernel

lemma segment7 : Segment 0 8 := cover_next segment6 batch7

end PrefixRank
