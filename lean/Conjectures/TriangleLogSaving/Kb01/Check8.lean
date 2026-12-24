import Mathlib
import Conjectures.TriangleLogSaving.Kb01.Check7

namespace PrefixRank

/- First row indices 8 through 8. Check the rectangular determinants
   for all 52 touching pairs starting here and verify the exceptional supports. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma batch8 : run 8 1 = true := by decide +kernel

lemma segment8 : Segment 0 9 := cover_next segment7 batch8

end PrefixRank
