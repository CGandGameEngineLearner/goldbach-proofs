import Mathlib
import Conjectures.TriangleLogSaving.Kb01.Check5

namespace PrefixRank

/- First row indices 6 through 6. Check the rectangular determinants
   for all 58 touching pairs starting here and verify the exceptional supports. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma batch6 : run 6 1 = true := by decide +kernel

lemma segment6 : Segment 0 7 := cover_next segment5 batch6

end PrefixRank
