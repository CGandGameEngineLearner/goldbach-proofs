import Mathlib
import Conjectures.TriangleLogSaving.Kb01.Check9

namespace PrefixRank

/- First row indices 11 through 12. Check the rectangular determinants
   for all 96 touching pairs starting here and verify the exceptional supports. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma batch10 : run 11 2 = true := by decide +kernel

lemma segment10 : Segment 9 13 := cover_next segment9 batch10

end PrefixRank
