import Mathlib
import Conjectures.TriangleLogSaving.Kb01.Check1

namespace PrefixRank

/- First row indices 2 through 2. Check the rectangular determinants
   for all 59 touching pairs starting here and verify the exceptional supports. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma batch2 : run 2 1 = true := by decide +kernel

lemma segment2 : Segment 0 3 := cover_next segment1 batch2

end PrefixRank
