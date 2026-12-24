import Mathlib
import Conjectures.TriangleLogSaving.Kb01.Check2

namespace PrefixRank

/- First row indices 3 through 3. Check the rectangular determinants
   for all 63 touching pairs starting here and verify the exceptional supports. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma batch3 : run 3 1 = true := by decide +kernel

lemma segment3 : Segment 0 4 := cover_next segment2 batch3

end PrefixRank
