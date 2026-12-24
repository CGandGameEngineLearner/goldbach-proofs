import Mathlib
import Conjectures.TriangleLogSaving.Kb01.Check11

namespace PrefixRank

/- First row indices 15 through 16. Check the rectangular determinants
   for all 92 touching pairs starting here and verify the exceptional supports. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma batch12 : run 15 2 = true := by decide +kernel

lemma segment12 : Segment 9 17 := cover_next segment11 batch12

end PrefixRank
