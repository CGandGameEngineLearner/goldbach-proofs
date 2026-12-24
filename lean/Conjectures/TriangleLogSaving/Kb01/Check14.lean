import Mathlib
import Conjectures.TriangleLogSaving.Kb01.Check13

namespace PrefixRank

/- First row indices 19 through 20. Check the rectangular determinants
   for all 88 touching pairs starting here and verify the exceptional supports. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma batch14 : run 19 2 = true := by decide +kernel

lemma segment14 : Segment 9 21 := cover_next segment13 batch14

end PrefixRank
