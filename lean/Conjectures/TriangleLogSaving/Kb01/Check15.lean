import Mathlib
import Conjectures.TriangleLogSaving.Kb01.Check14

namespace PrefixRank

/- First row indices 21 through 22. Check the rectangular determinants
   for all 84 touching pairs starting here and verify the exceptional supports. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma batch15 : run 21 2 = true := by decide +kernel

lemma segment15 : Segment 9 23 := cover_next segment14 batch15

end PrefixRank
