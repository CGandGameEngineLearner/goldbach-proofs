import Mathlib
import Conjectures.TriangleLogSaving.Kb01.Check16

namespace PrefixRank

/- First row indices 25 through 26. Check the rectangular determinants
   for all 78 touching pairs starting here and verify the exceptional supports. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma batch17 : run 25 2 = true := by decide +kernel

lemma segment17 : Segment 23 27 := cover_next segment16 batch17

end PrefixRank
