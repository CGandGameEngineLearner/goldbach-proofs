import Mathlib
import Conjectures.TriangleLogSaving.Kb01.Check22

namespace PrefixRank

/- First row indices 138 through 174. Check the rectangular determinants
   for all 44 touching pairs starting here and verify the exceptional supports. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma batch23 : run 138 37 = true := by decide +kernel

lemma segment23 : Segment 23 175 := cover_next segment22 batch23

end PrefixRank
