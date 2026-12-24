import Mathlib
import Conjectures.TriangleLogSaving.Kb01.Check21

namespace PrefixRank

/- First row indices 115 through 137. Check the rectangular determinants
   for all 94 touching pairs starting here and verify the exceptional supports. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma batch22 : run 115 23 = true := by decide +kernel

lemma segment22 : Segment 23 138 := cover_next segment21 batch22

end PrefixRank
