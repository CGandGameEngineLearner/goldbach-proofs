import Mathlib
import Conjectures.TriangleLogSaving.Kb01.Check17

namespace PrefixRank

/- First row indices 27 through 41. Check the rectangular determinants
   for all 96 touching pairs starting here and verify the exceptional supports. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma batch18 : run 27 15 = true := by decide +kernel

lemma segment18 : Segment 23 42 := cover_next segment17 batch18

end PrefixRank
