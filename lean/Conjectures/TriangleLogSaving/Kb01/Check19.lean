import Mathlib
import Conjectures.TriangleLogSaving.Kb01.Check18

namespace PrefixRank

/- First row indices 42 through 80. Check the rectangular determinants
   for all 96 touching pairs starting here and verify the exceptional supports. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma batch19 : run 42 39 = true := by decide +kernel

lemma segment19 : Segment 23 81 := cover_next segment18 batch19

end PrefixRank
