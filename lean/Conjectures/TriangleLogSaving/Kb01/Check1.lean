import Mathlib
import Conjectures.TriangleLogSaving.Kb01.Check0

namespace PrefixRank

/- First row indices 1 through 1. Check the rectangular determinants
   for all 61 touching pairs starting here and verify the exceptional supports. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma batch1 : run 1 1 = true := by decide +kernel

lemma segment1 : Segment 0 2 := cover_next segment0 batch1

end PrefixRank
