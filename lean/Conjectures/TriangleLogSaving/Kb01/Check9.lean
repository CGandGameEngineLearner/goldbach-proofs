import Mathlib
import Conjectures.TriangleLogSaving.Kb01.Grid

namespace PrefixRank

/- First row indices 9 through 10. Check the rectangular determinants
   for all 96 touching pairs starting here and verify the exceptional supports. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma batch9 : run 9 2 = true := by decide +kernel

lemma segment9 : Segment 9 11 := cover_next (begin_check 9) batch9

end PrefixRank
