import Mathlib
import Conjectures.TriangleLogSaving.Kb01.Grid

namespace PrefixRank

/- First row indices 23 through 24. Check the rectangular determinants
   for all 81 touching pairs starting here and verify the exceptional supports. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma batch16 : run 23 2 = true := by decide +kernel

lemma segment16 : Segment 23 25 := cover_next (begin_check 23) batch16

end PrefixRank
