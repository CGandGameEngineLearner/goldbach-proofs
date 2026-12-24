import Mathlib
import Conjectures.TriangleLogSaving.Kb01.Grid

namespace PrefixRank

/- First row indices 0 through 0. Check the rectangular determinants
   for all 60 touching pairs starting here and verify the exceptional supports. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma batch0 : run 0 1 = true := by decide +kernel

lemma segment0 : Segment 0 1 := cover_next (begin_check 0) batch0

end PrefixRank
