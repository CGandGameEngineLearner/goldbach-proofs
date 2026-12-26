import Conjectures.Cuts.Refute49d428871f026481babf6370.HiTiny0
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiTiny1
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiTiny2
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiTiny3
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiTiny4

namespace RH.Hi
theorem completeTiny (i : ℕ) : testBlock (markers.idxOf i) = true := by
  have hi : markers.idxOf i ≤ 13 := List.idxOf_le_length
  generalize markers.idxOf i = j at *
  interval_cases j
  · exact test0
  · exact test1
  · exact test2
  · exact test3
  · exact test4
  · exact test5
  · exact test6
  · exact test7
  · exact test8
  · exact test9
  · exact test10
  · exact test11
  · exact test12
  · exact test13
end RH.Hi

