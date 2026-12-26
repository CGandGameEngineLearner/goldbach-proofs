import Conjectures.TriangleLogSaving.Ol02.Identity

namespace Four

def series1 : List Fan := [fan3,fan4,fan5]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma firsts1 : series1.all checkFan = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma extendList1 : noFourth trios (foldedList series1) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm3 : spokeTest fan1 fan3 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm4 : spokeTest fan1 fan4 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm5 : spokeTest fan1 fan5 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma seriesOK1 : Tested series1 := by
  refine cases_ok firsts1 extendList1 ?_
  unfold series1
  refine advance arm3 ?_
  refine advance arm4 ?_
  refine advance arm5 ?_
  exact doneTests
end Four
