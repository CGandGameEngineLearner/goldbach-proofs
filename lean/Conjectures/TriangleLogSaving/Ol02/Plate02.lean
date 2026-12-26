import Conjectures.TriangleLogSaving.Ol02.Identity

namespace Four

def series2 : List Fan := [fan6,fan7,fan8]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma firsts2 : series2.all checkFan = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma extendList2 : noFourth trios (foldedList series2) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm6 : spokeTest fan1 fan6 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm7 : spokeTest fan1 fan7 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm8 : spokeTest fan1 fan8 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma seriesOK2 : Tested series2 := by
  refine cases_ok firsts2 extendList2 ?_
  unfold series2
  refine advance arm6 ?_
  refine advance arm7 ?_
  refine advance arm8 ?_
  exact doneTests
end Four
