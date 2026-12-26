import Conjectures.TriangleLogSaving.Ol02.Identity

namespace Four

def series0 : List Fan := [fan1,fan2]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma firsts0 : series0.all checkFan = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma extendList0 : noFourth trios (foldedList series0) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm1 : spokeTest fan1 fan1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm2 : spokeTest fan1 fan2 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma seriesOK0 : Tested series0 := by
  refine cases_ok firsts0 extendList0 ?_
  unfold series0
  refine advance arm1 ?_
  refine advance arm2 ?_
  exact doneTests
end Four
