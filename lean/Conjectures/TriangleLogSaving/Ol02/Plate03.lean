import Conjectures.TriangleLogSaving.Ol02.Identity

namespace Four

def series3 : List Fan := [fan9,fan10,fan11,fan12]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma firsts3 : series3.all checkFan = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma extendList3 : noFourth trios (foldedList series3) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm9 : spokeTest fan1 fan9 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm10 : spokeTest fan1 fan10 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm11 : spokeTest fan1 fan11 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm12 : spokeTest fan1 fan12 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma seriesOK3 : Tested series3 := by
  refine cases_ok firsts3 extendList3 ?_
  unfold series3
  refine advance arm9 ?_
  refine advance arm10 ?_
  refine advance arm11 ?_
  refine advance arm12 ?_
  exact doneTests
end Four
