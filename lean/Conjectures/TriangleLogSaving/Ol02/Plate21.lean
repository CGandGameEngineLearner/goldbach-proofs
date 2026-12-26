import Conjectures.TriangleLogSaving.Ol02.Identity

namespace Four

def series21 : List Fan := [fan146,fan147,fan148,fan149,fan150]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma firsts21 : series21.all checkFan = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma extendList21 : noFourth trios (foldedList series21) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm146 : spokeTest fan1 fan146 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm147 : spokeTest fan1 fan147 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm148 : spokeTest fan1 fan148 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm149 : spokeTest fan1 fan149 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm150 : spokeTest fan1 fan150 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma seriesOK21 : Tested series21 := by
  refine cases_ok firsts21 extendList21 ?_
  unfold series21
  refine advance arm146 ?_
  refine advance arm147 ?_
  refine advance arm148 ?_
  refine advance arm149 ?_
  refine advance arm150 ?_
  exact doneTests
end Four
