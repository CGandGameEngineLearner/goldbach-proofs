import Conjectures.TriangleLogSaving.Ol02.Identity

namespace Four

def series14 : List Fan := [fan93,fan94,fan95]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma firsts14 : series14.all checkFan = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma extendList14 : noFourth trios (foldedList series14) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm93 : spokeTest fan1 fan93 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm94 : spokeTest fan1 fan94 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm95 : spokeTest fan1 fan95 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma seriesOK14 : Tested series14 := by
  refine cases_ok firsts14 extendList14 ?_
  unfold series14
  refine advance arm93 ?_
  refine advance arm94 ?_
  refine advance arm95 ?_
  exact doneTests
end Four
