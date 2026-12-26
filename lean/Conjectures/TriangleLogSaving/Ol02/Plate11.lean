import Conjectures.TriangleLogSaving.Ol02.Identity

namespace Four

def series11 : List Fan := [fan67,fan68,fan69,fan70,fan71]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma firsts11 : series11.all checkFan = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma extendList11 : noFourth trios (foldedList series11) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm67 : spokeTest fan1 fan67 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm68 : spokeTest fan1 fan68 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm69 : spokeTest fan1 fan69 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm70 : spokeTest fan1 fan70 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm71 : spokeTest fan1 fan71 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma seriesOK11 : Tested series11 := by
  refine cases_ok firsts11 extendList11 ?_
  unfold series11
  refine advance arm67 ?_
  refine advance arm68 ?_
  refine advance arm69 ?_
  refine advance arm70 ?_
  refine advance arm71 ?_
  exact doneTests
end Four
