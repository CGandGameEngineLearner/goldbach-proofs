import Conjectures.TriangleLogSaving.Ol02.Identity

namespace Four

def series6 : List Fan := [fan22,fan23,fan24,fan25,fan26,fan27,fan28]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma firsts6 : series6.all checkFan = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma extendList6 : noFourth trios (foldedList series6) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm22 : spokeTest fan1 fan22 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm23 : spokeTest fan1 fan23 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm24 : spokeTest fan1 fan24 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm25 : spokeTest fan1 fan25 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm26 : spokeTest fan1 fan26 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm27 : spokeTest fan1 fan27 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm28 : spokeTest fan1 fan28 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma seriesOK6 : Tested series6 := by
  refine cases_ok firsts6 extendList6 ?_
  unfold series6
  refine advance arm22 ?_
  refine advance arm23 ?_
  refine advance arm24 ?_
  refine advance arm25 ?_
  refine advance arm26 ?_
  refine advance arm27 ?_
  refine advance arm28 ?_
  exact doneTests
end Four
