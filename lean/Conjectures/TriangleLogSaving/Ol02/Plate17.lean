import Conjectures.TriangleLogSaving.Ol02.Identity

namespace Four

def series17 : List Fan := [fan105,fan106,fan107,fan108,fan109,fan110]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma firsts17 : series17.all checkFan = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma extendList17 : noFourth trios (foldedList series17) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm105 : spokeTest fan1 fan105 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm106 : spokeTest fan1 fan106 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm107 : spokeTest fan1 fan107 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm108 : spokeTest fan1 fan108 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm109 : spokeTest fan1 fan109 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm110 : spokeTest fan1 fan110 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma seriesOK17 : Tested series17 := by
  refine cases_ok firsts17 extendList17 ?_
  unfold series17
  refine advance arm105 ?_
  refine advance arm106 ?_
  refine advance arm107 ?_
  refine advance arm108 ?_
  refine advance arm109 ?_
  refine advance arm110 ?_
  exact doneTests
end Four
