import Conjectures.TriangleLogSaving.Ol02.Identity

namespace Four

def series9 : List Fan := [fan60,fan61,fan62]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma firsts9 : series9.all checkFan = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma extendList9 : noFourth trios (foldedList series9) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm60 : spokeTest fan1 fan60 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm61 : spokeTest fan1 fan61 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm62 : spokeTest fan1 fan62 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma seriesOK9 : Tested series9 := by
  refine cases_ok firsts9 extendList9 ?_
  unfold series9
  refine advance arm60 ?_
  refine advance arm61 ?_
  refine advance arm62 ?_
  exact doneTests
end Four
