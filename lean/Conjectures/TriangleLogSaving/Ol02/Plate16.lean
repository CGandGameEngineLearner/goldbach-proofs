import Conjectures.TriangleLogSaving.Ol02.Identity

namespace Four

def series16 : List Fan := [fan100,fan101,fan102,fan103,fan104]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma firsts16 : series16.all checkFan = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma extendList16 : noFourth trios (foldedList series16) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm100 : spokeTest fan1 fan100 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm101 : spokeTest fan1 fan101 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm102 : spokeTest fan1 fan102 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm103 : spokeTest fan1 fan103 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm104 : spokeTest fan1 fan104 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma seriesOK16 : Tested series16 := by
  refine cases_ok firsts16 extendList16 ?_
  unfold series16
  refine advance arm100 ?_
  refine advance arm101 ?_
  refine advance arm102 ?_
  refine advance arm103 ?_
  refine advance arm104 ?_
  exact doneTests
end Four
