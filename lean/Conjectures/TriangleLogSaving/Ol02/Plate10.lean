import Conjectures.TriangleLogSaving.Ol02.Identity

namespace Four

def series10 : List Fan := [fan63,fan64,fan65,fan66]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma firsts10 : series10.all checkFan = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma extendList10 : noFourth trios (foldedList series10) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm63 : spokeTest fan1 fan63 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm64 : spokeTest fan1 fan64 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm65 : spokeTest fan1 fan65 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm66 : spokeTest fan1 fan66 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma seriesOK10 : Tested series10 := by
  refine cases_ok firsts10 extendList10 ?_
  unfold series10
  refine advance arm63 ?_
  refine advance arm64 ?_
  refine advance arm65 ?_
  refine advance arm66 ?_
  exact doneTests
end Four
