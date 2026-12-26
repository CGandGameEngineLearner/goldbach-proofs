import Conjectures.TriangleLogSaving.Ol02.Identity

namespace Four

def series22 : List Fan := [fan151,fan152,fan153,fan154,fan155,fan156,fan157]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma firsts22 : series22.all checkFan = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma extendList22 : noFourth trios (foldedList series22) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm151 : spokeTest fan1 fan151 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm152 : spokeTest fan1 fan152 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm153 : spokeTest fan1 fan153 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm154 : spokeTest fan1 fan154 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm155 : spokeTest fan1 fan155 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm156 : spokeTest fan1 fan156 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm157 : spokeTest fan1 fan157 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma seriesOK22 : Tested series22 := by
  refine cases_ok firsts22 extendList22 ?_
  unfold series22
  refine advance arm151 ?_
  refine advance arm152 ?_
  refine advance arm153 ?_
  refine advance arm154 ?_
  refine advance arm155 ?_
  refine advance arm156 ?_
  refine advance arm157 ?_
  exact doneTests
end Four
