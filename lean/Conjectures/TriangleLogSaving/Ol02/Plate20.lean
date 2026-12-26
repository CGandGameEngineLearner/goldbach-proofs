import Conjectures.TriangleLogSaving.Ol02.Identity

namespace Four

def series20 : List Fan := [fan142,fan143,fan144,fan145]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma firsts20 : series20.all checkFan = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma extendList20 : noFourth trios (foldedList series20) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm142 : spokeTest fan1 fan142 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm143 : spokeTest fan1 fan143 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm144 : spokeTest fan1 fan144 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm145 : spokeTest fan1 fan145 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma seriesOK20 : Tested series20 := by
  refine cases_ok firsts20 extendList20 ?_
  unfold series20
  refine advance arm142 ?_
  refine advance arm143 ?_
  refine advance arm144 ?_
  refine advance arm145 ?_
  exact doneTests
end Four
