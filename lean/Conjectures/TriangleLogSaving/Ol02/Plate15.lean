import Conjectures.TriangleLogSaving.Ol02.Identity

namespace Four

def series15 : List Fan := [fan96,fan97,fan98,fan99]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma firsts15 : series15.all checkFan = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma extendList15 : noFourth trios (foldedList series15) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm96 : spokeTest fan1 fan96 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm97 : spokeTest fan1 fan97 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm98 : spokeTest fan1 fan98 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm99 : spokeTest fan1 fan99 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma seriesOK15 : Tested series15 := by
  refine cases_ok firsts15 extendList15 ?_
  unfold series15
  refine advance arm96 ?_
  refine advance arm97 ?_
  refine advance arm98 ?_
  refine advance arm99 ?_
  exact doneTests
end Four
