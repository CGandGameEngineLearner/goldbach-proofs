import Conjectures.TriangleLogSaving.Ol02.Identity

namespace Four

def series18 : List Fan := [fan111,fan112,fan113,fan114,fan115,fan116,fan117,fan118,fan119,fan120,fan121]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma firsts18 : series18.all checkFan = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma extendList18 : noFourth trios (foldedList series18) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm111 : spokeTest fan1 fan111 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm112 : spokeTest fan1 fan112 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm113 : spokeTest fan1 fan113 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm114 : spokeTest fan1 fan114 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm115 : spokeTest fan1 fan115 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm116 : spokeTest fan1 fan116 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm117 : spokeTest fan1 fan117 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm118 : spokeTest fan1 fan118 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm119 : spokeTest fan1 fan119 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm120 : spokeTest fan1 fan120 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm121 : spokeTest fan1 fan121 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma seriesOK18 : Tested series18 := by
  refine cases_ok firsts18 extendList18 ?_
  unfold series18
  refine advance arm111 ?_
  refine advance arm112 ?_
  refine advance arm113 ?_
  refine advance arm114 ?_
  refine advance arm115 ?_
  refine advance arm116 ?_
  refine advance arm117 ?_
  refine advance arm118 ?_
  refine advance arm119 ?_
  refine advance arm120 ?_
  refine advance arm121 ?_
  exact doneTests
end Four
