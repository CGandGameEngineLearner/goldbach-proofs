import Conjectures.TriangleLogSaving.Ol02.Identity

namespace Four

def series12 : List Fan := [fan72,fan73,fan74,fan75,fan76,fan77,fan78]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma firsts12 : series12.all checkFan = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma extendList12 : noFourth trios (foldedList series12) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm72 : spokeTest fan1 fan72 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm73 : spokeTest fan1 fan73 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm74 : spokeTest fan1 fan74 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm75 : spokeTest fan1 fan75 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm76 : spokeTest fan1 fan76 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm77 : spokeTest fan1 fan77 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm78 : spokeTest fan1 fan78 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma seriesOK12 : Tested series12 := by
  refine cases_ok firsts12 extendList12 ?_
  unfold series12
  refine advance arm72 ?_
  refine advance arm73 ?_
  refine advance arm74 ?_
  refine advance arm75 ?_
  refine advance arm76 ?_
  refine advance arm77 ?_
  refine advance arm78 ?_
  exact doneTests
end Four
