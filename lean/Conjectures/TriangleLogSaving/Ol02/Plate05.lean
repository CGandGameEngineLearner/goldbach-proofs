import Conjectures.TriangleLogSaving.Ol02.Identity

namespace Four

def series5 : List Fan := [fan17,fan18,fan19,fan20,fan21]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma firsts5 : series5.all checkFan = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma extendList5 : noFourth trios (foldedList series5) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm17 : spokeTest fan1 fan17 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm18 : spokeTest fan1 fan18 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm19 : spokeTest fan1 fan19 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm20 : spokeTest fan1 fan20 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm21 : spokeTest fan1 fan21 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma seriesOK5 : Tested series5 := by
  refine cases_ok firsts5 extendList5 ?_
  unfold series5
  refine advance arm17 ?_
  refine advance arm18 ?_
  refine advance arm19 ?_
  refine advance arm20 ?_
  refine advance arm21 ?_
  exact doneTests
end Four
