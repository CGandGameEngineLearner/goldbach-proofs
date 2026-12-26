import Conjectures.TriangleLogSaving.Ol02.Identity

namespace Four

def series4 : List Fan := [fan13,fan14,fan15,fan16]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma firsts4 : series4.all checkFan = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma extendList4 : noFourth trios (foldedList series4) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm13 : spokeTest fan1 fan13 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm14 : spokeTest fan1 fan14 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm15 : spokeTest fan1 fan15 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm16 : spokeTest fan1 fan16 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma seriesOK4 : Tested series4 := by
  refine cases_ok firsts4 extendList4 ?_
  unfold series4
  refine advance arm13 ?_
  refine advance arm14 ?_
  refine advance arm15 ?_
  refine advance arm16 ?_
  exact doneTests
end Four
