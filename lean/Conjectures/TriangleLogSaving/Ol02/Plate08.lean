import Conjectures.TriangleLogSaving.Ol02.Identity

namespace Four

def series8 : List Fan := [fan52,fan53,fan54,fan55,fan56,fan57,fan58,fan59]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma firsts8 : series8.all checkFan = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma extendList8 : noFourth trios (foldedList series8) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm52 : spokeTest fan1 fan52 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm53 : spokeTest fan1 fan53 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm54 : spokeTest fan1 fan54 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm55 : spokeTest fan1 fan55 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm56 : spokeTest fan1 fan56 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm57 : spokeTest fan1 fan57 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm58 : spokeTest fan1 fan58 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm59 : spokeTest fan1 fan59 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma seriesOK8 : Tested series8 := by
  refine cases_ok firsts8 extendList8 ?_
  unfold series8
  refine advance arm52 ?_
  refine advance arm53 ?_
  refine advance arm54 ?_
  refine advance arm55 ?_
  refine advance arm56 ?_
  refine advance arm57 ?_
  refine advance arm58 ?_
  refine advance arm59 ?_
  exact doneTests
end Four
