import Conjectures.TriangleLogSaving.Ol02.Identity

namespace Four

def series13 : List Fan := [fan79,fan80,fan81,fan82,fan83,fan84,fan85,fan86,fan87,fan88,fan89,fan90,fan91,fan92]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma firsts13 : series13.all checkFan = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma extendList13 : noFourth trios (foldedList series13) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm79 : spokeTest fan1 fan79 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm80 : spokeTest fan1 fan80 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm81 : spokeTest fan1 fan81 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm82 : spokeTest fan1 fan82 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm83 : spokeTest fan1 fan83 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm84 : spokeTest fan1 fan84 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm85 : spokeTest fan1 fan85 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm86 : spokeTest fan1 fan86 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm87 : spokeTest fan1 fan87 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm88 : spokeTest fan1 fan88 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm89 : spokeTest fan1 fan89 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm90 : spokeTest fan1 fan90 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm91 : spokeTest fan1 fan91 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm92 : spokeTest fan1 fan92 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma seriesOK13 : Tested series13 := by
  refine cases_ok firsts13 extendList13 ?_
  unfold series13
  refine advance arm79 ?_
  refine advance arm80 ?_
  refine advance arm81 ?_
  refine advance arm82 ?_
  refine advance arm83 ?_
  refine advance arm84 ?_
  refine advance arm85 ?_
  refine advance arm86 ?_
  refine advance arm87 ?_
  refine advance arm88 ?_
  refine advance arm89 ?_
  refine advance arm90 ?_
  refine advance arm91 ?_
  refine advance arm92 ?_
  exact doneTests
end Four
