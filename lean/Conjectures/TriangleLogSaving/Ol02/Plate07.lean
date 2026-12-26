import Conjectures.TriangleLogSaving.Ol02.Identity

namespace Four

def series7 : List Fan := [fan29,fan30,fan31,fan32,fan33,fan34,fan35,fan36,fan37,fan38,fan39,fan40,fan41,fan42,fan43,fan44,fan45,fan46,fan47,fan48,fan49,fan50,fan51]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma firsts7 : series7.all checkFan = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma extendList7 : noFourth trios (foldedList series7) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm29 : spokeTest fan1 fan29 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm30 : spokeTest fan1 fan30 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm31 : spokeTest fan1 fan31 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm32 : spokeTest fan1 fan32 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm33 : spokeTest fan1 fan33 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm34 : spokeTest fan1 fan34 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm35 : spokeTest fan1 fan35 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm36 : spokeTest fan1 fan36 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm37 : spokeTest fan1 fan37 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm38 : spokeTest fan1 fan38 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm39 : spokeTest fan1 fan39 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm40 : spokeTest fan1 fan40 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm41 : spokeTest fan1 fan41 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm42 : spokeTest fan1 fan42 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm43 : spokeTest fan1 fan43 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm44 : spokeTest fan1 fan44 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm45 : spokeTest fan1 fan45 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm46 : spokeTest fan1 fan46 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm47 : spokeTest fan1 fan47 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm48 : spokeTest fan1 fan48 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm49 : spokeTest fan1 fan49 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm50 : spokeTest fan1 fan50 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm51 : spokeTest fan1 fan51 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma seriesOK7 : Tested series7 := by
  refine cases_ok firsts7 extendList7 ?_
  unfold series7
  refine advance arm29 ?_
  refine advance arm30 ?_
  refine advance arm31 ?_
  refine advance arm32 ?_
  refine advance arm33 ?_
  refine advance arm34 ?_
  refine advance arm35 ?_
  refine advance arm36 ?_
  refine advance arm37 ?_
  refine advance arm38 ?_
  refine advance arm39 ?_
  refine advance arm40 ?_
  refine advance arm41 ?_
  refine advance arm42 ?_
  refine advance arm43 ?_
  refine advance arm44 ?_
  refine advance arm45 ?_
  refine advance arm46 ?_
  refine advance arm47 ?_
  refine advance arm48 ?_
  refine advance arm49 ?_
  refine advance arm50 ?_
  refine advance arm51 ?_
  exact doneTests
end Four
