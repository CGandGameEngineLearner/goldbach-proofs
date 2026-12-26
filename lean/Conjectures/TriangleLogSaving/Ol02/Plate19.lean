import Conjectures.TriangleLogSaving.Ol02.Identity

namespace Four

def series19 : List Fan := [fan122,fan123,fan124,fan125,fan126,fan127,fan128,fan129,fan130,fan131,fan132,fan133,fan134,fan135,fan136,fan137,fan138,fan139,fan140,fan141]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma firsts19 : series19.all checkFan = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma extendList19 : noFourth trios (foldedList series19) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm122 : spokeTest fan1 fan122 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm123 : spokeTest fan1 fan123 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm124 : spokeTest fan1 fan124 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm125 : spokeTest fan1 fan125 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm126 : spokeTest fan1 fan126 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm127 : spokeTest fan1 fan127 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm128 : spokeTest fan1 fan128 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm129 : spokeTest fan1 fan129 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm130 : spokeTest fan1 fan130 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm131 : spokeTest fan1 fan131 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm132 : spokeTest fan1 fan132 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm133 : spokeTest fan1 fan133 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm134 : spokeTest fan1 fan134 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm135 : spokeTest fan1 fan135 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm136 : spokeTest fan1 fan136 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm137 : spokeTest fan1 fan137 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm138 : spokeTest fan1 fan138 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm139 : spokeTest fan1 fan139 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm140 : spokeTest fan1 fan140 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm141 : spokeTest fan1 fan141 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma seriesOK19 : Tested series19 := by
  refine cases_ok firsts19 extendList19 ?_
  unfold series19
  refine advance arm122 ?_
  refine advance arm123 ?_
  refine advance arm124 ?_
  refine advance arm125 ?_
  refine advance arm126 ?_
  refine advance arm127 ?_
  refine advance arm128 ?_
  refine advance arm129 ?_
  refine advance arm130 ?_
  refine advance arm131 ?_
  refine advance arm132 ?_
  refine advance arm133 ?_
  refine advance arm134 ?_
  refine advance arm135 ?_
  refine advance arm136 ?_
  refine advance arm137 ?_
  refine advance arm138 ?_
  refine advance arm139 ?_
  refine advance arm140 ?_
  refine advance arm141 ?_
  exact doneTests
end Four
