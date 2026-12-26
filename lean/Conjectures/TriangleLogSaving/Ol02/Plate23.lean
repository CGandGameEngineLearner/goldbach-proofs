import Conjectures.TriangleLogSaving.Ol02.Identity

namespace Four

def series23 : List Fan := [fan158,fan159,fan160,fan161,fan162,fan163,fan164,fan165,fan166,fan167,fan168,fan169,fan170]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma firsts23 : series23.all checkFan = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma extendList23 : noFourth trios (foldedList series23) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm158 : spokeTest fan1 fan158 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm159 : spokeTest fan1 fan159 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm160 : spokeTest fan1 fan160 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm161 : spokeTest fan1 fan161 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm162 : spokeTest fan1 fan162 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm163 : spokeTest fan1 fan163 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm164 : spokeTest fan1 fan164 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm165 : spokeTest fan1 fan165 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm166 : spokeTest fan1 fan166 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm167 : spokeTest fan1 fan167 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm168 : spokeTest fan1 fan168 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm169 : spokeTest fan1 fan169 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma arm170 : spokeTest fan1 fan170 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma seriesOK23 : Tested series23 := by
  refine cases_ok firsts23 extendList23 ?_
  unfold series23
  refine advance arm158 ?_
  refine advance arm159 ?_
  refine advance arm160 ?_
  refine advance arm161 ?_
  refine advance arm162 ?_
  refine advance arm163 ?_
  refine advance arm164 ?_
  refine advance arm165 ?_
  refine advance arm166 ?_
  refine advance arm167 ?_
  refine advance arm168 ?_
  refine advance arm169 ?_
  refine advance arm170 ?_
  exact doneTests
end Four
