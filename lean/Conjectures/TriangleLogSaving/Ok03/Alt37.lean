import Conjectures.TriangleLogSaving.Ok03.Base

/- SPDX-License-Identifier: Apache-2.0 -/

namespace Conjectures.TriangleLogSaving.Ok03.Alt37

open Conjectures.TriangleLogSaving.Ok03.Base

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c0 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(36,52,[(53,66,92),(56,69,101),(86,143,159)]),
  (36,53,[(79,82,99),(81,113,135),(92,134,135),(121,158,174),(143,166,170)]),
  (36,54,[(79,168,175),(89,128,157)]),
  (36,55,[(56,134,150),(68,86,90),(96,116,159)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok0 : checkPairList true c0 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c1 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(36,56,[(59,75,77),(67,81,123),(69,158,162),(72,78,171),(81,91,95),(120,137,169),(122,166,171)]),
  (36,57,[(63,173,174)]),
  (36,58,[(60,103,119)]),
  (36,59,[(97,126,153),(107,131,140)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok1 : checkPairList true c1 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c2 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(36,60,[(67,132,155),(81,123,131)]),
  (36,61,[(68,136,172),(85,146,174),(109,111,144)]),
  (36,62,[(63,64,77),(71,72,156),(89,100,125)]),
  (36,63,[(64,74,124),(69,91,109),(82,138,140),(82,138,173),(82,140,173),(138,140,173)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok2 : checkPairList true c2 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c3 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(36,64,[(66,77,89)]),
  (36,65,[(90,116,159),(119,157,158)]),
  (36,66,[(72,97,134),(77,127,133)]),
  (36,67,[]),
  (36,68,[(71,150,168),(112,114,144),(112,114,170),(112,144,170),(114,144,170),(116,152,159)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok3 : checkPairList true c3 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c4 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(36,69,[(70,152,158),(71,89,103),(71,89,152),(71,103,152),(73,97,171),(83,136,152),(88,103,144),(89,103,152),(95,103,145),(99,151,156)]),
  (36,70,[(107,125,152)]),
  (36,71,[(75,92,156),(89,103,152),(142,151,166)]),
  (36,72,[(92,99,151)]),
  (36,73,[(74,166,167),(106,110,165)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok4 : checkPairList true c4 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c5 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(36,74,[(75,92,149),(78,133,146),(84,87,168),(114,149,159)]),
  (36,75,[(91,111,158),(103,111,114)]),
  (36,76,[(83,142,150),(116,155,162),(131,155,165)]),
  (36,77,[(125,158,174),(135,136,166)]),
  (36,78,[(85,164,170),(95,101,173)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok5 : checkPairList true c5 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c6 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(36,79,[]),
  (36,80,[]),
  (36,81,[(95,110,166)]),
  (36,82,[(86,87,88),(125,151,168),(138,140,173)]),
  (36,83,[(93,121,152),(95,167,174),(142,155,173)]),
  (36,84,[]),
  (36,85,[(142,152,166)]),
  (36,86,[(94,118,168),(112,156,158)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok6 : checkPairList true c6 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c7 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(36,87,[]),
  (36,88,[]),
  (36,89,[]),
  (36,90,[(114,117,172),(121,128,161)]),
  (36,91,[(95,132,151)]),
  (36,92,[]),
  (36,93,[]),
  (36,94,[(107,114,175)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok7 : checkPairList true c7 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c8 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(36,95,[(103,114,123),(103,114,133),(103,123,133),(114,123,133),(125,163,175)]),
  (36,96,[]),
  (36,97,[]),
  (36,98,[]),
  (36,99,[]),
  (36,100,[]),
  (36,101,[(110,116,133)]),
  (36,102,[]),
  (36,103,[(114,123,133)]),
  (36,104,[(143,144,169)]),
  (36,105,[(131,151,172)]),
  (36,106,[]),
  (36,107,[(134,149,164)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok8 : checkPairList true c8 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c9 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(36,108,[]),
  (36,109,[(124,168,173)]),
  (36,110,[]),
  (36,111,[]),
  (36,112,[(114,144,170)]),
  (36,113,[]),
  (36,114,[(121,169,170),(124,134,174)]),
  (36,115,[]),
  (36,116,[]),
  (36,117,[]),
  (36,118,[]),
  (36,119,[]),
  (36,120,[(132,151,158)]),
  (36,121,[(143,168,171)]),
  (36,122,[]),
  (36,123,[]),
  (36,124,[]),
  (36,125,[]),
  (36,126,[]),
  (36,127,[]),
  (36,128,[]),
  (36,129,[]),
  (36,130,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok9 : checkPairList true c9 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c10 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(36,131,[]),
  (36,132,[]),
  (36,133,[]),
  (36,134,[(148,154,167)]),
  (36,135,[]),
  (36,136,[]),
  (36,137,[]),
  (36,138,[]),
  (36,139,[]),
  (36,140,[]),
  (36,141,[]),
  (36,142,[]),
  (36,143,[]),
  (36,144,[]),
  (36,145,[]),
  (36,146,[]),
  (36,147,[]),
  (36,148,[]),
  (36,149,[]),
  (36,150,[]),
  (36,151,[]),
  (36,152,[]),
  (36,153,[]),
  (36,154,[]),
  (36,155,[]),
  (36,156,[]),
  (36,157,[]),
  (36,158,[]),
  (36,159,[]),
  (36,160,[]),
  (36,161,[]),
  (36,162,[]),
  (36,163,[]),
  (36,164,[]),
  (36,165,[]),
  (36,166,[]),
  (36,167,[]),
  (36,168,[]),
  (36,169,[]),
  (36,170,[]),
  (36,171,[]),
  (36,172,[]),
  (36,173,[]),
  (36,174,[]),
  (36,175,[]),
  (37,38,[(39,69,167),(58,101,171),(103,116,174)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok10 : checkPairList true c10 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c11 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(37,39,[(46,103,105),(77,101,172),(81,140,171),(131,166,173)]),
  (37,40,[(44,89,109),(44,89,172),(44,109,172),(69,92,144),(89,106,167),(89,109,172)]),
  (37,41,[(63,69,114),(63,69,146),(63,69,163),(63,114,146),(63,114,163),(63,146,163),(69,101,140),(69,114,146),(69,114,163),(69,146,163),(72,85,98),(72,123,127),(114,146,163)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok11 : checkPairList true c11 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c12 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(37,42,[(58,74,107),(72,74,155)]),
  (37,43,[(52,67,156),(56,68,70),(56,89,132),(112,115,136),(125,164,174)]),
  (37,44,[(50,58,114),(53,63,74),(56,73,116),(63,73,156),(63,96,166),(89,109,172),(120,122,148)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok12 : checkPairList true c12 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c13 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(37,45,[(73,79,106),(106,155,168)]),
  (37,46,[]),
  (37,47,[(69,83,165),(69,152,153),(72,81,98)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok13 : checkPairList true c13 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c14 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(37,48,[(69,152,174)]),
  (37,49,[(63,111,124)]),
  (37,50,[(53,63,69),(54,168,175),(69,160,161),(75,82,94),(79,127,171),(140,142,158)]),
  (37,51,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok14 : checkPairList true c14 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c15 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(37,52,[(65,164,172),(69,127,175),(84,125,159)]),
  (37,53,[]),
  (37,54,[(95,99,162),(99,151,169)]),
  (37,55,[(94,113,140)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok15 : checkPairList true c15 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c16 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(37,56,[(69,73,159)]),
  (37,57,[]),
  (37,58,[(60,108,128)]),
  (37,59,[(93,112,141)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok16 : checkPairList true c16 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c17 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(37,60,[(63,114,153),(69,122,154),(73,134,168)]),
  (37,61,[(63,85,156)]),
  (37,62,[]),
  (37,63,[(67,119,151),(69,114,146),(69,114,163),(69,146,163),(70,92,158),(74,118,120),(74,118,126),(74,120,126),(114,146,163),(118,120,126)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok17 : checkPairList true c17 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c18 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(37,64,[(99,122,134)]),
  (37,65,[(69,122,171),(84,160,171)]),
  (37,66,[(95,120,124),(95,120,151),(95,120,169),(95,124,151),(95,124,169),(95,151,169),(120,124,151),(120,124,169),(120,151,169),(124,151,169)]),
  (37,67,[(97,136,168)]),
  (37,68,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok18 : checkPairList true c18 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c19 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(37,69,[(74,127,148),(81,120,125),(114,146,163)]),
  (37,70,[(99,130,148)]),
  (37,71,[]),
  (37,72,[]),
  (37,73,[(74,128,143),(74,128,154),(74,128,159),(74,143,154),(74,143,159),(74,154,159),(84,146,149),(92,115,161),(128,143,154),(128,143,159),(128,154,159),(143,154,159),(144,152,161)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok19 : checkPairList true c19 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c20 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(37,74,[(114,149,159),(118,120,126),(128,143,154),(128,143,159),(128,154,159),(143,154,159)]),
  (37,75,[(77,97,111),(87,94,139),(122,168,174)]),
  (37,76,[(82,89,171)]),
  (37,77,[(118,119,126)]),
  (37,78,[(80,98,111),(100,169,170)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok20 : checkPairList true c20 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c21 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(37,79,[(107,143,170)]),
  (37,80,[]),
  (37,81,[]),
  (37,82,[(102,155,168)]),
  (37,83,[]),
  (37,84,[]),
  (37,85,[(111,125,161),(120,132,135)]),
  (37,86,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok21 : checkPairList true c21 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c22 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(37,87,[]),
  (37,88,[]),
  (37,89,[]),
  (37,90,[]),
  (37,91,[]),
  (37,92,[(106,139,161)]),
  (37,93,[]),
  (37,94,[(104,106,164)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok22 : checkPairList true c22 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c23 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(37,95,[(120,124,151),(120,124,169),(120,151,169),(124,151,169)]),
  (37,96,[]),
  (37,97,[]),
  (37,98,[]),
  (37,99,[]),
  (37,100,[(120,136,168)]),
  (37,101,[]),
  (37,102,[(137,142,146)]),
  (37,103,[]),
  (37,104,[]),
  (37,105,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok23 : checkPairList true c23 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
def shardPairs : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  (c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ (c6 ++ (c7 ++ (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23)))))))))))))))))))))))

set_option maxHeartbeats 8000000 in
theorem shard_ok : checkPairList true shardPairs = true :=
  (checkPairList_append true c0 (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ (c6 ++ (c7 ++ (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23)))))))))))))))))))))) ok0 (checkPairList_append true c1 (c2 ++ (c3 ++ (c4 ++ (c5 ++ (c6 ++ (c7 ++ (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23))))))))))))))))))))) ok1 (checkPairList_append true c2 (c3 ++ (c4 ++ (c5 ++ (c6 ++ (c7 ++ (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23)))))))))))))))))))) ok2 (checkPairList_append true c3 (c4 ++ (c5 ++ (c6 ++ (c7 ++ (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23))))))))))))))))))) ok3 (checkPairList_append true c4 (c5 ++ (c6 ++ (c7 ++ (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23)))))))))))))))))) ok4 (checkPairList_append true c5 (c6 ++ (c7 ++ (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23))))))))))))))))) ok5 (checkPairList_append true c6 (c7 ++ (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23)))))))))))))))) ok6 (checkPairList_append true c7 (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23))))))))))))))) ok7 (checkPairList_append true c8 (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23)))))))))))))) ok8 (checkPairList_append true c9 (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23))))))))))))) ok9 (checkPairList_append true c10 (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23)))))))))))) ok10 (checkPairList_append true c11 (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23))))))))))) ok11 (checkPairList_append true c12 (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23)))))))))) ok12 (checkPairList_append true c13 (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23))))))))) ok13 (checkPairList_append true c14 (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23)))))))) ok14 (checkPairList_append true c15 (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23))))))) ok15 (checkPairList_append true c16 (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23)))))) ok16 (checkPairList_append true c17 (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23))))) ok17 (checkPairList_append true c18 (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23)))) ok18 (checkPairList_append true c19 (c20 ++ (c21 ++ (c22 ++ c23))) ok19 (checkPairList_append true c20 (c21 ++ (c22 ++ c23)) ok20 (checkPairList_append true c21 (c22 ++ c23) ok21 (checkPairList_append true c22 c23 ok22 ok23)))))))))))))))))))))))

end Conjectures.TriangleLogSaving.Ok03.Alt37
