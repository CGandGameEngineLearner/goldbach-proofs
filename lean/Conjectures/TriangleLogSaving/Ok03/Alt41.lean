import Conjectures.TriangleLogSaving.Ok03.Base

/- SPDX-License-Identifier: Apache-2.0 -/

namespace Conjectures.TriangleLogSaving.Ok03.Alt41

open Conjectures.TriangleLogSaving.Ok03.Base

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c0 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(42,134,[]),
  (42,135,[(142,147,157)]),
  (42,136,[]),
  (42,137,[]),
  (42,138,[(150,158,169)]),
  (42,139,[]),
  (42,140,[]),
  (42,141,[]),
  (42,142,[]),
  (42,143,[]),
  (42,144,[]),
  (42,145,[]),
  (42,146,[]),
  (42,147,[]),
  (42,148,[]),
  (42,149,[]),
  (42,150,[]),
  (42,151,[]),
  (42,152,[]),
  (42,153,[]),
  (42,154,[]),
  (42,155,[]),
  (42,156,[]),
  (42,157,[]),
  (42,158,[]),
  (42,159,[]),
  (42,160,[]),
  (42,161,[]),
  (42,162,[]),
  (42,163,[]),
  (42,164,[]),
  (42,165,[]),
  (42,166,[]),
  (42,167,[]),
  (42,168,[]),
  (42,169,[]),
  (42,170,[]),
  (42,171,[]),
  (42,172,[]),
  (42,173,[]),
  (42,174,[]),
  (42,175,[]),
  (43,44,[(54,89,105),(54,168,175),(56,89,132)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok0 : checkPairList true c0 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c1 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(43,45,[(56,89,132),(71,94,101),(120,158,173)]),
  (43,46,[(54,72,97),(56,89,132),(61,103,168),(74,118,143),(111,123,162)]),
  (43,47,[(56,89,132)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok1 : checkPairList true c1 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c2 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(43,48,[(56,89,132)]),
  (43,49,[(56,89,132)]),
  (43,50,[(51,66,111),(56,60,157),(56,89,132),(105,115,165)]),
  (43,51,[(56,89,132),(96,122,156)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok2 : checkPairList true c2 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c3 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(43,52,[(56,89,132),(65,104,136),(92,132,165)]),
  (43,53,[(56,89,132),(62,98,157),(63,146,149),(119,142,154)]),
  (43,54,[(56,89,132),(63,79,118),(63,95,131),(63,148,163),(98,119,173)]),
  (43,55,[(56,89,132),(57,116,149),(74,103,170),(98,113,128)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok3 : checkPairList true c3 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c4 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(43,56,[(57,89,132),(58,89,132),(59,89,132),(60,89,132),(61,89,132),(62,89,132),(63,89,132),(64,89,132),(65,89,132),(66,89,132),(67,89,132),(68,89,132),(69,89,132),(70,89,132),(71,89,132),(72,89,132),(73,89,132),(74,89,132),(75,89,132),(76,89,132),(77,89,132),(78,89,132),(79,89,132),(80,89,132),(81,89,132),(82,89,132),(83,89,132),(84,89,132),(85,89,132),(86,89,132),(87,89,132),(88,89,132),(89,90,132),(89,91,132),(89,92,132),(89,93,132),(89,94,132),(89,95,132),(89,96,132),(89,97,132),(89,98,132),(89,99,132),(89,100,132),(89,101,132),(89,102,132),(89,103,132),(89,104,132),(89,105,132),(89,106,132),(89,107,132),(89,108,132),(89,109,132),(89,110,132),(89,111,132),(89,112,132),(89,113,132),(89,114,132),(89,115,132),(89,116,132),(89,117,132),(89,118,132),(89,119,132),(89,120,132),(89,121,132),(89,122,132),(89,123,132),(89,124,132),(89,125,132),(89,126,132),(89,127,132),(89,128,132),(89,129,132),(89,130,132),(89,131,132),(89,132,133),(89,132,134),(89,132,135),(89,132,136),(89,132,137),(89,132,138),(89,132,139),(89,132,140),(89,132,141),(89,132,142),(89,132,143),(89,132,144),(89,132,145),(89,132,146),(89,132,147),(89,132,148),(89,132,149),(89,132,150),(89,132,151),(89,132,152),(89,132,153),(89,132,154),(89,132,155),(89,132,156),(89,132,157),(89,132,158),(89,132,159),(89,132,160),(89,132,161),(89,132,162),(89,132,163),(89,132,164),(89,132,165),(89,132,166),(89,132,167),(89,132,168),(89,132,169),(89,132,170),(89,132,171),(89,132,172),(89,132,173),(89,132,174),(89,132,175)]),
  (43,57,[(66,75,116),(107,111,150)]),
  (43,58,[(140,147,164)]),
  (43,59,[(97,120,170),(100,103,148),(103,125,131),(107,108,168)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok4 : checkPairList true c4 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c5 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(43,60,[(63,86,106),(63,86,153),(63,106,153),(64,105,117),(84,122,129),(86,106,153)]),
  (43,61,[(141,160,174)]),
  (43,62,[]),
  (43,63,[(86,106,153),(91,157,161),(125,145,175),(154,172,175)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok5 : checkPairList true c5 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c6 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(43,64,[(66,77,89)]),
  (43,65,[]),
  (43,66,[(87,129,139),(115,126,150)]),
  (43,67,[(92,113,126),(92,113,133),(92,123,165),(92,126,133),(113,126,133)]),
  (43,68,[(94,158,169)]),
  (43,69,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok6 : checkPairList true c6 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c7 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(43,70,[(93,129,170)]),
  (43,71,[(84,91,175)]),
  (43,72,[]),
  (43,73,[(74,122,144),(89,101,114)]),
  (43,74,[(94,140,171),(102,134,158),(114,149,159)]),
  (43,75,[(103,114,168)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok7 : checkPairList true c7 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c8 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(43,76,[]),
  (43,77,[]),
  (43,78,[]),
  (43,79,[(114,123,162)]),
  (43,80,[]),
  (43,81,[(103,151,164)]),
  (43,82,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok8 : checkPairList true c8 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c9 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(43,83,[]),
  (43,84,[(86,101,124),(90,121,141),(103,127,147)]),
  (43,85,[]),
  (43,86,[]),
  (43,87,[]),
  (43,88,[]),
  (43,89,[(152,154,171)]),
  (43,90,[]),
  (43,91,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok9 : checkPairList true c9 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c10 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(43,92,[(113,126,133)]),
  (43,93,[(120,141,160)]),
  (43,94,[]),
  (43,95,[]),
  (43,96,[]),
  (43,97,[]),
  (43,98,[]),
  (43,99,[(127,152,168)]),
  (43,100,[]),
  (43,101,[]),
  (43,102,[]),
  (43,103,[(108,132,151),(135,137,153)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok10 : checkPairList true c10 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c11 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(43,104,[]),
  (43,105,[]),
  (43,106,[(148,149,162)]),
  (43,107,[]),
  (43,108,[]),
  (43,109,[(110,162,168),(121,134,147),(121,134,168),(121,147,168),(134,147,168),(147,166,173),(158,172,175)]),
  (43,110,[]),
  (43,111,[]),
  (43,112,[]),
  (43,113,[(123,129,165)]),
  (43,114,[]),
  (43,115,[]),
  (43,116,[(133,153,160)]),
  (43,117,[]),
  (43,118,[]),
  (43,119,[]),
  (43,120,[]),
  (43,121,[(125,127,151),(134,147,168)]),
  (43,122,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok11 : checkPairList true c11 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c12 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(43,123,[]),
  (43,124,[]),
  (43,125,[]),
  (43,126,[]),
  (43,127,[]),
  (43,128,[]),
  (43,129,[]),
  (43,130,[]),
  (43,131,[]),
  (43,132,[]),
  (43,133,[]),
  (43,134,[]),
  (43,135,[]),
  (43,136,[]),
  (43,137,[]),
  (43,138,[]),
  (43,139,[]),
  (43,140,[(150,157,173)]),
  (43,141,[]),
  (43,142,[(148,162,170)]),
  (43,143,[]),
  (43,144,[]),
  (43,145,[]),
  (43,146,[(151,170,172)]),
  (43,147,[]),
  (43,148,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok12 : checkPairList true c12 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c13 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(43,149,[]),
  (43,150,[]),
  (43,151,[(152,159,166)]),
  (43,152,[]),
  (43,153,[]),
  (43,154,[]),
  (43,155,[]),
  (43,156,[]),
  (43,157,[]),
  (43,158,[]),
  (43,159,[]),
  (43,160,[]),
  (43,161,[]),
  (43,162,[]),
  (43,163,[]),
  (43,164,[]),
  (43,165,[]),
  (43,166,[]),
  (43,167,[]),
  (43,168,[]),
  (43,169,[]),
  (43,170,[]),
  (43,171,[]),
  (43,172,[]),
  (43,173,[]),
  (43,174,[]),
  (43,175,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok13 : checkPairList true c13 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c14 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(44,45,[]),
  (44,46,[(64,67,89),(72,140,144)]),
  (44,47,[(49,87,156),(69,160,162),(88,154,156),(107,166,175)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok14 : checkPairList true c14 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c15 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(44,48,[(133,139,156)]),
  (44,49,[(127,147,154)]),
  (44,50,[(53,104,113),(55,141,159),(76,83,127),(106,149,156)]),
  (44,51,[(73,135,168),(75,122,173)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok15 : checkPairList true c15 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c16 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(44,52,[(88,99,172)]),
  (44,53,[(87,102,111)]),
  (44,54,[(56,105,132),(68,120,169),(105,119,170),(120,139,157)]),
  (44,55,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok16 : checkPairList true c16 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c17 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(44,56,[(59,76,127),(73,159,162)]),
  (44,57,[(61,113,168),(63,96,118),(64,69,75),(64,69,122),(64,75,122),(69,75,122),(79,85,140),(84,88,132)]),
  (44,58,[(69,79,168),(104,140,170),(114,140,141)]),
  (44,59,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok17 : checkPairList true c17 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c18 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(44,60,[(86,108,170)]),
  (44,61,[(86,142,147),(94,99,150),(103,123,134)]),
  (44,62,[(73,74,165),(80,139,159),(81,103,123),(81,103,125),(81,103,150),(81,103,171),(81,123,125),(81,123,150),(81,123,171),(81,125,150),(81,125,171),(81,150,171),(99,104,168),(103,123,125),(103,123,150),(103,123,171),(103,125,150),(103,125,171),(103,150,171),(123,125,150),(123,125,171),(123,150,171),(125,150,171)]),
  (44,63,[(79,94,171)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok18 : checkPairList true c18 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c19 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(44,64,[(66,134,166),(69,75,122)]),
  (44,65,[]),
  (44,66,[(152,168,172)]),
  (44,67,[]),
  (44,68,[(77,79,89)]),
  (44,69,[(74,100,141)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok19 : checkPairList true c19 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c20 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(44,70,[]),
  (44,71,[(166,172,175)]),
  (44,72,[]),
  (44,73,[]),
  (44,74,[(84,128,134),(114,149,159)]),
  (44,75,[(136,159,167)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok20 : checkPairList true c20 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c21 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(44,76,[]),
  (44,77,[]),
  (44,78,[]),
  (44,79,[]),
  (44,80,[]),
  (44,81,[(103,123,125),(103,123,150),(103,123,171),(103,125,150),(103,125,171),(103,150,171),(123,125,150),(123,125,171),(123,150,171),(125,150,171),(134,151,168)]),
  (44,82,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok21 : checkPairList true c21 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c22 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(44,83,[(97,142,152)]),
  (44,84,[]),
  (44,85,[]),
  (44,86,[(133,145,159)]),
  (44,87,[]),
  (44,88,[(135,153,156)]),
  (44,89,[]),
  (44,90,[(98,148,168)]),
  (44,91,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok22 : checkPairList true c22 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c23 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(44,92,[]),
  (44,93,[]),
  (44,94,[]),
  (44,95,[(103,123,167)]),
  (44,96,[]),
  (44,97,[]),
  (44,98,[]),
  (44,99,[(104,139,149)]),
  (44,100,[])]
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

end Conjectures.TriangleLogSaving.Ok03.Alt41
