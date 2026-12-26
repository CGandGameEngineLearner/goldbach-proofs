import Conjectures.TriangleLogSaving.Ok03.Base

/- SPDX-License-Identifier: Apache-2.0 -/

namespace Conjectures.TriangleLogSaving.Ok03.Alt49

open Conjectures.TriangleLogSaving.Ok03.Base

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c0 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(61,82,[(129,142,145)]),
  (61,83,[(91,162,173)]),
  (61,84,[(121,167,170)]),
  (61,85,[]),
  (61,86,[]),
  (61,87,[(108,115,145)]),
  (61,88,[(101,142,172)]),
  (61,89,[(138,152,164)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok0 : checkPairList true c0 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c1 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(61,90,[(106,120,171)]),
  (61,91,[(116,118,146)]),
  (61,92,[]),
  (61,93,[]),
  (61,94,[]),
  (61,95,[]),
  (61,96,[(146,163,165)]),
  (61,97,[]),
  (61,98,[]),
  (61,99,[(144,153,173)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok1 : checkPairList true c1 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c2 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(61,100,[(101,124,168),(154,160,162)]),
  (61,101,[]),
  (61,102,[(112,144,168),(116,154,155),(118,124,152)]),
  (61,103,[]),
  (61,104,[]),
  (61,105,[]),
  (61,106,[]),
  (61,107,[]),
  (61,108,[]),
  (61,109,[(113,133,168)]),
  (61,110,[]),
  (61,111,[]),
  (61,112,[]),
  (61,113,[]),
  (61,114,[(119,150,162)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok2 : checkPairList true c2 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c3 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(61,115,[]),
  (61,116,[]),
  (61,117,[]),
  (61,118,[]),
  (61,119,[]),
  (61,120,[]),
  (61,121,[(143,164,173)]),
  (61,122,[]),
  (61,123,[]),
  (61,124,[]),
  (61,125,[]),
  (61,126,[]),
  (61,127,[]),
  (61,128,[]),
  (61,129,[]),
  (61,130,[]),
  (61,131,[]),
  (61,132,[]),
  (61,133,[]),
  (61,134,[(148,150,174)]),
  (61,135,[]),
  (61,136,[]),
  (61,137,[]),
  (61,138,[]),
  (61,139,[]),
  (61,140,[]),
  (61,141,[]),
  (61,142,[]),
  (61,143,[]),
  (61,144,[(150,156,167)]),
  (61,145,[]),
  (61,146,[]),
  (61,147,[]),
  (61,148,[]),
  (61,149,[]),
  (61,150,[(164,168,172)]),
  (61,151,[]),
  (61,152,[]),
  (61,153,[]),
  (61,154,[]),
  (61,155,[]),
  (61,156,[]),
  (61,157,[]),
  (61,158,[]),
  (61,159,[]),
  (61,160,[]),
  (61,161,[]),
  (61,162,[]),
  (61,163,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok3 : checkPairList true c3 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c4 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(61,164,[]),
  (61,165,[]),
  (61,166,[]),
  (61,167,[]),
  (61,168,[]),
  (61,169,[]),
  (61,170,[]),
  (61,171,[]),
  (61,172,[]),
  (61,173,[]),
  (61,174,[]),
  (61,175,[]),
  (62,63,[]),
  (62,64,[(90,99,129)]),
  (62,65,[]),
  (62,66,[(70,103,169),(132,166,172)]),
  (62,67,[(69,105,119)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok4 : checkPairList true c4 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c5 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(62,68,[(104,140,156),(125,146,158)]),
  (62,69,[(104,149,156)]),
  (62,70,[(99,147,164)]),
  (62,71,[(98,133,172)]),
  (62,72,[(95,165,172)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok5 : checkPairList true c5 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c6 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(62,73,[(104,157,160)]),
  (62,74,[(114,149,159),(144,164,174)]),
  (62,75,[(80,85,123)]),
  (62,76,[(83,104,132),(120,138,162)]),
  (62,77,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok6 : checkPairList true c6 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c7 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(62,78,[]),
  (62,79,[(122,145,152)]),
  (62,80,[(94,142,161)]),
  (62,81,[(99,123,169),(103,123,125),(103,123,150),(103,123,171),(103,125,150),(103,125,171),(103,150,171),(123,125,150),(123,125,171),(123,150,171),(125,150,171),(146,163,166)]),
  (62,82,[(92,152,163)]),
  (62,83,[(117,129,171)]),
  (62,84,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok7 : checkPairList true c7 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c8 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(62,85,[]),
  (62,86,[(115,155,166)]),
  (62,87,[(94,122,152)]),
  (62,88,[]),
  (62,89,[]),
  (62,90,[]),
  (62,91,[]),
  (62,92,[(101,132,151),(166,168,172)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok8 : checkPairList true c8 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c9 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(62,93,[]),
  (62,94,[]),
  (62,95,[(109,144,165)]),
  (62,96,[]),
  (62,97,[(104,158,171)]),
  (62,98,[]),
  (62,99,[(150,154,170)]),
  (62,100,[]),
  (62,101,[]),
  (62,102,[]),
  (62,103,[(123,125,150),(123,125,171),(123,150,171),(125,150,171)]),
  (62,104,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok9 : checkPairList true c9 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c10 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(62,105,[(140,142,168)]),
  (62,106,[(140,150,170)]),
  (62,107,[(110,122,152),(129,131,156)]),
  (62,108,[]),
  (62,109,[]),
  (62,110,[]),
  (62,111,[]),
  (62,112,[(116,157,161)]),
  (62,113,[(129,153,156),(129,153,168),(129,156,168),(153,156,168)]),
  (62,114,[]),
  (62,115,[]),
  (62,116,[]),
  (62,117,[]),
  (62,118,[(133,154,171)]),
  (62,119,[(124,131,165)]),
  (62,120,[]),
  (62,121,[]),
  (62,122,[]),
  (62,123,[(125,150,171)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok10 : checkPairList true c10 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c11 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(62,124,[]),
  (62,125,[]),
  (62,126,[(127,147,163)]),
  (62,127,[]),
  (62,128,[]),
  (62,129,[(153,156,168)]),
  (62,130,[]),
  (62,131,[]),
  (62,132,[(136,147,169)]),
  (62,133,[]),
  (62,134,[]),
  (62,135,[]),
  (62,136,[]),
  (62,137,[]),
  (62,138,[]),
  (62,139,[]),
  (62,140,[]),
  (62,141,[]),
  (62,142,[]),
  (62,143,[]),
  (62,144,[]),
  (62,145,[]),
  (62,146,[]),
  (62,147,[]),
  (62,148,[]),
  (62,149,[]),
  (62,150,[]),
  (62,151,[]),
  (62,152,[]),
  (62,153,[]),
  (62,154,[]),
  (62,155,[]),
  (62,156,[]),
  (62,157,[]),
  (62,158,[]),
  (62,159,[]),
  (62,160,[]),
  (62,161,[]),
  (62,162,[]),
  (62,163,[]),
  (62,164,[]),
  (62,165,[]),
  (62,166,[]),
  (62,167,[]),
  (62,168,[]),
  (62,169,[]),
  (62,170,[]),
  (62,171,[]),
  (62,172,[]),
  (62,173,[]),
  (62,174,[]),
  (62,175,[]),
  (63,64,[(90,114,141)]),
  (63,65,[(122,158,163)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok11 : checkPairList true c11 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c12 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(63,66,[(143,157,168)]),
  (63,67,[]),
  (63,68,[]),
  (63,69,[(81,95,133),(114,146,163)]),
  (63,70,[(103,114,164)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok12 : checkPairList true c12 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c13 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(63,71,[(82,121,142)]),
  (63,72,[]),
  (63,73,[(88,132,156),(108,144,167),(120,158,174),(145,158,168)]),
  (63,74,[(77,78,84),(114,149,159),(118,120,126)]),
  (63,75,[(95,131,154)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok13 : checkPairList true c13 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c14 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(63,76,[(87,98,152),(132,143,169)]),
  (63,77,[(117,122,158),(147,158,159)]),
  (63,78,[(95,99,157)]),
  (63,79,[(152,154,156)]),
  (63,80,[(129,142,171)]),
  (63,81,[(110,157,168),(118,131,157)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok14 : checkPairList true c14 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c15 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(63,82,[(138,140,173)]),
  (63,83,[]),
  (63,84,[(93,131,174),(111,119,144)]),
  (63,85,[]),
  (63,86,[]),
  (63,87,[]),
  (63,88,[]),
  (63,89,[(106,144,149)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok15 : checkPairList true c15 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c16 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(63,90,[(94,118,139)]),
  (63,91,[(98,110,132),(116,158,175)]),
  (63,92,[]),
  (63,93,[(157,159,172)]),
  (63,94,[]),
  (63,95,[(96,123,135),(121,131,166),(130,131,159)]),
  (63,96,[(136,139,153)]),
  (63,97,[(116,156,158),(144,162,166),(144,162,171),(144,162,173),(144,166,171),(144,166,173),(144,171,173),(162,166,171),(162,166,173),(162,171,173),(166,171,173)]),
  (63,98,[(115,143,168),(136,137,143)]),
  (63,99,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok16 : checkPairList true c16 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c17 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(63,100,[]),
  (63,101,[]),
  (63,102,[]),
  (63,103,[(108,114,168),(122,159,164)]),
  (63,104,[(133,159,172)]),
  (63,105,[]),
  (63,106,[(121,151,166)]),
  (63,107,[]),
  (63,108,[]),
  (63,109,[]),
  (63,110,[]),
  (63,111,[]),
  (63,112,[]),
  (63,113,[]),
  (63,114,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok17 : checkPairList true c17 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c18 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(63,115,[]),
  (63,116,[]),
  (63,117,[(128,151,152)]),
  (63,118,[]),
  (63,119,[]),
  (63,120,[]),
  (63,121,[]),
  (63,122,[]),
  (63,123,[]),
  (63,124,[]),
  (63,125,[]),
  (63,126,[]),
  (63,127,[]),
  (63,128,[]),
  (63,129,[]),
  (63,130,[]),
  (63,131,[]),
  (63,132,[]),
  (63,133,[]),
  (63,134,[]),
  (63,135,[]),
  (63,136,[]),
  (63,137,[]),
  (63,138,[]),
  (63,139,[]),
  (63,140,[]),
  (63,141,[]),
  (63,142,[]),
  (63,143,[]),
  (63,144,[(162,166,171),(162,166,173),(162,171,173),(166,171,173)]),
  (63,145,[]),
  (63,146,[]),
  (63,147,[(153,158,165)]),
  (63,148,[]),
  (63,149,[]),
  (63,150,[]),
  (63,151,[]),
  (63,152,[]),
  (63,153,[]),
  (63,154,[]),
  (63,155,[]),
  (63,156,[]),
  (63,157,[]),
  (63,158,[]),
  (63,159,[]),
  (63,160,[]),
  (63,161,[]),
  (63,162,[(166,171,173)]),
  (63,163,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok18 : checkPairList true c18 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c19 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(63,164,[]),
  (63,165,[]),
  (63,166,[]),
  (63,167,[]),
  (63,168,[]),
  (63,169,[]),
  (63,170,[]),
  (63,171,[]),
  (63,172,[]),
  (63,173,[]),
  (63,174,[]),
  (63,175,[]),
  (64,65,[]),
  (64,66,[(67,146,156),(83,168,173),(90,110,162)]),
  (64,67,[(79,117,162),(79,117,173),(79,162,173),(117,162,173)]),
  (64,68,[(115,125,175)]),
  (64,69,[(119,159,166)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok19 : checkPairList true c19 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c20 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(64,70,[]),
  (64,71,[]),
  (64,72,[(99,103,142)]),
  (64,73,[(76,83,119)]),
  (64,74,[(114,149,159)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok20 : checkPairList true c20 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c21 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(64,75,[(92,102,152)]),
  (64,76,[]),
  (64,77,[]),
  (64,78,[(81,100,147),(100,132,168)]),
  (64,79,[(117,162,173)]),
  (64,80,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok21 : checkPairList true c21 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c22 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(64,81,[]),
  (64,82,[]),
  (64,83,[]),
  (64,84,[]),
  (64,85,[(104,110,124)]),
  (64,86,[(138,167,174)]),
  (64,87,[(108,133,141)]),
  (64,88,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok22 : checkPairList true c22 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c23 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(64,89,[]),
  (64,90,[]),
  (64,91,[]),
  (64,92,[]),
  (64,93,[(116,147,152),(141,152,163)]),
  (64,94,[(100,124,168),(101,132,168),(101,132,173),(101,168,173),(132,168,173),(147,161,174)]),
  (64,95,[(145,159,166)]),
  (64,96,[(103,154,174)]),
  (64,97,[])]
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

end Conjectures.TriangleLogSaving.Ok03.Alt49
