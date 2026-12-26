import Conjectures.TriangleLogSaving.Ok03.Base

/- SPDX-License-Identifier: Apache-2.0 -/

namespace Conjectures.TriangleLogSaving.Ok03.Alt33

open Conjectures.TriangleLogSaving.Ok03.Base

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c0 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(30,63,[]),
  (30,64,[]),
  (30,65,[(73,91,144),(80,104,170)]),
  (30,66,[]),
  (30,67,[(134,136,152)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok0 : checkPairList true c0 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c1 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(30,68,[(101,108,148),(155,161,171)]),
  (30,69,[(86,103,116),(87,99,146),(87,99,168),(87,146,168),(95,116,123),(99,146,168),(101,108,116),(116,156,159)]),
  (30,70,[]),
  (30,71,[(85,133,174),(122,152,163),(124,147,167),(155,168,170)]),
  (30,72,[(83,123,143)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok1 : checkPairList true c1 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c2 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(30,73,[(105,117,153)]),
  (30,74,[(114,149,159)]),
  (30,75,[(122,146,159)]),
  (30,76,[]),
  (30,77,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok2 : checkPairList true c2 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c3 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(30,78,[]),
  (30,79,[]),
  (30,80,[(112,123,137)]),
  (30,81,[]),
  (30,82,[]),
  (30,83,[]),
  (30,84,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok3 : checkPairList true c3 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c4 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(30,85,[(93,94,108)]),
  (30,86,[]),
  (30,87,[(99,146,168),(119,143,168)]),
  (30,88,[]),
  (30,89,[]),
  (30,90,[(103,104,122),(120,124,144)]),
  (30,91,[]),
  (30,92,[(139,156,158)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok4 : checkPairList true c4 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c5 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(30,93,[]),
  (30,94,[]),
  (30,95,[]),
  (30,96,[(133,151,153)]),
  (30,97,[]),
  (30,98,[]),
  (30,99,[]),
  (30,100,[(111,131,137)]),
  (30,101,[(104,122,155),(104,140,149)]),
  (30,102,[]),
  (30,103,[(122,125,168)]),
  (30,104,[(113,126,129)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok5 : checkPairList true c5 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c6 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(30,105,[(126,171,174),(142,144,166)]),
  (30,106,[]),
  (30,107,[(122,149,163),(125,149,168)]),
  (30,108,[]),
  (30,109,[(130,163,168)]),
  (30,110,[]),
  (30,111,[]),
  (30,112,[]),
  (30,113,[]),
  (30,114,[]),
  (30,115,[]),
  (30,116,[]),
  (30,117,[]),
  (30,118,[]),
  (30,119,[]),
  (30,120,[]),
  (30,121,[]),
  (30,122,[]),
  (30,123,[(143,158,159)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok6 : checkPairList true c6 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c7 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(30,124,[]),
  (30,125,[]),
  (30,126,[]),
  (30,127,[]),
  (30,128,[]),
  (30,129,[(140,154,163)]),
  (30,130,[]),
  (30,131,[]),
  (30,132,[]),
  (30,133,[]),
  (30,134,[]),
  (30,135,[]),
  (30,136,[]),
  (30,137,[(146,148,154)]),
  (30,138,[]),
  (30,139,[]),
  (30,140,[]),
  (30,141,[]),
  (30,142,[]),
  (30,143,[(163,165,168)]),
  (30,144,[]),
  (30,145,[]),
  (30,146,[]),
  (30,147,[]),
  (30,148,[]),
  (30,149,[]),
  (30,150,[(163,168,171)]),
  (30,151,[]),
  (30,152,[]),
  (30,153,[]),
  (30,154,[]),
  (30,155,[]),
  (30,156,[]),
  (30,157,[]),
  (30,158,[]),
  (30,159,[]),
  (30,160,[]),
  (30,161,[]),
  (30,162,[]),
  (30,163,[]),
  (30,164,[]),
  (30,165,[]),
  (30,166,[]),
  (30,167,[]),
  (30,168,[]),
  (30,169,[]),
  (30,170,[]),
  (30,171,[]),
  (30,172,[]),
  (30,173,[]),
  (30,174,[]),
  (30,175,[]),
  (31,32,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok7 : checkPairList true c7 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c8 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,33,[]),
  (31,34,[(67,109,115)]),
  (31,35,[(37,64,92)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok8 : checkPairList true c8 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c9 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,36,[(54,100,127),(65,72,127),(65,135,163),(77,93,145),(92,94,134),(96,163,168),(105,166,173)]),
  (31,37,[(46,141,173)]),
  (31,38,[(43,98,126),(93,131,136)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok9 : checkPairList true c9 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c10 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,39,[(46,123,168),(50,71,172),(62,66,83),(126,133,149)]),
  (31,40,[(59,122,141),(72,124,154)]),
  (31,41,[(101,119,144)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok10 : checkPairList true c10 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c11 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,42,[(50,77,161),(76,113,148),(97,105,168)]),
  (31,43,[(56,89,132),(165,168,172)]),
  (31,44,[(73,94,116)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok11 : checkPairList true c11 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c12 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,45,[(52,107,136)]),
  (31,46,[(75,107,108),(87,90,113)]),
  (31,47,[(56,152,156)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok12 : checkPairList true c12 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c13 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,48,[]),
  (31,49,[(72,147,154),(76,157,165),(80,158,175),(98,102,168)]),
  (31,50,[(69,157,173),(92,99,172)]),
  (31,51,[(67,78,124),(85,105,164)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok13 : checkPairList true c13 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c14 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,52,[(65,125,161),(73,155,175),(101,149,152),(113,156,170)]),
  (31,53,[(61,164,166)]),
  (31,54,[(56,82,167),(79,99,138),(101,168,175),(126,139,171)]),
  (31,55,[(82,106,127),(90,92,159)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok14 : checkPairList true c14 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c15 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,56,[(58,76,142),(71,122,145),(74,87,92)]),
  (31,57,[(149,157,171)]),
  (31,58,[(98,141,168),(98,154,172)]),
  (31,59,[(85,137,174),(89,103,115)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok15 : checkPairList true c15 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c16 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,60,[]),
  (31,61,[(71,88,143)]),
  (31,62,[(110,129,149)]),
  (31,63,[(64,66,107),(73,89,158),(95,131,150),(105,158,159)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok16 : checkPairList true c16 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c17 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,64,[(71,122,169),(89,153,158)]),
  (31,65,[]),
  (31,66,[(138,152,161),(141,144,174)]),
  (31,67,[(127,142,149)]),
  (31,68,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok17 : checkPairList true c17 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c18 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,69,[(115,164,175)]),
  (31,70,[(73,76,134),(84,115,147),(89,103,157),(149,152,168)]),
  (31,71,[(75,134,175),(82,98,122),(122,152,163)]),
  (31,72,[(148,166,175)]),
  (31,73,[(85,140,142),(130,155,161)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok18 : checkPairList true c18 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c19 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,74,[(92,141,144),(114,149,159)]),
  (31,75,[(94,108,173),(121,135,169)]),
  (31,76,[]),
  (31,77,[(87,99,165),(105,125,171)]),
  (31,78,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok19 : checkPairList true c19 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c20 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,79,[]),
  (31,80,[(104,131,146)]),
  (31,81,[]),
  (31,82,[]),
  (31,83,[]),
  (31,84,[]),
  (31,85,[(97,160,166),(98,103,115),(98,150,158)]),
  (31,86,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok20 : checkPairList true c20 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c21 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,87,[]),
  (31,88,[]),
  (31,89,[(107,144,164)]),
  (31,90,[(125,134,159)]),
  (31,91,[]),
  (31,92,[(94,108,114)]),
  (31,93,[]),
  (31,94,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok21 : checkPairList true c21 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c22 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,95,[]),
  (31,96,[(122,149,151)]),
  (31,97,[]),
  (31,98,[]),
  (31,99,[]),
  (31,100,[]),
  (31,101,[(112,140,150)]),
  (31,102,[(109,166,172)]),
  (31,103,[(118,125,154)]),
  (31,104,[]),
  (31,105,[]),
  (31,106,[]),
  (31,107,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok22 : checkPairList true c22 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c23 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,108,[]),
  (31,109,[]),
  (31,110,[]),
  (31,111,[]),
  (31,112,[(138,155,167)]),
  (31,113,[(161,168,171)]),
  (31,114,[]),
  (31,115,[(127,134,168),(136,155,169)]),
  (31,116,[(118,159,161)]),
  (31,117,[])]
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

end Conjectures.TriangleLogSaving.Ok03.Alt33
