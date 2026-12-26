import Conjectures.TriangleLogSaving.Ok03.Base

/- SPDX-License-Identifier: Apache-2.0 -/

namespace Conjectures.TriangleLogSaving.Ok03.Orig33

open Conjectures.TriangleLogSaving.Ok03.Base

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c0 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(30,63,[(143,168,173)]),
  (30,64,[(79,110,127)]),
  (30,65,[(76,122,133),(80,104,170),(82,103,152),(89,101,113)]),
  (30,66,[(105,112,115)]),
  (30,67,[(85,113,172)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok0 : checkPairList false c0 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c1 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(30,68,[(143,153,170)]),
  (30,69,[]),
  (30,70,[(94,128,154),(97,140,172)]),
  (30,71,[]),
  (30,72,[(74,108,136),(97,168,171),(99,138,171)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok1 : checkPairList false c1 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c2 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(30,73,[(98,126,128)]),
  (30,74,[]),
  (30,75,[]),
  (30,76,[(108,115,172)]),
  (30,77,[(153,168,171)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok2 : checkPairList false c2 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c3 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(30,78,[]),
  (30,79,[(81,135,136)]),
  (30,80,[]),
  (30,81,[]),
  (30,82,[]),
  (30,83,[]),
  (30,84,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok3 : checkPairList false c3 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c4 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(30,85,[(97,125,135)]),
  (30,86,[(91,106,151)]),
  (30,87,[(132,138,158)]),
  (30,88,[]),
  (30,89,[]),
  (30,90,[(100,141,151),(100,141,153),(100,151,153),(141,151,153)]),
  (30,91,[]),
  (30,92,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok4 : checkPairList false c4 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c5 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(30,93,[]),
  (30,94,[]),
  (30,95,[]),
  (30,96,[]),
  (30,97,[]),
  (30,98,[]),
  (30,99,[]),
  (30,100,[(141,151,153)]),
  (30,101,[]),
  (30,102,[(108,117,119)]),
  (30,103,[]),
  (30,104,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok5 : checkPairList false c5 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c6 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(30,105,[(110,134,158),(111,145,165),(111,145,168),(111,165,168),(145,165,168)]),
  (30,106,[]),
  (30,107,[]),
  (30,108,[]),
  (30,109,[]),
  (30,110,[(125,135,145)]),
  (30,111,[(145,165,168)]),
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
  (30,123,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok6 : checkPairList false c6 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c7 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(30,124,[]),
  (30,125,[]),
  (30,126,[]),
  (30,127,[]),
  (30,128,[]),
  (30,129,[]),
  (30,130,[]),
  (30,131,[]),
  (30,132,[]),
  (30,133,[]),
  (30,134,[]),
  (30,135,[]),
  (30,136,[]),
  (30,137,[]),
  (30,138,[]),
  (30,139,[]),
  (30,140,[]),
  (30,141,[]),
  (30,142,[]),
  (30,143,[]),
  (30,144,[]),
  (30,145,[]),
  (30,146,[]),
  (30,147,[]),
  (30,148,[]),
  (30,149,[]),
  (30,150,[]),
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
private theorem ok7 : checkPairList false c7 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c8 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,33,[(40,115,156),(44,94,147),(66,74,85)]),
  (31,34,[(43,108,160),(142,150,170)]),
  (31,35,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok8 : checkPairList false c8 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c9 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,36,[(41,134,158),(50,169,173),(56,103,173),(66,74,77),(66,90,157),(66,109,111)]),
  (31,37,[(39,53,89),(46,141,173)]),
  (31,38,[(65,77,115),(95,139,159)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok9 : checkPairList false c9 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c10 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,39,[(46,125,164),(47,77,174),(56,67,152),(70,78,170),(71,88,168)]),
  (31,40,[(85,140,142),(121,125,152)]),
  (31,41,[(65,93,144)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok10 : checkPairList false c10 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c11 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,42,[]),
  (31,43,[(93,143,166),(104,113,138)]),
  (31,44,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok11 : checkPairList false c11 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c12 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,45,[(49,114,145)]),
  (31,46,[]),
  (31,47,[(72,81,90),(72,81,101),(72,90,101),(79,82,172),(81,90,101)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok12 : checkPairList false c12 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c13 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,48,[(50,106,129),(81,127,171)]),
  (31,49,[(52,77,174)]),
  (31,50,[(68,125,138),(80,88,89),(80,88,102),(80,88,146),(80,88,160),(80,88,171),(80,89,102),(80,89,146),(80,89,160),(80,89,171),(80,102,146),(80,102,160),(80,102,171),(80,146,160),(80,146,171),(80,160,171),(88,89,102),(88,89,146),(88,89,160),(88,89,171),(88,102,146),(88,102,160),(88,102,171),(88,146,160),(88,146,171),(88,160,171),(89,102,146),(89,102,160),(89,102,171),(89,146,160),(89,146,171),(89,160,171),(102,146,160),(102,146,171),(102,160,171),(103,136,144),(146,160,171)]),
  (31,51,[(72,84,121),(96,134,166)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok13 : checkPairList false c13 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c14 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,52,[(66,75,84)]),
  (31,53,[(66,109,150),(68,84,111)]),
  (31,54,[(156,168,172)]),
  (31,55,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok14 : checkPairList false c14 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c15 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,56,[(77,160,175)]),
  (31,57,[(104,154,159),(125,170,171)]),
  (31,58,[(73,88,153),(79,110,118),(110,124,156),(118,119,169)]),
  (31,59,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok15 : checkPairList false c15 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c16 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,60,[]),
  (31,61,[]),
  (31,62,[(89,142,147),(93,105,146),(141,151,163)]),
  (31,63,[(101,123,156)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok16 : checkPairList false c16 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c17 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,64,[(75,134,172)]),
  (31,65,[]),
  (31,66,[(125,135,171)]),
  (31,67,[]),
  (31,68,[(86,123,141),(103,131,152)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok17 : checkPairList false c17 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c18 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,69,[(88,121,156)]),
  (31,70,[(82,96,111),(108,124,135)]),
  (31,71,[]),
  (31,72,[(74,140,160),(81,90,101),(117,130,153)]),
  (31,73,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok18 : checkPairList false c18 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c19 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,74,[]),
  (31,75,[(84,123,157),(111,125,155)]),
  (31,76,[]),
  (31,77,[(89,110,134),(92,114,158),(92,155,163),(114,130,152)]),
  (31,78,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok19 : checkPairList false c19 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c20 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,79,[]),
  (31,80,[(88,89,102),(88,89,146),(88,89,160),(88,89,171),(88,102,146),(88,102,160),(88,102,171),(88,146,160),(88,146,171),(88,160,171),(89,102,146),(89,102,160),(89,102,171),(89,146,160),(89,146,171),(89,160,171),(102,146,160),(102,146,171),(102,160,171),(137,148,159),(146,160,171)]),
  (31,81,[(94,149,157),(107,121,148)]),
  (31,82,[]),
  (31,83,[]),
  (31,84,[(141,156,159)]),
  (31,85,[]),
  (31,86,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok20 : checkPairList false c20 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c21 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,87,[]),
  (31,88,[(89,102,146),(89,102,160),(89,102,171),(89,146,160),(89,146,171),(89,160,171),(102,146,160),(102,146,171),(102,160,171),(146,160,171)]),
  (31,89,[(102,146,160),(102,146,171),(102,160,171),(125,148,168),(146,160,171)]),
  (31,90,[(125,134,159)]),
  (31,91,[(118,126,173)]),
  (31,92,[(94,111,170)]),
  (31,93,[(109,145,146)]),
  (31,94,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok21 : checkPairList false c21 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c22 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,95,[(97,116,175)]),
  (31,96,[]),
  (31,97,[]),
  (31,98,[]),
  (31,99,[]),
  (31,100,[]),
  (31,101,[]),
  (31,102,[(108,113,134),(146,160,171)]),
  (31,103,[]),
  (31,104,[]),
  (31,105,[]),
  (31,106,[]),
  (31,107,[(135,152,154)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok22 : checkPairList false c22 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c23 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(31,108,[(121,157,171)]),
  (31,109,[]),
  (31,110,[]),
  (31,111,[]),
  (31,112,[(148,151,164)]),
  (31,113,[]),
  (31,114,[(155,172,173)]),
  (31,115,[]),
  (31,116,[]),
  (31,117,[(129,133,156)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok23 : checkPairList false c23 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
def shardPairs : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  (c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ (c6 ++ (c7 ++ (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23)))))))))))))))))))))))

set_option maxHeartbeats 8000000 in
theorem shard_ok : checkPairList false shardPairs = true :=
  (checkPairList_append false c0 (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ (c6 ++ (c7 ++ (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23)))))))))))))))))))))) ok0 (checkPairList_append false c1 (c2 ++ (c3 ++ (c4 ++ (c5 ++ (c6 ++ (c7 ++ (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23))))))))))))))))))))) ok1 (checkPairList_append false c2 (c3 ++ (c4 ++ (c5 ++ (c6 ++ (c7 ++ (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23)))))))))))))))))))) ok2 (checkPairList_append false c3 (c4 ++ (c5 ++ (c6 ++ (c7 ++ (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23))))))))))))))))))) ok3 (checkPairList_append false c4 (c5 ++ (c6 ++ (c7 ++ (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23)))))))))))))))))) ok4 (checkPairList_append false c5 (c6 ++ (c7 ++ (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23))))))))))))))))) ok5 (checkPairList_append false c6 (c7 ++ (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23)))))))))))))))) ok6 (checkPairList_append false c7 (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23))))))))))))))) ok7 (checkPairList_append false c8 (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23)))))))))))))) ok8 (checkPairList_append false c9 (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23))))))))))))) ok9 (checkPairList_append false c10 (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23)))))))))))) ok10 (checkPairList_append false c11 (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23))))))))))) ok11 (checkPairList_append false c12 (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23)))))))))) ok12 (checkPairList_append false c13 (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23))))))))) ok13 (checkPairList_append false c14 (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23)))))))) ok14 (checkPairList_append false c15 (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23))))))) ok15 (checkPairList_append false c16 (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23)))))) ok16 (checkPairList_append false c17 (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23))))) ok17 (checkPairList_append false c18 (c19 ++ (c20 ++ (c21 ++ (c22 ++ c23)))) ok18 (checkPairList_append false c19 (c20 ++ (c21 ++ (c22 ++ c23))) ok19 (checkPairList_append false c20 (c21 ++ (c22 ++ c23)) ok20 (checkPairList_append false c21 (c22 ++ c23) ok21 (checkPairList_append false c22 c23 ok22 ok23)))))))))))))))))))))))

end Conjectures.TriangleLogSaving.Ok03.Orig33
