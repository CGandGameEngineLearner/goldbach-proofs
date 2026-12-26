import Conjectures.TriangleLogSaving.Ok03.Base

/- SPDX-License-Identifier: Apache-2.0 -/

namespace Conjectures.TriangleLogSaving.Ok03.Alt25

open Conjectures.TriangleLogSaving.Ok03.Base

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c0 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(21,25,[(38,128,139),(123,138,174)]),
  (21,26,[(73,108,154)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok0 : checkPairList true c0 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c1 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(21,27,[(83,132,144),(96,130,142)]),
  (21,28,[(150,158,166)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok1 : checkPairList true c1 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c2 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(21,29,[(39,77,115),(84,154,168)]),
  (21,30,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok2 : checkPairList true c2 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c3 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(21,31,[]),
  (21,32,[(37,67,130),(45,90,138)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok3 : checkPairList true c3 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c4 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(21,33,[(96,129,155)]),
  (21,34,[]),
  (21,35,[(62,86,89),(85,91,130)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok4 : checkPairList true c4 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c5 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(21,36,[]),
  (21,37,[]),
  (21,38,[(41,114,164)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok5 : checkPairList true c5 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c6 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(21,39,[]),
  (21,40,[(67,73,87)]),
  (21,41,[(102,131,173)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok6 : checkPairList true c6 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c7 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(21,42,[]),
  (21,43,[(44,127,153),(56,89,132)]),
  (21,44,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok7 : checkPairList true c7 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c8 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(21,45,[]),
  (21,46,[(72,122,150),(82,133,167),(90,119,158)]),
  (21,47,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok8 : checkPairList true c8 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c9 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(21,48,[(61,83,121),(75,84,123)]),
  (21,49,[]),
  (21,50,[]),
  (21,51,[(70,82,159),(76,83,92)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok9 : checkPairList true c9 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c10 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(21,52,[]),
  (21,53,[(68,90,152),(115,133,140)]),
  (21,54,[]),
  (21,55,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok10 : checkPairList true c10 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c11 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(21,56,[(68,119,128),(98,100,156)]),
  (21,57,[(63,74,110)]),
  (21,58,[]),
  (21,59,[(133,162,171)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok11 : checkPairList true c11 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c12 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(21,60,[]),
  (21,61,[(107,116,152)]),
  (21,62,[]),
  (21,63,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok12 : checkPairList true c12 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c13 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(21,64,[(80,116,156)]),
  (21,65,[]),
  (21,66,[]),
  (21,67,[]),
  (21,68,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok13 : checkPairList true c13 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c14 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(21,69,[(86,150,158)]),
  (21,70,[(72,144,172),(118,133,134)]),
  (21,71,[(93,140,159),(108,133,157)]),
  (21,72,[(83,100,127)]),
  (21,73,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok14 : checkPairList true c14 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c15 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(21,74,[(114,149,159)]),
  (21,75,[]),
  (21,76,[(82,114,138)]),
  (21,77,[]),
  (21,78,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok15 : checkPairList true c15 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c16 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(21,79,[]),
  (21,80,[]),
  (21,81,[(88,116,153)]),
  (21,82,[(124,158,162)]),
  (21,83,[]),
  (21,84,[]),
  (21,85,[]),
  (21,86,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok16 : checkPairList true c16 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c17 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(21,87,[]),
  (21,88,[]),
  (21,89,[]),
  (21,90,[]),
  (21,91,[]),
  (21,92,[(103,145,159)]),
  (21,93,[(109,153,172)]),
  (21,94,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok17 : checkPairList true c17 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c18 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(21,95,[]),
  (21,96,[]),
  (21,97,[]),
  (21,98,[]),
  (21,99,[]),
  (21,100,[]),
  (21,101,[]),
  (21,102,[]),
  (21,103,[]),
  (21,104,[]),
  (21,105,[]),
  (21,106,[]),
  (21,107,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok18 : checkPairList true c18 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c19 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(21,108,[]),
  (21,109,[]),
  (21,110,[]),
  (21,111,[]),
  (21,112,[]),
  (21,113,[]),
  (21,114,[]),
  (21,115,[]),
  (21,116,[]),
  (21,117,[]),
  (21,118,[(127,130,135)]),
  (21,119,[]),
  (21,120,[]),
  (21,121,[]),
  (21,122,[]),
  (21,123,[]),
  (21,124,[]),
  (21,125,[]),
  (21,126,[]),
  (21,127,[]),
  (21,128,[]),
  (21,129,[]),
  (21,130,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok19 : checkPairList true c19 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c20 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(21,131,[]),
  (21,132,[]),
  (21,133,[(134,137,175),(142,153,157)]),
  (21,134,[]),
  (21,135,[]),
  (21,136,[]),
  (21,137,[]),
  (21,138,[]),
  (21,139,[]),
  (21,140,[]),
  (21,141,[]),
  (21,142,[]),
  (21,143,[]),
  (21,144,[]),
  (21,145,[]),
  (21,146,[]),
  (21,147,[]),
  (21,148,[]),
  (21,149,[]),
  (21,150,[]),
  (21,151,[]),
  (21,152,[]),
  (21,153,[]),
  (21,154,[]),
  (21,155,[]),
  (21,156,[]),
  (21,157,[]),
  (21,158,[]),
  (21,159,[]),
  (21,160,[]),
  (21,161,[]),
  (21,162,[]),
  (21,163,[]),
  (21,164,[]),
  (21,165,[]),
  (21,166,[]),
  (21,167,[]),
  (21,168,[]),
  (21,169,[]),
  (21,170,[]),
  (21,171,[]),
  (21,172,[]),
  (21,173,[]),
  (21,174,[]),
  (21,175,[]),
  (22,23,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok20 : checkPairList true c20 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c21 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(22,24,[(48,70,173),(65,95,148)]),
  (22,25,[(61,70,80)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok21 : checkPairList true c21 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c22 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(22,26,[(32,63,97),(47,75,96)]),
  (22,27,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok22 : checkPairList true c22 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c23 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(22,28,[])]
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

end Conjectures.TriangleLogSaving.Ok03.Alt25
