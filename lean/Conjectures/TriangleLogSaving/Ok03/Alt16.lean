import Conjectures.TriangleLogSaving.Ok03.Base

/- SPDX-License-Identifier: Apache-2.0 -/

namespace Conjectures.TriangleLogSaving.Ok03.Alt16

open Conjectures.TriangleLogSaving.Ok03.Base

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c0 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(12,31,[(64,90,109)]),
  (12,32,[(94,99,174)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok0 : checkPairList true c0 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c1 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(12,33,[(54,62,64)]),
  (12,34,[]),
  (12,35,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok1 : checkPairList true c1 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c2 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(12,36,[]),
  (12,37,[(55,111,136)]),
  (12,38,[(42,81,126),(45,60,115)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok2 : checkPairList true c2 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c3 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(12,39,[]),
  (12,40,[]),
  (12,41,[(48,61,76)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok3 : checkPairList true c3 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c4 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(12,42,[(59,83,97)]),
  (12,43,[(56,89,132),(72,93,172),(99,112,164)]),
  (12,44,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok4 : checkPairList true c4 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c5 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(12,45,[]),
  (12,46,[]),
  (12,47,[(54,86,135)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok5 : checkPairList true c5 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c6 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(12,48,[(152,163,174)]),
  (12,49,[(79,86,149)]),
  (12,50,[]),
  (12,51,[(91,121,153)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok6 : checkPairList true c6 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c7 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(12,52,[]),
  (12,53,[]),
  (12,54,[]),
  (12,55,[(72,101,145),(91,113,154)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok7 : checkPairList true c7 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c8 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(12,56,[(117,132,157)]),
  (12,57,[(82,129,142)]),
  (12,58,[(152,153,160)]),
  (12,59,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok8 : checkPairList true c8 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c9 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(12,60,[(62,103,140),(64,70,97)]),
  (12,61,[]),
  (12,62,[]),
  (12,63,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok9 : checkPairList true c9 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c10 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(12,64,[]),
  (12,65,[]),
  (12,66,[(105,125,153)]),
  (12,67,[]),
  (12,68,[(81,86,171)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok10 : checkPairList true c10 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c11 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(12,69,[(101,135,146),(124,146,166)]),
  (12,70,[]),
  (12,71,[]),
  (12,72,[]),
  (12,73,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok11 : checkPairList true c11 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c12 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(12,74,[(114,149,159)]),
  (12,75,[]),
  (12,76,[(83,103,151)]),
  (12,77,[]),
  (12,78,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok12 : checkPairList true c12 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c13 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(12,79,[]),
  (12,80,[(94,137,149)]),
  (12,81,[]),
  (12,82,[]),
  (12,83,[]),
  (12,84,[]),
  (12,85,[]),
  (12,86,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok13 : checkPairList true c13 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c14 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(12,87,[]),
  (12,88,[]),
  (12,89,[]),
  (12,90,[(125,138,149),(144,145,175)]),
  (12,91,[]),
  (12,92,[]),
  (12,93,[]),
  (12,94,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok14 : checkPairList true c14 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c15 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(12,95,[]),
  (12,96,[]),
  (12,97,[]),
  (12,98,[]),
  (12,99,[(101,118,136)]),
  (12,100,[]),
  (12,101,[]),
  (12,102,[(106,108,133)]),
  (12,103,[]),
  (12,104,[]),
  (12,105,[]),
  (12,106,[]),
  (12,107,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok15 : checkPairList true c15 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c16 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(12,108,[]),
  (12,109,[]),
  (12,110,[]),
  (12,111,[]),
  (12,112,[]),
  (12,113,[]),
  (12,114,[]),
  (12,115,[]),
  (12,116,[]),
  (12,117,[]),
  (12,118,[]),
  (12,119,[]),
  (12,120,[]),
  (12,121,[]),
  (12,122,[]),
  (12,123,[]),
  (12,124,[]),
  (12,125,[]),
  (12,126,[]),
  (12,127,[]),
  (12,128,[]),
  (12,129,[]),
  (12,130,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok16 : checkPairList true c16 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c17 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(12,131,[]),
  (12,132,[]),
  (12,133,[]),
  (12,134,[]),
  (12,135,[]),
  (12,136,[]),
  (12,137,[]),
  (12,138,[]),
  (12,139,[]),
  (12,140,[]),
  (12,141,[]),
  (12,142,[]),
  (12,143,[]),
  (12,144,[]),
  (12,145,[]),
  (12,146,[]),
  (12,147,[]),
  (12,148,[]),
  (12,149,[(158,162,175)]),
  (12,150,[]),
  (12,151,[]),
  (12,152,[]),
  (12,153,[]),
  (12,154,[]),
  (12,155,[]),
  (12,156,[(157,162,166)]),
  (12,157,[]),
  (12,158,[]),
  (12,159,[]),
  (12,160,[]),
  (12,161,[]),
  (12,162,[]),
  (12,163,[]),
  (12,164,[]),
  (12,165,[]),
  (12,166,[]),
  (12,167,[]),
  (12,168,[]),
  (12,169,[]),
  (12,170,[]),
  (12,171,[]),
  (12,172,[]),
  (12,173,[]),
  (12,174,[]),
  (12,175,[]),
  (13,14,[(63,127,158)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok17 : checkPairList true c17 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c18 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(13,15,[(61,71,148),(104,122,142)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok18 : checkPairList true c18 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c19 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(13,16,[(40,128,130),(55,154,156)]),
  (13,17,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok19 : checkPairList true c19 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c20 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(13,18,[(50,57,170)]),
  (13,19,[(34,67,174)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok20 : checkPairList true c20 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c21 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(13,20,[(79,145,169)]),
  (13,21,[(99,102,132)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok21 : checkPairList true c21 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c22 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(13,22,[(23,56,135),(50,133,149)]),
  (13,23,[(25,116,133),(54,98,170),(59,96,128),(111,142,163)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok22 : checkPairList true c22 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c23 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(13,24,[(35,79,116),(38,108,160)]),
  (13,25,[(40,120,173)])]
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

end Conjectures.TriangleLogSaving.Ok03.Alt16
