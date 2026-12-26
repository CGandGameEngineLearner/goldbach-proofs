import Conjectures.TriangleLogSaving.Ok03.Base

/- SPDX-License-Identifier: Apache-2.0 -/

namespace Conjectures.TriangleLogSaving.Ok03.Alt20

open Conjectures.TriangleLogSaving.Ok03.Base

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c0 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(16,17,[(53,77,170),(73,152,153)]),
  (16,18,[(76,86,112)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok0 : checkPairList true c0 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c1 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(16,19,[(43,101,172),(46,62,151)]),
  (16,20,[(23,33,117),(27,105,126)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok1 : checkPairList true c1 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c2 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(16,21,[(23,35,99),(27,86,115)]),
  (16,22,[(62,67,112)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok2 : checkPairList true c2 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c3 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(16,23,[(63,140,175)]),
  (16,24,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok3 : checkPairList true c3 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c4 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(16,25,[]),
  (16,26,[(32,33,173),(70,98,136)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok4 : checkPairList true c4 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c5 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(16,27,[(70,102,108),(121,142,175)]),
  (16,28,[(103,110,112)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok5 : checkPairList true c5 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c6 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(16,29,[]),
  (16,30,[(78,102,109),(90,126,129)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok6 : checkPairList true c6 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c7 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(16,31,[(36,39,124),(81,131,161)]),
  (16,32,[(44,50,142),(44,84,90),(51,106,128)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok7 : checkPairList true c7 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c8 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(16,33,[(56,142,150)]),
  (16,34,[(41,81,142),(43,136,142),(56,73,161),(59,94,122)]),
  (16,35,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok8 : checkPairList true c8 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c9 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(16,36,[]),
  (16,37,[]),
  (16,38,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok9 : checkPairList true c9 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c10 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(16,39,[(89,131,164)]),
  (16,40,[(134,135,152)]),
  (16,41,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok10 : checkPairList true c10 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c11 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(16,42,[]),
  (16,43,[(56,89,132),(66,100,165)]),
  (16,44,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok11 : checkPairList true c11 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c12 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(16,45,[(59,117,125)]),
  (16,46,[]),
  (16,47,[(59,126,159)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok12 : checkPairList true c12 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c13 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(16,48,[]),
  (16,49,[]),
  (16,50,[]),
  (16,51,[(89,90,121),(93,95,146)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok13 : checkPairList true c13 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c14 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(16,52,[(99,115,128)]),
  (16,53,[]),
  (16,54,[(79,148,151)]),
  (16,55,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok14 : checkPairList true c14 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c15 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(16,56,[]),
  (16,57,[]),
  (16,58,[]),
  (16,59,[(63,79,122)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok15 : checkPairList true c15 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c16 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(16,60,[(77,96,123)]),
  (16,61,[]),
  (16,62,[]),
  (16,63,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok16 : checkPairList true c16 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c17 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(16,64,[]),
  (16,65,[]),
  (16,66,[]),
  (16,67,[(68,77,134)]),
  (16,68,[(95,128,135)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok17 : checkPairList true c17 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c18 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(16,69,[]),
  (16,70,[(116,157,168)]),
  (16,71,[]),
  (16,72,[(87,128,130)]),
  (16,73,[(110,123,156)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok18 : checkPairList true c18 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c19 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(16,74,[(114,149,159)]),
  (16,75,[(84,88,138)]),
  (16,76,[]),
  (16,77,[(123,158,171),(124,136,172)]),
  (16,78,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok19 : checkPairList true c19 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c20 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(16,79,[]),
  (16,80,[(113,129,154)]),
  (16,81,[]),
  (16,82,[(146,158,163)]),
  (16,83,[]),
  (16,84,[]),
  (16,85,[]),
  (16,86,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok20 : checkPairList true c20 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c21 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(16,87,[(125,129,153)]),
  (16,88,[(102,119,138)]),
  (16,89,[]),
  (16,90,[]),
  (16,91,[]),
  (16,92,[]),
  (16,93,[(146,162,174)]),
  (16,94,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok21 : checkPairList true c21 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c22 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(16,95,[]),
  (16,96,[]),
  (16,97,[]),
  (16,98,[]),
  (16,99,[]),
  (16,100,[]),
  (16,101,[]),
  (16,102,[]),
  (16,103,[]),
  (16,104,[]),
  (16,105,[]),
  (16,106,[]),
  (16,107,[])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem ok22 : checkPairList true c22 = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private def c23 : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(16,108,[]),
  (16,109,[(119,136,161)]),
  (16,110,[]),
  (16,111,[]),
  (16,112,[]),
  (16,113,[]),
  (16,114,[(122,134,165)]),
  (16,115,[]),
  (16,116,[]),
  (16,117,[]),
  (16,118,[]),
  (16,119,[(160,161,173)]),
  (16,120,[]),
  (16,121,[]),
  (16,122,[]),
  (16,123,[]),
  (16,124,[]),
  (16,125,[]),
  (16,126,[])]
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

end Conjectures.TriangleLogSaving.Ok03.Alt20
