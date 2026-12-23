import Conjectures.CenterManuscripts.FujiiCriticalExponent.Sweep

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean
https://github.com/GFRIEND-Eunha-Yuju/fujii-conjectures-lean
Revision 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15
Ziyu Neroli, On the Fujii conjectures, formalization hosted by Taoyu Zhu.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Modified for the Goldbach statement and the verified FujiiOriginalFailure library.
Sources: FiniteRace, Certificate, regenerated integer witnesses
-/

namespace Fujii.FiniteRace

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b26833 : Segment 26833 26861 1 0 0 18 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem part_4_0 : Segment 26833 26861 1 0 0 18 :=
  b26833

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b26861 : Segment 26861 26862 0 (-1) (-1) 2 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem part_5_0 : Segment 26861 26862 0 (-1) (-1) 2 :=
  b26861

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b26862 : Segment 26862 26927 (-1) 0 (-1) 44 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem part_6_0 : Segment 26862 26927 (-1) 0 (-1) 44 :=
  b26862

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b26927 : Segment 26927 28975 0 15 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b28975 : Segment 28975 31023 15 13 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b31023 : Segment 31023 33071 13 17 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b33071 : Segment 33071 35119 17 28 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b35119 : Segment 35119 37167 28 28 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b37167 : Segment 37167 39215 28 25 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b39215 : Segment 39215 41263 25 35 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b41263 : Segment 41263 43311 35 35 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b43311 : Segment 43311 45359 35 31 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b45359 : Segment 45359 47407 31 30 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b47407 : Segment 47407 49455 30 24 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b49455 : Segment 49455 51503 24 37 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b51503 : Segment 51503 53551 37 25 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b53551 : Segment 53551 55599 25 20 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b55599 : Segment 55599 57647 20 19 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b57647 : Segment 57647 59695 19 15 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b59695 : Segment 59695 61743 15 17 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b61743 : Segment 61743 63791 17 27 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b63791 : Segment 63791 65839 27 25 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b65839 : Segment 65839 67887 25 20 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b67887 : Segment 67887 69935 20 36 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b69935 : Segment 69935 71983 36 27 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b71983 : Segment 71983 74031 27 31 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b74031 : Segment 74031 76079 31 23 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b76079 : Segment 76079 78127 23 36 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b78127 : Segment 78127 80175 36 31 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b80175 : Segment 80175 82223 31 27 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b82223 : Segment 82223 84271 27 30 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b84271 : Segment 84271 86319 30 26 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b86319 : Segment 86319 88367 26 18 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b88367 : Segment 88367 90415 18 24 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b90415 : Segment 90415 92463 24 21 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b92463 : Segment 92463 94511 21 32 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b94511 : Segment 94511 96559 32 22 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b96559 : Segment 96559 98607 22 34 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b98607 : Segment 98607 100655 34 23 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b100655 : Segment 100655 102703 23 21 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b102703 : Segment 102703 104751 21 32 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b104751 : Segment 104751 106799 32 43 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b106799 : Segment 106799 108847 43 41 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b108847 : Segment 108847 110895 41 44 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b110895 : Segment 110895 112943 44 46 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b112943 : Segment 112943 114991 46 37 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b114991 : Segment 114991 117039 37 43 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b117039 : Segment 117039 119087 43 46 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b119087 : Segment 119087 121135 46 57 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b121135 : Segment 121135 123183 57 58 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b123183 : Segment 123183 125231 58 53 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem part_7_0 : Segment 26927 125231 0 53 1 0 :=
  (@segment_join 26927 76079 125231 0 23 53 1 0 0 (@segment_join 26927 51503 76079 0 37 23 1 0 0 (@segment_join 26927 39215 51503 0 25 37 1 0 0 (@segment_join 26927 33071 39215 0 17 25 1 0 0 (@segment_join 26927 28975 33071 0 15 17 1 0 0 b26927 (@segment_join 28975 31023 33071 15 13 17 1 0 0 b28975 b31023)) (@segment_join 33071 35119 39215 17 28 25 1 0 0 b33071 (@segment_join 35119 37167 39215 28 28 25 1 0 0 b35119 b37167))) (@segment_join 39215 45359 51503 25 31 37 1 0 0 (@segment_join 39215 41263 45359 25 35 31 1 0 0 b39215 (@segment_join 41263 43311 45359 35 35 31 1 0 0 b41263 b43311)) (@segment_join 45359 47407 51503 31 30 37 1 0 0 b45359 (@segment_join 47407 49455 51503 30 24 37 1 0 0 b47407 b49455)))) (@segment_join 51503 63791 76079 37 27 23 1 0 0 (@segment_join 51503 57647 63791 37 19 27 1 0 0 (@segment_join 51503 53551 57647 37 25 19 1 0 0 b51503 (@segment_join 53551 55599 57647 25 20 19 1 0 0 b53551 b55599)) (@segment_join 57647 59695 63791 19 15 27 1 0 0 b57647 (@segment_join 59695 61743 63791 15 17 27 1 0 0 b59695 b61743))) (@segment_join 63791 69935 76079 27 36 23 1 0 0 (@segment_join 63791 65839 69935 27 25 36 1 0 0 b63791 (@segment_join 65839 67887 69935 25 20 36 1 0 0 b65839 b67887)) (@segment_join 69935 71983 76079 36 27 23 1 0 0 b69935 (@segment_join 71983 74031 76079 27 31 23 1 0 0 b71983 b74031))))) (@segment_join 76079 100655 125231 23 23 53 1 0 0 (@segment_join 76079 88367 100655 23 18 23 1 0 0 (@segment_join 76079 82223 88367 23 27 18 1 0 0 (@segment_join 76079 78127 82223 23 36 27 1 0 0 b76079 (@segment_join 78127 80175 82223 36 31 27 1 0 0 b78127 b80175)) (@segment_join 82223 84271 88367 27 30 18 1 0 0 b82223 (@segment_join 84271 86319 88367 30 26 18 1 0 0 b84271 b86319))) (@segment_join 88367 94511 100655 18 32 23 1 0 0 (@segment_join 88367 90415 94511 18 24 32 1 0 0 b88367 (@segment_join 90415 92463 94511 24 21 32 1 0 0 b90415 b92463)) (@segment_join 94511 96559 100655 32 22 23 1 0 0 b94511 (@segment_join 96559 98607 100655 22 34 23 1 0 0 b96559 b98607)))) (@segment_join 100655 112943 125231 23 46 53 1 0 0 (@segment_join 100655 106799 112943 23 43 46 1 0 0 (@segment_join 100655 102703 106799 23 21 43 1 0 0 b100655 (@segment_join 102703 104751 106799 21 32 43 1 0 0 b102703 b104751)) (@segment_join 106799 108847 112943 43 41 46 1 0 0 b106799 (@segment_join 108847 110895 112943 41 44 46 1 0 0 b108847 b110895))) (@segment_join 112943 119087 125231 46 46 53 1 0 0 (@segment_join 112943 114991 119087 46 37 46 1 0 0 b112943 (@segment_join 114991 117039 119087 37 43 46 1 0 0 b114991 b117039)) (@segment_join 119087 121135 125231 46 57 53 1 0 0 b119087 (@segment_join 121135 123183 125231 57 58 53 1 0 0 b121135 b123183))))))

end Fujii.FiniteRace
