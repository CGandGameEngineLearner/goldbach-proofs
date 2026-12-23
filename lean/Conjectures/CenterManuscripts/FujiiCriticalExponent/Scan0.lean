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
private theorem b0 : Segment 0 3 0 0 0 3 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem part_0_0 : Segment 0 3 0 0 0 3 :=
  b0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b3 : Segment 3 5 0 1 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem part_1_0 : Segment 3 5 0 1 1 0 :=
  b3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b5 : Segment 5 133 1 3 0 6 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b133 : Segment 133 261 3 4 0 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b261 : Segment 261 389 4 5 0 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b389 : Segment 389 463 5 0 0 2 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem part_2_0 : Segment 5 463 1 0 0 8 :=
  (@segment_join 5 261 463 1 4 0 0 6 2 (@segment_join 5 133 261 1 3 4 0 6 0 b5 b133) (@segment_join 261 389 463 4 5 0 0 0 2 b261 b389))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b463 : Segment 463 2511 0 7 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b2511 : Segment 2511 4559 7 8 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b4559 : Segment 4559 6607 8 12 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b6607 : Segment 6607 8655 12 6 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b8655 : Segment 8655 10703 6 17 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b10703 : Segment 10703 12751 17 14 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b12751 : Segment 12751 14799 14 15 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b14799 : Segment 14799 16847 15 21 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b16847 : Segment 16847 18895 21 18 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b18895 : Segment 18895 20943 18 12 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b20943 : Segment 20943 22991 12 20 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b22991 : Segment 22991 25039 20 15 1 0 :=
  sweep_ok (k := 512) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b25039 : Segment 25039 26831 15 1 1 0 :=
  sweep_ok (k := 448) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem b26831 : Segment 26831 26833 1 1 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem part_3_0 : Segment 463 26833 0 1 1 0 :=
  (@segment_join 463 14799 26833 0 15 1 1 0 0 (@segment_join 463 6607 14799 0 12 15 1 0 0 (@segment_join 463 2511 6607 0 7 12 1 0 0 b463 (@segment_join 2511 4559 6607 7 8 12 1 0 0 b2511 b4559)) (@segment_join 6607 10703 14799 12 17 15 1 0 0 (@segment_join 6607 8655 10703 12 6 17 1 0 0 b6607 b8655) (@segment_join 10703 12751 14799 17 14 15 1 0 0 b10703 b12751))) (@segment_join 14799 20943 26833 15 12 1 1 0 0 (@segment_join 14799 16847 20943 15 21 12 1 0 0 b14799 (@segment_join 16847 18895 20943 21 18 12 1 0 0 b16847 b18895)) (@segment_join 20943 25039 26833 12 15 1 1 0 0 (@segment_join 20943 22991 25039 12 20 15 1 0 0 b20943 b22991) (@segment_join 25039 26831 26833 15 1 1 1 0 0 b25039 b26831))))

end Fujii.FiniteRace
