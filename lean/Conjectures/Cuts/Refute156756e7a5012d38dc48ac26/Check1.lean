import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Archive

/-
Adapted from Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE. Adapted to the Goldbach Proofs statement
and split into modules with separate numerical checks.
-/

namespace Shards
def hs3 : List ℕ := [7, 15, 6, 74, 7, 7, 7, 2459, 3023, 10, 13563, 7, 119, 7, 6, 95, 6, 6, 10, 6, 6, 7, 7, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3 : PLift (scan archive 3 hs3 = true) := ⟨by decide +kernel⟩
theorem group3 : good archive 3 24 := good_scan 3 hs3 proof3.down
def hs27 : List ℕ := [34, 47, 46, 106, 7, 15, 83, 37166, 7, 7, 23, 11, 23, 10103, 6, 26, 6, 10, 15, 14, 59, 7, 106, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof27 : PLift (scan archive 27 hs27 = true) := ⟨by decide +kernel⟩
theorem group27 : good archive 27 24 := good_scan 27 hs27 proof27.down
def hs51 : List ℕ := [13814, 1, 1, 159, 35, 6, 22, 27, 7, 6, 27, 6, 23, 62, 23, 11, 10, 1, 58, 6, 11183, 38, 38, 14]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof51 : PLift (scan archive 51 hs51 = true) := ⟨by decide +kernel⟩
theorem group51 : good archive 51 24 := good_scan 51 hs51 proof51.down
def hs75 : List ℕ := [23266, 1, 7, 22, 7, 0, 2070947, 11, 1, 383, 11, 38, 6, 7, 7, 687841398994, 15, 2458, 23, 7, 10, 6, 2275535, 22]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof75 : PLift (scan archive 75 hs75 = true) := ⟨by decide +kernel⟩
theorem group75 : good archive 75 24 := good_scan 75 hs75 proof75.down
def hs99 : List ℕ := [39, 433522, 7, 59, 75, 2654, 11, 6, 34138318, 6, 6, 215, 7, 1007, 6, 7, 7, 123, 243468314, 38, 7, 11, 563, 554]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof99 : PLift (scan archive 99 hs99 = true) := ⟨by decide +kernel⟩
theorem group99 : good archive 99 24 := good_scan 99 hs99 proof99.down
def hs123 : List ℕ := [7, 11, 542, 82, 174020867, 23, 243468314, 11, 7, 83, 2187, 119, 10, 6, 26, 11, 22, 6, 15, 7, 6, 6, 39, 226]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof123 : PLift (scan archive 123 hs123 = true) := ⟨by decide +kernel⟩
theorem group123 : good archive 123 24 := good_scan 123 hs123 proof123.down
def hs147 : List ℕ := [7, 446, 35, 95, 7, 1295, 11, 1, 6, 6, 11, 6, 7, 7, 34, 15, 152163, 10, 6, 6, 6, 158, 26, 38]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof147 : PLift (scan archive 147 hs147 = true) := ⟨by decide +kernel⟩
theorem group147 : good archive 147 24 := good_scan 147 hs147 proof147.down
def hs171 : List ℕ := [6, 33214, 24285159, 22, 7, 6, 14, 10, 6, 1, 7, 23, 7, 731895303, 6, 6, 6, 7, 11, 22, 14, 95, 7, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof171 : PLift (scan archive 171 hs171 = true) := ⟨by decide +kernel⟩
theorem group171 : good archive 171 24 := good_scan 171 hs171 proof171.down
def hs195 : List ℕ := [542, 4358, 47, 1678, 7, 5, 7, 6, 7, 5, 14, 7, 7, 7, 587, 6, 327, 7, 7, 15, 7, 87, 178, 59]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof195 : PLift (scan archive 195 hs195 = true) := ⟨by decide +kernel⟩
theorem group195 : good archive 195 24 := good_scan 195 hs195 proof195.down
def hs219 : List ℕ := [6, 11, 1127, 383, 7, 6, 34, 6, 14, 0, 35, 22, 7, 1198, 6, 35, 22, 15, 7, 1538, 107, 6, 7, 179]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof219 : PLift (scan archive 219 hs219 = true) := ⟨by decide +kernel⟩
theorem group219 : good archive 219 24 := good_scan 219 hs219 proof219.down
def hs243 : List ℕ := [26, 95, 80338, 7, 6, 6, 542966, 3398, 23, 7, 0, 11, 11, 46, 22, 447179, 10, 2906, 327, 62, 422, 7, 7, 1174]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof243 : PLift (scan archive 243 hs243 = true) := ⟨by decide +kernel⟩
theorem group243 : good archive 243 24 := good_scan 243 hs243 proof243.down
def hs267 : List ℕ := [10, 15, 1, 334, 11, 7, 7, 2855, 38, 6, 6, 35, 587, 38, 34922055, 159, 15, 7, 334, 7, 27, 6, 26, 2604586]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof267 : PLift (scan archive 267 hs267 = true) := ⟨by decide +kernel⟩
theorem group267 : good archive 267 24 := good_scan 267 hs267 proof267.down
def hs291 : List ℕ := [39, 478, 0, 0, 326, 6, 7, 2854, 11, 7, 58, 107, 299, 7, 7, 14, 38, 82, 10, 15, 15, 7, 6, 794]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof291 : PLift (scan archive 291 hs291 = true) := ⟨by decide +kernel⟩
theorem group291 : good archive 291 24 := good_scan 291 hs291 proof291.down
def hs315 : List ℕ := [10, 6, 69459, 8843, 7, 41223563, 62, 86, 195, 38, 346, 46, 383, 6, 1, 6, 14, 14, 27, 626, 6, 14, 15, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof315 : PLift (scan archive 315 hs315 = true) := ⟨by decide +kernel⟩
theorem group315 : good archive 315 24 := good_scan 315 hs315 proof315.down
def hs339 : List ℕ := [6, 7, 35, 11, 15, 0, 6, 303, 106, 147, 11, 7, 27, 2903, 6, 4703, 7, 6, 7, 7, 1559498, 14, 11, 11699]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof339 : PLift (scan archive 339 hs339 = true) := ⟨by decide +kernel⟩
theorem group339 : good archive 339 24 := good_scan 339 hs339 proof339.down
def hs363 : List ℕ := [263, 35, 7, 6, 122, 219, 21986, 95, 7, 6, 15, 1836534941423, 3135, 46, 10, 6, 773099, 7, 0, 7, 13151074, 1, 2183, 303]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof363 : PLift (scan archive 363 hs363 = true) := ⟨by decide +kernel⟩
theorem group363 : good archive 363 24 := good_scan 363 hs363 proof363.down
def hs387 : List ℕ := [1, 279, 26, 795, 7, 11, 6, 7, 6, 14, 7, 10, 42494, 22, 59, 5375, 34922055, 6, 10, 7, 7, 7, 263, 26]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof387 : PLift (scan archive 387 hs387 = true) := ⟨by decide +kernel⟩
theorem group387 : good archive 387 24 := good_scan 387 hs387 proof387.down
def hs411 : List ℕ := [279, 8199, 6, 46, 14, 10, 3046906, 7, 202, 7, 22, 2316722, 7, 22, 47, 450455, 6, 27, 14, 39, 6, 10, 7, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof411 : PLift (scan archive 411 hs411 = true) := ⟨by decide +kernel⟩
theorem group411 : good archive 411 24 := good_scan 411 hs411 proof411.down
def hs435 : List ℕ := [39, 74, 6, 106, 63, 11, 34, 562, 502, 6, 7886, 315, 15, 11, 14, 6, 27311426, 53282, 7, 95, 4107, 3924083, 47, 47]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof435 : PLift (scan archive 435 hs435 = true) := ⟨by decide +kernel⟩
theorem group435 : good archive 435 24 := good_scan 435 hs435 proof435.down
def hs459 : List ℕ := [663, 11, 395, 8199, 6, 219, 263, 214, 26, 409835, 23, 3846899643, 7, 1, 227, 11, 22, 27, 58, 7, 598622, 6, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof459 : PLift (scan archive 459 hs459 = true) := ⟨by decide +kernel⟩
theorem group459 : good archive 459 24 := good_scan 459 hs459 proof459.down
def hs483 : List ℕ := [10, 503, 7, 11, 122, 107, 1, 6, 0, 11, 6, 15, 14, 6, 0, 7, 15, 6, 27, 3399, 11, 10, 6, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof483 : PLift (scan archive 483 hs483 = true) := ⟨by decide +kernel⟩
theorem group483 : good archive 483 24 := good_scan 483 hs483 proof483.down
def hs507 : List ℕ := [11, 35, 7, 11, 1, 23, 11, 6, 59735, 122, 7, 6082, 6, 7, 7, 6, 6, 7, 2974, 359, 6, 6, 470318, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof507 : PLift (scan archive 507 hs507 = true) := ⟨by decide +kernel⟩
theorem group507 : good archive 507 24 := good_scan 507 hs507 proof507.down
def hs531 : List ℕ := [718, 214, 23, 6, 6, 202, 15, 6, 1, 7, 146, 758, 899, 18346337427, 46, 6, 11, 11, 11, 3238, 975, 0, 7, 119]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof531 : PLift (scan archive 531 hs531 = true) := ⟨by decide +kernel⟩
theorem group531 : good archive 531 24 := good_scan 531 hs531 proof531.down
def hs555 : List ℕ := [161134, 383, 23, 11, 0, 7, 7, 39, 3326, 6, 80019, 11, 6, 1307, 818, 11, 9631599, 11, 23, 7, 7, 22, 0, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof555 : PLift (scan archive 555 hs555 = true) := ⟨by decide +kernel⟩
theorem group555 : good archive 555 24 := good_scan 555 hs555 proof555.down
def hs579 : List ℕ := [6, 7, 6, 0, 15, 6, 6, 14, 143, 14, 6, 35, 14, 10, 38, 27, 6, 59, 47, 1724962, 6, 11, 11, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof579 : PLift (scan archive 579 hs579 = true) := ⟨by decide +kernel⟩
theorem group579 : good archive 579 24 := good_scan 579 hs579 proof579.down
def hs603 : List ℕ := [6, 11, 1, 159, 26, 207, 14, 409835, 6, 15, 6, 101984594, 6, 1174, 194, 11, 94, 2426, 10, 6, 75, 1, 83, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof603 : PLift (scan archive 603 hs603 = true) := ⟨by decide +kernel⟩
theorem group603 : good archive 603 24 := good_scan 603 hs603 proof603.down
def hs627 : List ℕ := [143, 10, 7, 11, 15, 34, 62, 6, 6, 7, 7, 8927, 3863, 1, 7, 19703, 1, 301814518, 27, 6, 15, 7, 46, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof627 : PLift (scan archive 627 hs627 = true) := ⟨by decide +kernel⟩
theorem group627 : good archive 627 24 := good_scan 627 hs627 proof627.down
def hs651 : List ℕ := [7, 6, 38, 32699, 14, 142, 146, 7, 7, 46, 1, 6, 22, 34, 63, 303, 395407347, 35, 6, 503, 7, 59, 6, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof651 : PLift (scan archive 651 hs651 = true) := ⟨by decide +kernel⟩
theorem group651 : good archive 651 24 := good_scan 651 hs651 proof651.down
def hs675 : List ℕ := [22, 31875, 6, 6, 6, 10, 7, 0, 623, 383450114, 46, 6, 14, 6, 179, 46, 1, 14, 6, 11, 6, 2403, 7, 87]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof675 : PLift (scan archive 675 hs675 = true) := ⟨by decide +kernel⟩
theorem group675 : good archive 675 24 := good_scan 675 hs675 proof675.down
def hs699 : List ℕ := [83, 46, 6, 23, 15, 107, 6, 6, 22, 7642, 2363, 1, 159, 6, 0, 7, 47, 6, 6, 38, 22, 47, 20078, 189375]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof699 : PLift (scan archive 699 hs699 = true) := ⟨by decide +kernel⟩
theorem group699 : good archive 699 24 := good_scan 699 hs699 proof699.down
def hs723 : List ℕ := [1294, 15, 6, 7, 6, 0, 6, 1, 6, 6, 39, 7, 6120726004330954, 14, 3845954795199, 6, 454, 38, 35, 1, 7, 10228319, 6, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof723 : PLift (scan archive 723 hs723 = true) := ⟨by decide +kernel⟩
theorem group723 : good archive 723 24 := good_scan 723 hs723 proof723.down
def hs747 : List ℕ := [10, 6, 7, 34, 7, 5354, 38, 11, 1294, 6, 6, 6, 6938, 6, 35, 887, 15, 7, 7, 6, 122, 11, 39, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof747 : PLift (scan archive 747 hs747 = true) := ⟨by decide +kernel⟩
theorem group747 : good archive 747 24 := good_scan 747 hs747 proof747.down
def hs771 : List ℕ := [14, 14, 6, 6, 6, 7, 15, 14, 10, 382, 6, 59, 1547, 6, 6, 14, 0, 147, 38, 6, 1, 7, 279, 74]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof771 : PLift (scan archive 771 hs771 = true) := ⟨by decide +kernel⟩
theorem group771 : good archive 771 24 := good_scan 771 hs771 proof771.down
def hs795 : List ℕ := [1174, 1740095, 23, 7, 141588675, 23, 1, 15, 6, 10, 23846, 8006, 30435, 6, 7, 39, 179, 2583, 6, 1814366, 6, 4667, 7, 27]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof795 : PLift (scan archive 795 hs795 = true) := ⟨by decide +kernel⟩
theorem group795 : good archive 795 24 := good_scan 795 hs795 proof795.down
def hs819 : List ℕ := [15, 6, 7, 23, 6, 10, 27311426, 26, 46454, 14, 15, 6, 12034187, 15, 14, 22, 1814, 10, 6, 46, 39, 10, 13714, 59]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof819 : PLift (scan archive 819 hs819 = true) := ⟨by decide +kernel⟩
theorem group819 : good archive 819 24 := good_scan 819 hs819 proof819.down
def hs843 : List ℕ := [7, 14, 11, 6, 11, 39, 7, 6, 0, 23, 46, 15, 1, 10, 756458, 9626, 14, 39, 7, 4679, 15, 206, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof843 : PLift (scan archive 843 hs843 = true) := ⟨by decide +kernel⟩
theorem group843 : good archive 843 24 := good_scan 843 hs843 proof843.down
def hs867 : List ℕ := [7, 1, 27, 11, 6, 39, 7, 10378, 14, 86, 53367, 619545256095, 10, 146, 15, 7, 11, 6, 146, 6, 7, 7, 143, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof867 : PLift (scan archive 867 hs867 = true) := ⟨by decide +kernel⟩
theorem group867 : good archive 867 24 := good_scan 867 hs867 proof867.down
def hs891 : List ℕ := [57578, 7, 167, 10, 62, 27, 7, 10, 6, 22, 6, 7, 75, 14, 1203, 23, 7, 10, 15, 6, 7, 6, 6, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof891 : PLift (scan archive 891 hs891 = true) := ⟨by decide +kernel⟩
theorem group891 : good archive 891 24 := good_scan 891 hs891 proof891.down
def hs915 : List ℕ := [7, 15, 6, 39, 14, 298, 39, 7, 6, 15, 383450114, 502, 6, 6, 7, 819, 6, 6, 1, 6, 567, 92943, 40322, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof915 : PLift (scan archive 915 hs915 = true) := ⟨by decide +kernel⟩
theorem group915 : good archive 915 24 := good_scan 915 hs915 proof915.down
def hs939 : List ℕ := [447, 64166, 18419, 6, 7, 39, 6, 1203, 3850348875, 74, 7, 1, 47, 203, 10, 95, 7, 567, 6, 27, 7, 58, 6, 46]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof939 : PLift (scan archive 939 hs939 = true) := ⟨by decide +kernel⟩
theorem group939 : good archive 939 24 := good_scan 939 hs939 proof939.down
def hs963 : List ℕ := [14, 268354, 63, 15, 11, 7347, 7, 159, 22, 14, 11, 6, 6, 7, 398, 47, 75, 7, 35, 26, 39, 23, 0, 94]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof963 : PLift (scan archive 963 hs963 = true) := ⟨by decide +kernel⟩
theorem group963 : good archive 963 24 := good_scan 963 hs963 proof963.down
def hs987 : List ℕ := [6, 7, 74, 111346, 15, 779, 7, 14, 1, 2186, 122, 147, 1, 23, 164889202, 7, 87, 999, 211511918, 508523679418, 6, 7, 1203, 10]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof987 : PLift (scan archive 987 hs987 = true) := ⟨by decide +kernel⟩
theorem group987 : good archive 987 24 := good_scan 987 hs987 proof987.down
def hs1011 : List ℕ := [6, 23, 166, 9358, 166, 16595, 6, 1, 22, 1, 63, 222360938, 7, 6, 254, 1, 13725095, 6, 46, 10, 35, 10, 7, 10]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1011 : PLift (scan archive 1011 hs1011 = true) := ⟨by decide +kernel⟩
theorem group1011 : good archive 1011 24 := good_scan 1011 hs1011 proof1011.down
def hs1035 : List ℕ := [7, 15, 6, 31499, 503, 203, 10, 14, 1, 9447, 159, 7, 14, 35, 6, 6, 47, 22, 23, 74, 18555, 7, 10, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1035 : PLift (scan archive 1035 hs1035 = true) := ⟨by decide +kernel⟩
theorem group1035 : good archive 1035 24 := good_scan 1035 hs1035 proof1035.down
def hs1059 : List ℕ := [27, 10, 0, 6, 279, 30467, 34, 363575, 183243, 8325938, 10, 7, 3845954795199, 20687, 6, 10, 23, 4, 86, 6, 7, 23, 1727, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1059 : PLift (scan archive 1059 hs1059 = true) := ⟨by decide +kernel⟩
theorem group1059 : good archive 1059 24 := good_scan 1059 hs1059 proof1059.down
def hs1083 : List ℕ := [1006, 7, 15, 1322, 27, 22, 226, 6, 106, 1858, 65999, 6, 7, 10, 3975, 7, 74, 10, 6, 23, 95, 147, 7, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1083 : PLift (scan archive 1083 hs1083 = true) := ⟨by decide +kernel⟩
theorem group1083 : good archive 1083 24 := good_scan 1083 hs1083 proof1083.down
def hs1107 : List ℕ := [7, 6, 0, 10, 7, 10, 7, 34, 2986, 7, 6, 899, 6, 6, 47, 27, 7, 1139, 6, 15, 25834, 10, 7, 14]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1107 : PLift (scan archive 1107 hs1107 = true) := ⟨by decide +kernel⟩
theorem group1107 : good archive 1107 24 := good_scan 1107 hs1107 proof1107.down
def hs1131 : List ℕ := [14, 83, 11, 11, 0, 998, 7, 10, 15, 83, 7, 2986, 6, 7, 31283, 39, 7, 15, 22, 7, 147, 7, 134, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1131 : PLift (scan archive 1131 hs1131 = true) := ⟨by decide +kernel⟩
theorem group1131 : good archive 1131 24 := good_scan 1131 hs1131 proof1131.down
def hs1155 : List ℕ := [7, 7, 1934, 39, 359, 7, 10, 14, 7, 0, 4411479239723, 795, 34, 7, 10, 63, 7, 119, 26, 23, 6, 14, 6, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1155 : PLift (scan archive 1155 hs1155 = true) := ⟨by decide +kernel⟩
theorem group1155 : good archive 1155 24 := good_scan 1155 hs1155 proof1155.down
def hs1179 : List ℕ := [6, 6, 10, 27, 74, 3993262094, 6, 59, 623, 22, 27, 6, 314495, 59, 14, 30467, 7, 14, 26, 10, 75, 6, 1, 62]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1179 : PLift (scan archive 1179 hs1179 = true) := ⟨by decide +kernel⟩
theorem group1179 : good archive 1179 24 := good_scan 1179 hs1179 proof1179.down
def hs1203 : List ℕ := [7, 7, 7, 7, 142, 158, 10, 11, 22, 6, 6334, 6, 6, 27, 118191562, 6, 23, 15, 6, 11, 27, 7, 299, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1203 : PLift (scan archive 1203 hs1203 = true) := ⟨by decide +kernel⟩
theorem group1203 : good archive 1203 24 := good_scan 1203 hs1203 proof1203.down
def hs1227 : List ℕ := [46, 19286, 6, 23, 2207, 0, 6, 10, 26, 6, 6, 86, 6, 7, 26, 3566, 7, 7, 178, 27, 6, 7, 1, 58]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1227 : PLift (scan archive 1227 hs1227 = true) := ⟨by decide +kernel⟩
theorem group1227 : good archive 1227 24 := good_scan 1227 hs1227 proof1227.down
def hs1251 : List ℕ := [10, 0, 15, 1419, 38, 1439, 1036307, 222360938, 10, 83, 7, 10, 7, 842, 10, 18555, 1, 15, 22, 27, 26, 6, 23, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1251 : PLift (scan archive 1251 hs1251 = true) := ⟨by decide +kernel⟩
theorem group1251 : good archive 1251 24 := good_scan 1251 hs1251 proof1251.down
def hs1275 : List ℕ := [6, 580054, 11, 14, 7, 7, 142, 10, 7, 1, 7, 6, 7, 46, 26, 4779, 7, 4546, 27, 6, 23, 10, 7466, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1275 : PLift (scan archive 1275 hs1275 = true) := ⟨by decide +kernel⟩
theorem group1275 : good archive 1275 24 := good_scan 1275 hs1275 proof1275.down
def hs1299 : List ℕ := [7, 7, 0, 454, 7, 23, 6, 394, 6, 6, 0, 299, 15, 7, 302, 7, 0, 467, 10, 23, 6, 6, 30467, 167755418]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1299 : PLift (scan archive 1299 hs1299 = true) := ⟨by decide +kernel⟩
theorem group1299 : good archive 1299 24 := good_scan 1299 hs1299 proof1299.down
def hs1323 : List ℕ := [7, 4, 7, 359, 299, 15, 447086, 6, 143, 27, 6, 158, 11, 47, 7, 39, 7, 15, 7, 6, 7, 587, 11, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1323 : PLift (scan archive 1323 hs1323 = true) := ⟨by decide +kernel⟩
theorem group1323 : good archive 1323 24 := good_scan 1323 hs1323 proof1323.down
def hs1347 : List ℕ := [46, 93335487787946, 7, 179, 14, 7, 4835, 7, 46, 6, 39, 34, 23, 14, 6, 3779, 39, 7, 6, 22, 46, 7, 2999, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1347 : PLift (scan archive 1347 hs1347 = true) := ⟨by decide +kernel⟩
theorem group1347 : good archive 1347 24 := good_scan 1347 hs1347 proof1347.down
def hs1371 : List ℕ := [7, 11, 0, 14, 6, 11, 7, 7, 7, 14, 0, 14, 195, 6, 7, 82, 10, 39, 83, 38, 86963, 119, 327579, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1371 : PLift (scan archive 1371 hs1371 = true) := ⟨by decide +kernel⟩
theorem group1371 : good archive 1371 24 := good_scan 1371 hs1371 proof1371.down
def hs1395 : List ℕ := [1, 87, 7, 87, 11, 15, 1, 7, 7, 24902, 3394, 26, 27, 6, 6, 539, 23, 1186, 39, 6, 15, 6, 1418, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1395 : PLift (scan archive 1395 hs1395 = true) := ⟨by decide +kernel⟩
theorem group1395 : good archive 1395 24 := good_scan 1395 hs1395 proof1395.down
def hs1419 : List ℕ := [299, 6, 46, 7, 23, 10, 14, 11, 106, 164889202, 7, 6, 7, 14, 7, 0, 304463, 10, 923, 23, 15, 38, 6, 55307]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1419 : PLift (scan archive 1419 hs1419 = true) := ⟨by decide +kernel⟩
theorem group1419 : good archive 1419 24 := good_scan 1419 hs1419 proof1419.down
def hs1443 : List ℕ := [8027, 14, 2245359, 22, 26, 7, 8006, 23, 106, 7, 7, 14, 1478, 11, 6, 7, 10, 94, 7, 6, 0, 147, 7, 27]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1443 : PLift (scan archive 1443 hs1443 = true) := ⟨by decide +kernel⟩
theorem group1443 : good archive 1443 24 := good_scan 1443 hs1443 proof1443.down
def hs1467 : List ℕ := [35, 10, 2799, 3394, 7, 14, 22, 23, 6, 8027, 6, 1, 7, 15, 38, 27, 10, 39, 7, 6, 15, 22, 0, 2986]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1467 : PLift (scan archive 1467 hs1467 = true) := ⟨by decide +kernel⟩
theorem group1467 : good archive 1467 24 := good_scan 1467 hs1467 proof1467.down
def hs1491 : List ℕ := [10, 35, 15, 139114, 10, 7, 39322, 11, 4995447, 22, 1, 47, 2800186, 195, 74, 107204067, 46, 828089569478, 14, 74, 58, 1538, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1491 : PLift (scan archive 1491 hs1491 = true) := ⟨by decide +kernel⟩
theorem group1491 : good archive 1491 24 := good_scan 1491 hs1491 proof1491.down
def hs1515 : List ℕ := [7, 15, 23, 15, 10, 10, 11, 7, 6, 10, 7, 1018, 6, 27, 23, 10, 7, 0, 34, 167, 7, 47, 10, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1515 : PLift (scan archive 1515 hs1515 = true) := ⟨by decide +kernel⟩
theorem group1515 : good archive 1515 24 := good_scan 1515 hs1515 proof1515.down
def hs1539 : List ℕ := [38, 503, 244688266, 10155, 203, 11, 0, 11, 15, 23, 47, 15, 2607, 107204067, 35, 94, 46, 14, 6, 34, 6, 1478, 7, 215]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1539 : PLift (scan archive 1539 hs1539 = true) := ⟨by decide +kernel⟩
theorem group1539 : good archive 1539 24 := good_scan 1539 hs1539 proof1539.down

end Shards
