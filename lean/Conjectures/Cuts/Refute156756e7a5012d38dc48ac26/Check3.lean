import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Archive

/-
Adapted from Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE. Adapted to the Goldbach Proofs statement
and split into modules with separate numerical checks.
-/

namespace Shards
def hs3123 : List ℕ := [3969599, 23, 1, 0, 7, 178, 14, 26, 15, 86, 11, 6, 46, 7, 7, 4079, 7, 347, 24503, 59, 7, 6, 14, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3123 : PLift (scan archive 3123 hs3123 = true) := ⟨by decide +kernel⟩
theorem group3123 : good archive 3123 24 := good_scan 3123 hs3123 proof3123.down
def hs3147 : List ℕ := [0, 7, 7, 0, 7, 0, 15, 6, 27, 564602967, 47, 14, 1, 26, 7, 7, 159, 6, 7, 23, 447, 11, 35, 86]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3147 : PLift (scan archive 3147 hs3147 = true) := ⟨by decide +kernel⟩
theorem group3147 : good archive 3147 24 := good_scan 3147 hs3147 proof3147.down
def hs3171 : List ℕ := [6, 14, 7, 15, 7, 7418, 63, 7, 59, 107, 10, 255, 7, 23, 7, 7, 863, 1, 22299, 7, 10, 215, 7, 623]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3171 : PLift (scan archive 3171 hs3171 = true) := ⟨by decide +kernel⟩
theorem group3171 : good archive 3171 24 := good_scan 3171 hs3171 proof3171.down
def hs3195 : List ℕ := [7, 134, 399, 74, 7, 7, 122, 47, 7, 10, 2998, 1854635, 7, 5806, 6, 6, 7, 7, 512783, 47, 7, 1, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3195 : PLift (scan archive 3195 hs3195 = true) := ⟨by decide +kernel⟩
theorem group3195 : good archive 3195 24 := good_scan 3195 hs3195 proof3195.down
def hs3219 : List ℕ := [7, 7, 7, 22, 14, 58, 123, 1282958, 10, 7, 27, 6, 6, 39, 119, 22, 7, 27, 1438, 11, 7, 22, 226, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3219 : PLift (scan archive 3219 hs3219 = true) := ⟨by decide +kernel⟩
theorem group3219 : good archive 3219 24 := good_scan 3219 hs3219 proof3219.down
def hs3243 : List ℕ := [0, 6, 275, 27518, 7, 7, 554, 14, 15, 7, 63, 7, 6, 7, 7331018, 266118298, 22, 6, 7, 6, 7, 38, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3243 : PLift (scan archive 3243 hs3243 = true) := ⟨by decide +kernel⟩
theorem group3243 : good archive 3243 24 := good_scan 3243 hs3243 proof3243.down
def hs3267 : List ℕ := [6, 1, 1, 147, 4487, 23, 6, 6, 11, 82, 7, 1006, 7, 10, 7, 23, 279, 172287, 15, 11, 23, 7, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3267 : PLift (scan archive 3267 hs3267 = true) := ⟨by decide +kernel⟩
theorem group3267 : good archive 3267 24 := good_scan 3267 hs3267 proof3267.down
def hs3291 : List ℕ := [759, 6, 447, 7, 1, 27, 95, 11, 59, 27, 11, 47, 11, 38, 6, 6, 7, 26, 1883, 11, 7, 221333579, 1, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3291 : PLift (scan archive 3291 hs3291 = true) := ⟨by decide +kernel⟩
theorem group3291 : good archive 3291 24 := good_scan 3291 hs3291 proof3291.down
def hs3315 : List ℕ := [6, 7, 107, 15, 6, 18399, 7, 10, 3494, 62, 62, 11, 15, 7, 10, 7, 27, 75, 59, 11, 2043, 7, 23, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3315 : PLift (scan archive 3315 hs3315 = true) := ⟨by decide +kernel⟩
theorem group3315 : good archive 3315 24 := good_scan 3315 hs3315 proof3315.down
def hs3339 : List ℕ := [35, 6, 258166, 15, 11, 10, 6, 7, 7, 327, 10, 27, 7, 215, 32138, 2065997315, 10, 1439, 7, 82, 5379, 6, 8647426, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3339 : PLift (scan archive 3339 hs3339 = true) := ⟨by decide +kernel⟩
theorem group3339 : good archive 3339 24 := good_scan 3339 hs3339 proof3339.down
def hs3363 : List ℕ := [16905159, 15, 6, 7, 10, 10875, 213363, 38, 1, 6, 10, 7, 2818, 7, 557182, 6, 7, 7, 226, 7, 0, 10, 22, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3363 : PLift (scan archive 3363 hs3363 = true) := ⟨by decide +kernel⟩
theorem group3363 : good archive 3363 24 := good_scan 3363 hs3363 proof3363.down
def hs3387 : List ℕ := [6, 7, 7, 6, 6037166, 7, 11, 1995, 15, 3722, 15, 18947315, 7, 302, 15, 17617658, 6, 63, 74, 7, 6, 7, 207, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3387 : PLift (scan archive 3387 hs3387 = true) := ⟨by decide +kernel⟩
theorem group3387 : good archive 3387 24 := good_scan 3387 hs3387 proof3387.down
def hs3411 : List ℕ := [7, 7, 663, 6, 27, 35, 15, 11, 626, 1502, 15, 7, 6, 147, 15, 7, 47, 7, 15, 6, 6, 6, 7, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3411 : PLift (scan archive 3411 hs3411 = true) := ⟨by decide +kernel⟩
theorem group3411 : good archive 3411 24 := good_scan 3411 hs3411 proof3411.down
def hs3435 : List ℕ := [7, 315, 215, 6, 35, 10215, 14, 2247, 35, 11, 7, 10, 1, 7, 11, 6, 27, 5, 1018, 27, 27, 10, 862, 122]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3435 : PLift (scan archive 3435 hs3435 = true) := ⟨by decide +kernel⟩
theorem group3435 : good archive 3435 24 := good_scan 3435 hs3435 proof3435.down
def hs3459 : List ℕ := [7, 206774, 7, 179, 50459, 6, 23, 15, 11, 7, 2906, 39, 14, 1, 4059, 7, 1, 66143, 62, 47, 11, 2194, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3459 : PLift (scan archive 3459 hs3459 = true) := ⟨by decide +kernel⟩
theorem group3459 : good archive 3459 24 := good_scan 3459 hs3459 proof3459.down
def hs3483 : List ℕ := [6, 11, 39, 118, 9134, 123, 7, 15, 18488843, 82, 15, 214, 7, 35, 27, 0, 15, 27, 5379, 10, 7, 7, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3483 : PLift (scan archive 3483 hs3483 = true) := ⟨by decide +kernel⟩
theorem group3483 : good archive 3483 24 := good_scan 3483 hs3483 proof3483.down
def hs3507 : List ℕ := [11, 95, 27, 11, 7, 7, 6, 7, 47, 123, 10, 10, 47, 7275, 15, 7, 7, 2327, 14, 7, 395, 7, 1115, 399]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3507 : PLift (scan archive 3507 hs3507 = true) := ⟨by decide +kernel⟩
theorem group3507 : good archive 3507 24 := good_scan 3507 hs3507 proof3507.down
def hs3531 : List ℕ := [7, 1115, 14, 119, 7, 7, 7, 1479, 0, 27, 6, 363, 6, 159, 7, 7535, 63, 167, 11, 7, 7, 14, 27, 23]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3531 : PLift (scan archive 3531 hs3531 = true) := ⟨by decide +kernel⟩
theorem group3531 : good archive 3531 24 := good_scan 3531 hs3531 proof3531.down
def hs3555 : List ℕ := [14, 14, 7, 7, 7, 7, 6, 613082, 11763, 83, 59, 38, 15, 7, 15, 6, 6, 11, 10, 13743, 14, 6, 27, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3555 : PLift (scan archive 3555 hs3555 = true) := ⟨by decide +kernel⟩
theorem group3555 : good archive 3555 24 := good_scan 3555 hs3555 proof3555.down
def hs3579 : List ℕ := [14, 27, 7, 7, 34, 15, 7, 6, 119, 11, 399, 7, 238851879, 7, 34, 6, 917183186, 322815, 22, 1, 206, 1186, 7, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3579 : PLift (scan archive 3579 hs3579 = true) := ⟨by decide +kernel⟩
theorem group3579 : good archive 3579 24 := good_scan 3579 hs3579 proof3579.down
def hs3603 : List ℕ := [47, 7, 15, 7, 14, 7, 6, 15, 359, 6, 34, 6, 7, 11, 227, 11, 15, 7, 15, 106, 663387, 26, 7, 2062]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3603 : PLift (scan archive 3603 hs3603 = true) := ⟨by decide +kernel⟩
theorem group3603 : good archive 3603 24 := good_scan 3603 hs3603 proof3603.down
def hs3627 : List ℕ := [15, 6198719, 1, 15, 7, 22, 11, 6, 6, 22, 6, 27, 7, 218, 7, 6, 27, 119, 17846, 6, 11, 7, 11, 22]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3627 : PLift (scan archive 3627 hs3627 = true) := ⟨by decide +kernel⟩
theorem group3627 : good archive 3627 24 := good_scan 3627 hs3627 proof3627.down
def hs3651 : List ℕ := [35, 106, 11, 35, 11, 13682, 6, 7, 10, 107204067, 10, 35, 266118298, 123, 6, 1, 1, 11, 615, 22, 19623, 7, 4253478075, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3651 : PLift (scan archive 3651 hs3651 = true) := ⟨by decide +kernel⟩
theorem group3651 : good archive 3651 24 := good_scan 3651 hs3651 proof3651.down
def hs3675 : List ℕ := [7, 27359, 14, 7, 15, 22, 17617658, 39, 7, 11, 11, 7, 843, 23, 10, 7, 1, 7, 7, 11, 145954, 6, 0, 143]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3675 : PLift (scan archive 3675 hs3675 = true) := ⟨by decide +kernel⟩
theorem group3675 : good archive 3675 24 := good_scan 3675 hs3675 proof3675.down
def hs3699 : List ℕ := [82, 302, 75, 0, 63, 8147, 147, 10, 39, 1, 1, 315, 2966, 4955, 10, 874587, 7, 7, 0, 58, 10, 7, 10, 151238]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3699 : PLift (scan archive 3699 hs3699 = true) := ⟨by decide +kernel⟩
theorem group3699 : good archive 3699 24 := good_scan 3699 hs3699 proof3699.down
def hs3723 : List ℕ := [15, 362, 63, 64803, 11, 7, 10, 7, 7, 1, 6, 34, 7, 123, 4059, 158, 1, 39, 11707107, 11, 303, 6, 82, 26]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3723 : PLift (scan archive 3723 hs3723 = true) := ⟨by decide +kernel⟩
theorem group3723 : good archive 3723 24 := good_scan 3723 hs3723 proof3723.down
def hs3747 : List ℕ := [7, 7, 7, 14, 2903, 143, 6, 1083, 22, 7, 47, 143, 11, 6, 35, 14, 174599, 7, 26, 146, 6, 6, 0, 46]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3747 : PLift (scan archive 3747 hs3747 = true) := ⟨by decide +kernel⟩
theorem group3747 : good archive 3747 24 := good_scan 3747 hs3747 proof3747.down
def hs3771 : List ℕ := [10, 7, 59, 7, 146550688875, 47, 707, 7, 7, 4666, 6, 7, 7, 227, 22, 227, 47, 1, 567, 23, 94, 0, 9134, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3771 : PLift (scan archive 3771 hs3771 = true) := ⟨by decide +kernel⟩
theorem group3771 : good archive 3771 24 := good_scan 3771 hs3771 proof3771.down
def hs3795 : List ℕ := [7, 35, 7, 7, 0, 1, 6, 166, 302, 22, 538, 27, 23, 7, 1019, 15, 26, 7381142, 7, 7, 6, 6, 2509632946, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3795 : PLift (scan archive 3795 hs3795 = true) := ⟨by decide +kernel⟩
theorem group3795 : good archive 3795 24 := good_scan 3795 hs3795 proof3795.down
def hs3819 : List ℕ := [14507, 538, 7, 1, 58, 7, 7, 46, 63, 14, 135, 11, 6, 527, 11, 7, 67787, 7, 339601127, 32666, 7, 5275874, 22, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3819 : PLift (scan archive 3819 hs3819 = true) := ⟨by decide +kernel⟩
theorem group3819 : good archive 3819 24 := good_scan 3819 hs3819 proof3819.down
def hs3843 : List ℕ := [1, 27, 7, 7, 6, 107, 7, 7, 35, 6, 10, 1, 30346, 1, 15, 1, 1, 6, 63, 6, 55467, 23, 0, 10]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3843 : PLift (scan archive 3843 hs3843 = true) := ⟨by decide +kernel⟩
theorem group3843 : good archive 3843 24 := good_scan 3843 hs3843 proof3843.down
def hs3867 : List ℕ := [2127, 11, 1, 7, 178, 1, 1737819, 4341747483255, 6, 23, 39, 7, 11, 6814, 15, 11, 15, 759, 7, 6, 1, 11, 7, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3867 : PLift (scan archive 3867 hs3867 = true) := ⟨by decide +kernel⟩
theorem group3867 : good archive 3867 24 := good_scan 3867 hs3867 proof3867.down
def hs3891 : List ℕ := [6, 6, 39, 28559439, 302, 622069402, 99278, 6, 15, 6, 103719, 11, 15, 6, 38, 15, 11, 39, 0, 7, 2139, 59, 15, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3891 : PLift (scan archive 3891 hs3891 = true) := ⟨by decide +kernel⟩
theorem group3891 : good archive 3891 24 := good_scan 3891 hs3891 proof3891.down
def hs3915 : List ℕ := [7, 95, 7, 1479, 6, 7, 7, 6, 7, 7, 812999, 14, 6, 10, 40778, 11, 7, 1235, 23, 6, 6, 6, 23, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3915 : PLift (scan archive 3915 hs3915 = true) := ⟨by decide +kernel⟩
theorem group3915 : good archive 3915 24 := good_scan 3915 hs3915 proof3915.down
def hs3939 : List ℕ := [6, 2799, 23, 119, 15, 7, 1142, 30641559, 1, 14, 0, 10, 7, 7, 11, 23, 7, 6, 2247, 15, 7, 0, 7, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3939 : PLift (scan archive 3939 hs3939 = true) := ⟨by decide +kernel⟩
theorem group3939 : good archive 3939 24 := good_scan 3939 hs3939 proof3939.down
def hs3963 : List ℕ := [1347, 6023, 1, 7, 302, 15, 6, 1, 15, 75, 27, 6, 34, 7, 47, 14507, 7, 7, 7, 27, 4679, 7, 7, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3963 : PLift (scan archive 3963 hs3963 = true) := ⟨by decide +kernel⟩
theorem group3963 : good archive 3963 24 := good_scan 3963 hs3963 proof3963.down
def hs3987 : List ℕ := [10, 11, 26, 7, 11, 7, 35, 188289129635, 7, 0, 6, 14, 7, 347, 7, 11, 11, 38, 6, 315, 11, 29314, 14, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3987 : PLift (scan archive 3987 hs3987 = true) := ⟨by decide +kernel⟩
theorem group3987 : good archive 3987 24 := good_scan 3987 hs3987 proof3987.down
def hs4011 : List ℕ := [4743, 15, 6, 1347, 6, 75, 14, 7, 11, 46, 7, 7, 180104966, 11, 7, 7, 15, 207, 7, 6, 7, 46, 7, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4011 : PLift (scan archive 4011 hs4011 = true) := ⟨by decide +kernel⟩
theorem group4011 : good archive 4011 24 := good_scan 4011 hs4011 proof4011.down
def hs4035 : List ℕ := [6, 11907, 23, 7, 15, 7, 7, 6, 47, 23, 0, 7, 6, 6, 7, 11146, 6, 7, 399, 7, 6, 6, 278, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4035 : PLift (scan archive 4035 hs4035 = true) := ⟨by decide +kernel⟩
theorem group4035 : good archive 4035 24 := good_scan 4035 hs4035 proof4035.down
def hs4059 : List ℕ := [298, 7, 6, 1127, 22, 23, 7, 22, 95, 7, 4434987, 6, 58, 74, 4769481795647, 15, 7, 59, 11, 22, 26954, 6, 15, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4059 : PLift (scan archive 4059 hs4059 = true) := ⟨by decide +kernel⟩
theorem group4059 : good archive 4059 24 := good_scan 4059 hs4059 proof4059.down
def hs4083 : List ℕ := [79359, 566, 38, 31582, 7, 1, 7, 7, 179, 58, 334, 27, 7, 143, 7, 567, 1, 11, 39, 25773782051927, 58, 478, 7, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4083 : PLift (scan archive 4083 hs4083 = true) := ⟨by decide +kernel⟩
theorem group4083 : good archive 4083 24 := good_scan 4083 hs4083 proof4083.down
def hs4107 : List ℕ := [6926, 135, 10, 7, 7, 7, 10, 11, 27, 7, 47, 95, 10, 63, 14, 7, 2065997315, 1, 7, 6, 7, 35, 7, 123]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4107 : PLift (scan archive 4107 hs4107 = true) := ⟨by decide +kernel⟩
theorem group4107 : good archive 4107 24 := good_scan 4107 hs4107 proof4107.down
def hs4131 : List ℕ := [7, 6, 17787, 6, 7, 11, 11, 15, 7, 27, 6, 6, 7, 11, 6125926, 546375, 0, 27, 6, 15, 303, 38, 11, 27]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4131 : PLift (scan archive 4131 hs4131 = true) := ⟨by decide +kernel⟩
theorem group4131 : good archive 4131 24 := good_scan 4131 hs4131 proof4131.down
def hs4155 : List ℕ := [3862, 7, 15, 934, 15, 6, 27, 0, 263, 11, 2799, 27, 15, 47, 11, 11, 6, 11, 22, 15, 7, 7, 11, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4155 : PLift (scan archive 4155 hs4155 = true) := ⟨by decide +kernel⟩
theorem group4155 : good archive 4155 24 := good_scan 4155 hs4155 proof4155.down
def hs4179 : List ℕ := [7, 84782, 35, 7, 894855, 11, 1502, 7, 1354, 7, 1, 2446, 26, 75, 7, 14, 767, 1139, 6, 7, 6, 7, 7, 2475]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4179 : PLift (scan archive 4179 hs4179 = true) := ⟨by decide +kernel⟩
theorem group4179 : good archive 4179 24 := good_scan 4179 hs4179 proof4179.down
def hs4203 : List ℕ := [23, 30854, 74, 227, 47, 14, 75, 74, 15, 38, 0, 7, 11, 207, 39, 315, 803, 7, 63, 61943, 11, 563, 95, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4203 : PLift (scan archive 4203 hs4203 = true) := ⟨by decide +kernel⟩
theorem group4203 : good archive 4203 24 := good_scan 4203 hs4203 proof4203.down
def hs4227 : List ℕ := [38, 7, 7, 35, 26, 28847, 47, 7, 7, 0, 117515, 11, 11, 7, 11, 11, 63, 11, 7, 7, 12963, 11, 6, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4227 : PLift (scan archive 4227 hs4227 = true) := ⟨by decide +kernel⟩
theorem group4227 : good archive 4227 24 := good_scan 4227 hs4227 proof4227.down
def hs4251 : List ℕ := [1, 22, 7, 166, 11, 7, 75, 10, 179, 7, 7, 347, 6, 1, 6, 10, 6, 6, 15, 7, 5079, 215, 7, 95]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4251 : PLift (scan archive 4251 hs4251 = true) := ⟨by decide +kernel⟩
theorem group4251 : good archive 4251 24 := good_scan 4251 hs4251 proof4251.down
def hs4275 : List ℕ := [134, 1, 6, 131734, 63, 534334, 10547843, 22598, 23, 27518, 9867, 47, 6, 86, 15, 6, 10, 14, 6, 7, 29794, 1, 15, 0]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4275 : PLift (scan archive 4275 hs4275 = true) := ⟨by decide +kernel⟩
theorem group4275 : good archive 4275 24 := good_scan 4275 hs4275 proof4275.down
def hs4299 : List ℕ := [195, 23, 7, 6, 330926, 11, 38, 11147, 1419, 1, 35, 7, 83, 6, 26, 10, 6, 7, 7, 1, 10, 143, 458, 23]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4299 : PLift (scan archive 4299 hs4299 = true) := ⟨by decide +kernel⟩
theorem group4299 : good archive 4299 24 := good_scan 4299 hs4299 proof4299.down
def hs4323 : List ℕ := [6, 10, 221333579, 7, 6, 15, 7, 512783, 297168783, 6, 7, 15, 62, 7, 34, 23, 7, 83, 1, 459, 7, 299, 6, 10]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4323 : PLift (scan archive 4323 hs4323 = true) := ⟨by decide +kernel⟩
theorem group4323 : good archive 4323 24 := good_scan 4323 hs4323 proof4323.down
def hs4347 : List ℕ := [35, 59, 7, 8583696553132741299, 122, 219, 27, 608787139994487, 6, 540571286, 7, 11, 7, 7, 75, 11379, 6, 2847, 15, 11, 7, 7, 2259, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4347 : PLift (scan archive 4347 hs4347 = true) := ⟨by decide +kernel⟩
theorem group4347 : good archive 4347 24 := good_scan 4347 hs4347 proof4347.down
def hs4371 : List ℕ := [7, 35, 15, 67823, 10, 35, 6, 15, 27, 52355, 399, 38, 7, 0, 14, 7, 7, 11, 14, 1197227, 59, 7, 7, 47]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4371 : PLift (scan archive 4371 hs4371 = true) := ⟨by decide +kernel⟩
theorem group4371 : good archive 4371 24 := good_scan 4371 hs4371 proof4371.down
def hs4395 : List ℕ := [6, 7, 7, 7, 1815, 11, 23, 7, 7, 46119, 7, 6, 7, 7, 7, 11014, 6, 7, 95, 10, 39, 7, 423, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4395 : PLift (scan archive 4395 hs4395 = true) := ⟨by decide +kernel⟩
theorem group4395 : good archive 4395 24 := good_scan 4395 hs4395 proof4395.down
def hs4419 : List ℕ := [10, 27, 6039, 6, 15, 11, 59, 1613070899, 7, 227, 7, 7, 23, 869123, 1018, 7, 6, 8259, 15, 27, 7, 7, 15, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4419 : PLift (scan archive 4419 hs4419 = true) := ⟨by decide +kernel⟩
theorem group4419 : good archive 4419 24 := good_scan 4419 hs4419 proof4419.down
def hs4443 : List ℕ := [6, 27, 7, 13714, 6, 7, 1, 2099, 1, 10, 6, 7, 7, 27, 214, 347, 11, 7, 1, 83338, 16847, 22, 26, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4443 : PLift (scan archive 4443 hs4443 = true) := ⟨by decide +kernel⟩
theorem group4443 : good archive 4443 24 := good_scan 4443 hs4443 proof4443.down
def hs4467 : List ℕ := [0, 1, 11, 10, 10954, 7, 6, 82, 27779343, 15, 10, 11, 7, 6, 7, 3758, 35, 26, 59, 7, 23, 0, 11, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4467 : PLift (scan archive 4467 hs4467 = true) := ⟨by decide +kernel⟩
theorem group4467 : good archive 4467 24 := good_scan 4467 hs4467 proof4467.down
def hs4491 : List ℕ := [467, 7254855, 6, 7, 278, 7, 23, 99278, 15, 107, 15, 23, 35, 5099, 26, 15, 7, 5, 7, 6, 1, 7, 779, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4491 : PLift (scan archive 4491 hs4491 = true) := ⟨by decide +kernel⟩
theorem group4491 : good archive 4491 24 := good_scan 4491 hs4491 proof4491.down
def hs4515 : List ℕ := [65306, 38, 1, 6, 7, 15, 23, 62, 23, 7, 512783, 47, 7, 0, 399, 86, 14, 7, 8307, 63, 35, 6, 14, 1253927]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4515 : PLift (scan archive 4515 hs4515 = true) := ⟨by decide +kernel⟩
theorem group4515 : good archive 4515 24 := good_scan 4515 hs4515 proof4515.down
def hs4539 : List ℕ := [7, 7, 1623, 7, 14, 10, 143, 47, 11, 106, 123, 1, 7, 6, 7, 11, 7, 7, 6, 87, 6159, 7, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4539 : PLift (scan archive 4539 hs4539 = true) := ⟨by decide +kernel⟩
theorem group4539 : good archive 4539 24 := good_scan 4539 hs4539 proof4539.down
def hs4563 : List ℕ := [35, 6, 2827282, 386, 15, 7, 62, 11, 1, 7, 11, 23, 278, 14, 35, 15, 6, 526, 11, 915, 7, 7, 22, 22]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4563 : PLift (scan archive 4563 hs4563 = true) := ⟨by decide +kernel⟩
theorem group4563 : good archive 4563 24 := good_scan 4563 hs4563 proof4563.down
def hs4587 : List ℕ := [6, 15, 15, 278, 11, 1859, 29074, 6, 15, 15, 6, 6, 11, 10, 75, 11, 7, 1, 47943, 23, 26, 0, 14, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4587 : PLift (scan archive 4587 hs4587 = true) := ⟨by decide +kernel⟩
theorem group4587 : good archive 4587 24 := good_scan 4587 hs4587 proof4587.down
def hs4611 : List ℕ := [6, 14, 11, 95, 278, 7, 6, 10, 11, 3238, 15, 664947, 0, 0, 11, 14, 7, 303, 6, 7, 7, 15, 7, 27]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4611 : PLift (scan archive 4611 hs4611 = true) := ⟨by decide +kernel⟩
theorem group4611 : good archive 4611 24 := good_scan 4611 hs4611 proof4611.down
def hs4635 : List ℕ := [15, 7, 1283, 298, 7, 4434987, 7, 10, 6, 7, 38, 59, 39, 1, 7, 1, 7, 10, 1043, 207, 35, 23, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4635 : PLift (scan archive 4635 hs4635 = true) := ⟨by decide +kernel⟩
theorem group4635 : good archive 4635 24 := good_scan 4635 hs4635 proof4635.down
def hs4659 : List ℕ := [302, 10, 7, 83, 6, 7, 7, 0, 5266, 6, 26, 7, 23, 7, 21507, 14, 10, 22, 39, 7, 6, 26, 26, 10]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4659 : PLift (scan archive 4659 hs4659 = true) := ⟨by decide +kernel⟩
theorem group4659 : good archive 4659 24 := good_scan 4659 hs4659 proof4659.down

end Shards
