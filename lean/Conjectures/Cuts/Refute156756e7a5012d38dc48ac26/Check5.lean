import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Archive

/-
Adapted from Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE. Adapted to the Goldbach Proofs statement
and split into modules with separate numerical checks.
-/

namespace Shards
def hs6243 : List ℕ := [5327, 1, 27, 279, 4175, 2207, 4079, 138759, 45615, 7, 23, 14, 15, 7, 22, 6, 6, 1, 15, 15, 39, 10, 6, 747]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6243 : PLift (scan archive 6243 hs6243 = true) := ⟨by decide +kernel⟩
theorem group6243 : good archive 6243 24 := good_scan 6243 hs6243 proof6243.down
def hs6267 : List ℕ := [15, 15, 7, 38, 1380467, 14, 15, 1, 11, 118, 11, 35, 178, 315, 86, 4947, 7, 7, 4619, 423, 7, 11, 1127, 10]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6267 : PLift (scan archive 6267 hs6267 = true) := ⟨by decide +kernel⟩
theorem group6267 : good archive 6267 24 := good_scan 6267 hs6267 proof6267.down
def hs6291 : List ℕ := [7, 7, 11, 6, 2906, 23, 0, 7, 27, 167, 7, 45635, 7, 48675, 7, 7, 7, 7, 1322, 36109563, 7, 42815, 14, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6291 : PLift (scan archive 6291 hs6291 = true) := ⟨by decide +kernel⟩
theorem group6291 : good archive 6291 24 := good_scan 6291 hs6291 proof6291.down
def hs6315 : List ℕ := [1623, 6, 7, 195, 23, 278, 34, 15, 47, 6, 6, 59, 14, 83, 843, 1, 1, 27, 6, 59, 11, 7, 11, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6315 : PLift (scan archive 6315 hs6315 = true) := ⟨by decide +kernel⟩
theorem group6315 : good archive 6315 24 := good_scan 6315 hs6315 proof6315.down
def hs6339 : List ℕ := [7, 7, 1, 0, 159, 7, 6, 423, 9814847, 18827038, 7, 1370199, 0, 11, 35, 1, 143, 14, 15, 7, 7, 11, 35, 614]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6339 : PLift (scan archive 6339 hs6339 = true) := ⟨by decide +kernel⟩
theorem group6339 : good archive 6339 24 := good_scan 6339 hs6339 proof6339.down
def hs6363 : List ℕ := [35, 6, 11, 7, 10, 6, 7, 278, 167, 11093175, 23, 4275, 7, 14, 15, 34718, 7, 197143559, 303, 59, 7, 562, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6363 : PLift (scan archive 6363 hs6363 = true) := ⟨by decide +kernel⟩
theorem group6363 : good archive 6363 24 := good_scan 6363 hs6363 proof6363.down
def hs6387 : List ℕ := [27, 14, 1, 1306, 59, 7, 35, 35, 7, 7, 11, 35, 11, 13882887, 7, 7, 75, 11, 15, 75, 27, 7, 63, 1715]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6387 : PLift (scan archive 6387 hs6387 = true) := ⟨by decide +kernel⟩
theorem group6387 : good archive 6387 24 := good_scan 6387 hs6387 proof6387.down
def hs6411 : List ℕ := [1, 7, 11, 524116527, 1, 7, 887, 11, 10, 11, 6, 23, 119, 15, 27, 15, 7, 11, 47, 38, 1, 6, 17282, 87323]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6411 : PLift (scan archive 6411 hs6411 = true) := ⟨by decide +kernel⟩
theorem group6411 : good archive 6411 24 := good_scan 6411 hs6411 proof6411.down
def hs6435 : List ℕ := [1, 44379, 1, 34634, 6, 15, 7, 7, 1, 1, 7, 483, 17282, 35, 159, 7, 7, 7, 7, 118, 47, 38, 277367, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6435 : PLift (scan archive 6435 hs6435 = true) := ⟨by decide +kernel⟩
theorem group6435 : good archive 6435 24 := good_scan 6435 hs6435 proof6435.down
def hs6459 : List ℕ := [1791567435, 7, 7, 423, 7, 26, 6, 47, 47, 7, 15, 10, 147, 0, 23, 59, 7, 676415, 1514, 7, 10, 386, 7, 219]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6459 : PLift (scan archive 6459 hs6459 = true) := ⟨by decide +kernel⟩
theorem group6459 : good archive 6459 24 := good_scan 6459 hs6459 proof6459.down
def hs6483 : List ℕ := [82, 27998919, 119, 26, 7, 10, 6, 6, 7, 7, 7, 2066, 7, 22, 27, 1, 38, 11, 11, 26, 6, 7, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6483 : PLift (scan archive 6483 hs6483 = true) := ⟨by decide +kernel⟩
theorem group6483 : good archive 6483 24 := good_scan 6483 hs6483 proof6483.down
def hs6507 : List ℕ := [11, 459, 7, 7, 75, 6, 7, 1, 7, 185510115, 48267, 4006539, 119, 11, 87, 91443755, 15, 7, 7, 15, 107, 15, 23194, 14]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6507 : PLift (scan archive 6507 hs6507 = true) := ⟨by decide +kernel⟩
theorem group6507 : good archive 6507 24 := good_scan 6507 hs6507 proof6507.down
def hs6531 : List ℕ := [1, 143, 62, 7, 29038, 39, 17415, 63, 6, 7, 483, 7, 422, 9035, 22, 1, 147, 123, 27, 27, 7, 27, 11, 843]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6531 : PLift (scan archive 6531 hs6531 = true) := ⟨by decide +kernel⟩
theorem group6531 : good archive 6531 24 := good_scan 6531 hs6531 proof6531.down
def hs6555 : List ℕ := [27, 11, 39, 23, 26, 42982, 227, 7, 23, 95, 278, 10, 1347, 7, 15, 7, 179, 7, 130787, 23, 10, 38, 7, 219]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6555 : PLift (scan archive 6555 hs6555 = true) := ⟨by decide +kernel⟩
theorem group6555 : good archive 6555 24 := good_scan 6555 hs6555 proof6555.down
def hs6579 : List ℕ := [48267, 11, 11, 23, 10943, 863, 10762, 10, 6, 7, 7, 27, 7, 7, 203, 26, 6, 15, 5, 6, 5219, 159, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6579 : PLift (scan archive 6579 hs6579 = true) := ⟨by decide +kernel⟩
theorem group6579 : good archive 6579 24 := good_scan 6579 hs6579 proof6579.down
def hs6603 : List ℕ := [14, 46, 7, 59, 539, 41775, 47, 10, 256923, 1, 6, 7, 7, 10, 95, 395, 35, 11, 35, 3695, 15, 7, 27, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6603 : PLift (scan archive 6603 hs6603 = true) := ⟨by decide +kernel⟩
theorem group6603 : good archive 6603 24 := good_scan 6603 hs6603 proof6603.down
def hs6627 : List ℕ := [11, 1, 587, 7, 6, 7, 7, 27, 22, 0, 7, 7, 7, 47, 1503, 6, 14, 11, 22998255, 83, 2019, 6, 7, 23]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6627 : PLift (scan archive 6627 hs6627 = true) := ⟨by decide +kernel⟩
theorem group6627 : good archive 6627 24 := good_scan 6627 hs6627 proof6627.down
def hs6651 : List ℕ := [6, 41715, 34, 7, 7, 35, 7, 7, 23, 22, 567, 7, 7, 3579, 1, 147, 58, 1, 6, 27, 35, 6, 7, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6651 : PLift (scan archive 6651 hs6651 = true) := ⟨by decide +kernel⟩
theorem group6651 : good archive 6651 24 := good_scan 6651 hs6651 proof6651.down
def hs6675 : List ℕ := [135, 6, 1, 63, 34, 63, 14, 82, 7, 7, 10, 255, 6082, 95435, 7, 6, 59, 27, 23, 2043, 11, 6, 11, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6675 : PLift (scan archive 6675 hs6675 = true) := ⟨by decide +kernel⟩
theorem group6675 : good archive 6675 24 := good_scan 6675 hs6675 proof6675.down
def hs6699 : List ℕ := [6, 135, 7, 7, 44007, 15, 0, 915, 38, 7, 7, 7, 7, 83, 15, 7, 15, 95, 89456559914254265755215, 7, 7, 6, 6, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6699 : PLift (scan archive 6699 hs6699 = true) := ⟨by decide +kernel⟩
theorem group6699 : good archive 6699 24 := good_scan 6699 hs6699 proof6699.down
def hs6723 : List ℕ := [6, 23, 6, 6, 7, 2267722, 11, 11, 7, 1, 0, 0, 10, 7, 7, 5774, 7, 6, 10, 7, 15, 7, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6723 : PLift (scan archive 6723 hs6723 = true) := ⟨by decide +kernel⟩
theorem group6723 : good archive 6723 24 := good_scan 6723 hs6723 proof6723.down
def hs6747 : List ℕ := [15, 15, 134, 7, 143, 1094, 6, 6, 15, 14, 7, 27, 11, 39, 7, 0, 7, 7, 46, 7, 10970226416915, 6, 23, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6747 : PLift (scan archive 6747 hs6747 = true) := ⟨by decide +kernel⟩
theorem group6747 : good archive 6747 24 := good_scan 6747 hs6747 proof6747.down
def hs6771 : List ℕ := [1, 219, 35, 7, 7, 15178, 11, 40958, 83, 1623, 11, 2079, 7, 34, 879, 7, 475142, 59, 6, 6, 11, 23, 1143, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6771 : PLift (scan archive 6771 hs6771 = true) := ⟨by decide +kernel⟩
theorem group6771 : good archive 6771 24 := good_scan 6771 hs6771 proof6771.down
def hs6795 : List ℕ := [14, 35, 1, 0, 6, 920741439, 6, 122, 7, 27, 6, 14, 6, 7, 7, 47, 1, 39, 95, 11, 8026, 15, 22, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6795 : PLift (scan archive 6795 hs6795 = true) := ⟨by decide +kernel⟩
theorem group6795 : good archive 6795 24 := good_scan 6795 hs6795 proof6795.down
def hs6819 : List ℕ := [6503, 512783, 2546043, 73174, 6, 7, 6519, 2499, 629328423, 11, 82, 1, 227, 11, 15, 7, 11, 11, 322815, 11, 35, 862, 39, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6819 : PLift (scan archive 6819 hs6819 = true) := ⟨by decide +kernel⟩
theorem group6819 : good archive 6819 24 := good_scan 6819 hs6819 proof6819.down
def hs6843 : List ℕ := [27, 167, 26, 23, 227, 9989319, 123, 0, 11, 7, 7, 7, 202598135, 999, 3567, 7, 7, 3467, 166, 95, 7, 7, 11, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6843 : PLift (scan archive 6843 hs6843 = true) := ⟨by decide +kernel⟩
theorem group6843 : good archive 6843 24 := good_scan 6843 hs6843 proof6843.down
def hs6867 : List ℕ := [7, 7, 7, 179, 95, 63, 254, 10, 15, 27, 75075, 6, 15, 7, 7, 422, 7, 7, 14, 12819495, 15, 125843, 34, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6867 : PLift (scan archive 6867 hs6867 = true) := ⟨by decide +kernel⟩
theorem group6867 : good archive 6867 24 := good_scan 6867 hs6867 proof6867.down
def hs6891 : List ℕ := [11, 7, 423, 10, 15, 23, 26, 47, 11, 7, 92999, 22, 15, 2247, 11, 11, 7, 47, 27, 7, 23, 0, 7, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6891 : PLift (scan archive 6891 hs6891 = true) := ⟨by decide +kernel⟩
theorem group6891 : good archive 6891 24 := good_scan 6891 hs6891 proof6891.down
def hs6915 : List ℕ := [11, 7, 7, 123, 35, 11, 7, 7, 4875, 7, 179, 27, 15, 14, 143, 22, 7, 48719, 11, 935, 1, 6, 14, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6915 : PLift (scan archive 6915 hs6915 = true) := ⟨by decide +kernel⟩
theorem group6915 : good archive 6915 24 := good_scan 6915 hs6915 proof6915.down
def hs6939 : List ℕ := [6, 7, 10647, 22, 119, 23, 221333579, 7, 7, 0, 10, 7, 1347, 143, 27, 26, 11, 15, 118, 7, 7, 4, 6719, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6939 : PLift (scan archive 6939 hs6939 = true) := ⟨by decide +kernel⟩
theorem group6939 : good archive 6939 24 := good_scan 6939 hs6939 proof6939.down
def hs6963 : List ℕ := [7, 46, 387, 15, 38, 7, 7, 1, 7, 15, 6, 11, 2363, 34, 5319, 10, 38, 1382303, 11, 7, 663, 15, 278, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6963 : PLift (scan archive 6963 hs6963 = true) := ⟨by decide +kernel⟩
theorem group6963 : good archive 6963 24 := good_scan 6963 hs6963 proof6963.down
def hs6987 : List ℕ := [7, 22, 7, 6, 23, 446, 10, 95, 15, 167, 7, 23, 2207, 7, 35079, 1, 2999, 39, 394, 63, 207, 107, 1643, 143]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6987 : PLift (scan archive 6987 hs6987 = true) := ⟨by decide +kernel⟩
theorem group6987 : good archive 6987 24 := good_scan 6987 hs6987 proof6987.down
def hs7011 : List ℕ := [6, 10, 142, 195, 87513334, 27, 1, 7, 7, 1, 94, 7, 1282, 1, 39, 26, 94, 47, 423279, 7, 1821983315, 15, 15, 23]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7011 : PLift (scan archive 7011 hs7011 = true) := ⟨by decide +kernel⟩
theorem group7011 : good archive 7011 24 := good_scan 7011 hs7011 proof7011.down
def hs7035 : List ℕ := [94, 6, 166, 7, 95, 74, 23, 31565559, 11, 11, 7, 7, 7, 7, 7, 23, 5906, 527, 6915, 7, 6, 1, 75, 10]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7035 : PLift (scan archive 7035 hs7035 = true) := ⟨by decide +kernel⟩
theorem group7035 : good archive 7035 24 := good_scan 7035 hs7035 proof7035.down
def hs7059 : List ℕ := [35, 6, 256923, 16462, 1, 35, 6, 459, 1007, 387, 59, 7, 6, 6, 6, 0, 6, 7, 59, 5459, 7, 1, 6, 0]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7059 : PLift (scan archive 7059 hs7059 = true) := ⟨by decide +kernel⟩
theorem group7059 : good archive 7059 24 := good_scan 7059 hs7059 proof7059.down
def hs7083 : List ℕ := [7, 7, 7, 2890935, 11, 39, 16527, 7, 138003, 6, 23, 135, 6, 11, 38, 7, 1, 6, 1, 303334, 7, 10, 1370490205803, 10]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7083 : PLift (scan archive 7083 hs7083 = true) := ⟨by decide +kernel⟩
theorem group7083 : good archive 7083 24 := good_scan 7083 hs7083 proof7083.down
def hs7107 : List ℕ := [7, 4035, 7, 67834715, 35, 14, 10, 46, 7, 51994, 18207, 7, 23, 935, 7, 7, 7, 11, 1, 7, 10, 7, 7, 7418]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7107 : PLift (scan archive 7107 hs7107 = true) := ⟨by decide +kernel⟩
theorem group7107 : good archive 7107 24 := good_scan 7107 hs7107 proof7107.down
def hs7131 : List ℕ := [7, 14, 80463, 27, 1, 23435, 15, 6, 1187, 7, 23, 819, 75, 7, 11, 11, 0, 7, 147, 11, 15, 11, 447, 1019]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7131 : PLift (scan archive 7131 hs7131 = true) := ⟨by decide +kernel⟩
theorem group7131 : good archive 7131 24 := good_scan 7131 hs7131 proof7131.down
def hs7155 : List ℕ := [0, 15, 719, 14, 7, 1, 1, 15, 1, 27, 47, 143, 6, 95, 7, 23, 7, 119, 303, 6, 6, 405733655, 7, 1374203]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7155 : PLift (scan archive 7155 hs7155 = true) := ⟨by decide +kernel⟩
theorem group7155 : good archive 7155 24 := good_scan 7155 hs7155 proof7155.down
def hs7179 : List ℕ := [7, 22, 1, 178, 75, 15, 14, 6, 23, 11, 7, 59, 1, 14, 7, 122, 1143, 1, 26, 3449527967, 15, 7, 7, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7179 : PLift (scan archive 7179 hs7179 = true) := ⟨by decide +kernel⟩
theorem group7179 : good archive 7179 24 := good_scan 7179 hs7179 proof7179.down
def hs7203 : List ℕ := [7, 75, 6, 75, 7, 83, 14, 7, 1, 147, 7, 11, 202598135, 7, 6, 7, 6, 7, 14, 7, 35, 10, 298, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7203 : PLift (scan archive 7203 hs7203 = true) := ⟨by decide +kernel⟩
theorem group7203 : good archive 7203 24 := good_scan 7203 hs7203 proof7203.down
def hs7227 : List ℕ := [15, 6, 15, 11, 1, 74, 7, 7, 95, 15, 6, 14, 167, 15, 7, 58, 11, 1124295, 542, 35, 1, 14, 7, 83]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7227 : PLift (scan archive 7227 hs7227 = true) := ⟨by decide +kernel⟩
theorem group7227 : good archive 7227 24 := good_scan 7227 hs7227 proof7227.down
def hs7251 : List ℕ := [83, 8482, 7, 10, 15, 7, 35, 1380467, 107, 10, 205215, 26, 7, 123, 218, 6, 7, 7, 22, 10, 6, 6, 7, 35]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7251 : PLift (scan archive 7251 hs7251 = true) := ⟨by decide +kernel⟩
theorem group7251 : good archive 7251 24 := good_scan 7251 hs7251 proof7251.down
def hs7275 : List ℕ := [14, 107, 7, 27, 10, 35, 46, 1347, 7, 23387087, 7, 107, 14, 322815, 45171719, 238851879, 7, 46, 7, 15, 7, 7, 6, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7275 : PLift (scan archive 7275 hs7275 = true) := ⟨by decide +kernel⟩
theorem group7275 : good archive 7275 24 := good_scan 7275 hs7275 proof7275.down
def hs7299 : List ℕ := [26, 39, 11, 7, 27998919, 11, 0, 47, 1592147255, 7, 7, 1514, 167, 3575, 7, 15, 6, 7, 608469322, 2614, 6, 11, 6, 102959]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7299 : PLift (scan archive 7299 hs7299 = true) := ⟨by decide +kernel⟩
theorem group7299 : good archive 7299 24 := good_scan 7299 hs7299 proof7299.down
def hs7323 : List ℕ := [7, 39, 7, 6, 15, 11, 7, 59, 7, 7, 9875, 9442, 10, 15, 1, 1, 10, 14, 1, 15, 11, 7, 6, 27]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7323 : PLift (scan archive 7323 hs7323 = true) := ⟨by decide +kernel⟩
theorem group7323 : good archive 7323 24 := good_scan 7323 hs7323 proof7323.down
def hs7347 : List ℕ := [6, 7, 7, 10215, 1, 27, 6375, 283420107, 7, 30563979, 555, 15, 1, 7, 7, 7, 7, 15, 6, 18959, 7, 7, 39, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7347 : PLift (scan archive 7347 hs7347 = true) := ⟨by decide +kernel⟩
theorem group7347 : good archive 7347 24 := good_scan 7347 hs7347 proof7347.down
def hs7371 : List ℕ := [15, 119, 27, 0, 35, 447, 1655, 1, 123, 2273734487, 7, 35, 1, 6, 7, 178, 7, 4023, 7667, 11, 6, 7, 59, 143]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7371 : PLift (scan archive 7371 hs7371 = true) := ⟨by decide +kernel⟩
theorem group7371 : good archive 7371 24 := good_scan 7371 hs7371 proof7371.down
def hs7395 : List ℕ := [86, 7, 11, 0, 7, 7, 119, 39, 10, 22, 392542, 39, 7, 135, 15, 7, 6, 14, 7, 7, 39, 7, 10, 46]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7395 : PLift (scan archive 7395 hs7395 = true) := ⟨by decide +kernel⟩
theorem group7395 : good archive 7395 24 := good_scan 7395 hs7395 proof7395.down
def hs7419 : List ℕ := [23, 39, 7, 11, 7, 63, 7, 0, 7, 27, 11, 8039428886833743, 14, 1, 244798, 46, 7, 63, 295103, 10, 23, 38, 10, 14]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7419 : PLift (scan archive 7419 hs7419 = true) := ⟨by decide +kernel⟩
theorem group7419 : good archive 7419 24 := good_scan 7419 hs7419 proof7419.down
def hs7443 : List ℕ := [27, 7, 1, 47, 278, 7, 6, 11, 6, 11, 7, 11, 278, 7, 11, 11, 6, 26, 59, 7, 478846, 7, 7, 83]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7443 : PLift (scan archive 7443 hs7443 = true) := ⟨by decide +kernel⟩
theorem group7443 : good archive 7443 24 := good_scan 7443 hs7443 proof7443.down
def hs7467 : List ℕ := [119, 2183, 7, 6, 7, 4259, 7, 447, 6, 1, 6, 15, 327, 15, 38, 10, 195, 7, 15, 37607, 23, 887, 34, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7467 : PLift (scan archive 7467 hs7467 = true) := ⟨by decide +kernel⟩
theorem group7467 : good archive 7467 24 := good_scan 7467 hs7467 proof7467.down
def hs7491 : List ℕ := [6, 15, 7, 7, 179, 2463, 7, 7, 6, 86, 6, 98207, 0, 11, 265715, 7, 7, 11, 87, 23, 7, 22, 7, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7491 : PLift (scan archive 7491 hs7491 = true) := ⟨by decide +kernel⟩
theorem group7491 : good archive 7491 24 := good_scan 7491 hs7491 proof7491.down
def hs7515 : List ℕ := [75, 6, 7, 7, 7, 42982, 1763, 7418, 14, 6, 1403, 7, 7, 7, 7, 23, 22, 6, 23, 6, 0, 7, 11, 63]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7515 : PLift (scan archive 7515 hs7515 = true) := ⟨by decide +kernel⟩
theorem group7515 : good archive 7515 24 := good_scan 7515 hs7515 proof7515.down
def hs7539 : List ℕ := [215, 14, 7, 15, 1347, 1, 6, 7, 7, 23, 11, 15, 7, 77107406, 6, 11, 7, 1859, 13086519, 7, 455, 7, 47, 24287]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7539 : PLift (scan archive 7539 hs7539 = true) := ⟨by decide +kernel⟩
theorem group7539 : good archive 7539 24 := good_scan 7539 hs7539 proof7539.down
def hs7563 : List ℕ := [59, 1, 7, 6, 7, 792519, 7, 7, 7, 1, 64819187, 4875, 6, 539, 11, 63, 5327, 7, 7, 7, 503, 23, 7, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7563 : PLift (scan archive 7563 hs7563 = true) := ⟨by decide +kernel⟩
theorem group7563 : good archive 7563 24 := good_scan 7563 hs7563 proof7563.down
def hs7587 : List ℕ := [7, 63, 7, 1, 8147, 1, 7, 6, 6, 63, 14, 7, 7, 15, 15, 15, 15, 34568103, 35, 78766, 7, 6375, 226, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7587 : PLift (scan archive 7587 hs7587 = true) := ⟨by decide +kernel⟩
theorem group7587 : good archive 7587 24 := good_scan 7587 hs7587 proof7587.down
def hs7611 : List ℕ := [7, 167, 6, 9039, 6, 107, 135, 7, 7, 46, 23, 7, 7, 6, 6, 7, 23, 7, 27, 10, 7, 11, 6, 26]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7611 : PLift (scan archive 7611 hs7611 = true) := ⟨by decide +kernel⟩
theorem group7611 : good archive 7611 24 := good_scan 7611 hs7611 proof7611.down
def hs7635 : List ℕ := [63, 1295, 47, 7, 7, 7, 7, 22, 7, 22, 7, 7, 14, 7, 1621772675, 58, 143, 7, 7, 6506, 7, 15, 119, 899]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7635 : PLift (scan archive 7635 hs7635 = true) := ⟨by decide +kernel⟩
theorem group7635 : good archive 7635 24 := good_scan 7635 hs7635 proof7635.down
def hs7659 : List ℕ := [82, 7, 15, 1, 7, 12747, 7, 526, 38, 7, 288828963, 0, 106, 6, 7, 15, 298, 20494, 7, 7, 7, 22, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7659 : PLift (scan archive 7659 hs7659 = true) := ⟨by decide +kernel⟩
theorem group7659 : good archive 7659 24 := good_scan 7659 hs7659 proof7659.down
def hs7683 : List ℕ := [6, 7, 23, 6, 7, 23, 11, 14, 328299, 9447, 6, 1, 266118298, 3202, 11, 6, 15, 6, 7, 7, 7, 6, 2603, 975]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7683 : PLift (scan archive 7683 hs7683 = true) := ⟨by decide +kernel⟩
theorem group7683 : good archive 7683 24 := good_scan 7683 hs7683 proof7683.down
def hs7707 : List ℕ := [7, 819, 23, 59, 7, 47, 87, 10, 1143, 7, 7, 46, 6, 15, 1127, 22, 7, 23, 6, 7, 707, 7, 39, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7707 : PLift (scan archive 7707 hs7707 = true) := ⟨by decide +kernel⟩
theorem group7707 : good archive 7707 24 := good_scan 7707 hs7707 proof7707.down
def hs7731 : List ℕ := [6, 11, 7, 134, 6, 11, 14, 15, 135, 15, 7, 6, 7, 59855, 7, 10, 7, 7, 7, 27, 1323, 7, 1, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7731 : PLift (scan archive 7731 hs7731 = true) := ⟨by decide +kernel⟩
theorem group7731 : good archive 7731 24 := good_scan 7731 hs7731 proof7731.down
def hs7755 : List ℕ := [623, 135, 35, 27, 34, 62, 83, 7, 23, 6, 5667275, 219, 346, 15, 7, 39, 7, 11, 95, 105035, 15, 6, 3902927, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7755 : PLift (scan archive 7755 hs7755 = true) := ⟨by decide +kernel⟩
theorem group7755 : good archive 7755 24 := good_scan 7755 hs7755 proof7755.down
def hs7779 : List ℕ := [7, 7, 7, 26, 7, 118479, 35, 59, 3335, 35, 1, 15, 14, 7, 11, 7, 39, 15, 26]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof7779 : PLift (scan archive 7779 hs7779 = true) := ⟨by decide +kernel⟩
theorem group7779 : good archive 7779 19 := good_scan 7779 hs7779 proof7779.down

end Shards
