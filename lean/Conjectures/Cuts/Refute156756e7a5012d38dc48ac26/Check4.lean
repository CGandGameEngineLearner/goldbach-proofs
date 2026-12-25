import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Archive

/-
Adapted from Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE. Adapted to the Goldbach Proofs statement
and split into modules with separate numerical checks.
-/

namespace Shards
def hs4683 : List ℕ := [11, 7, 1, 2018, 7, 38579, 75, 18591598, 15, 894855, 7, 94406483, 39, 47, 6, 197143559, 7, 18827038, 7, 5374, 586, 0, 7, 935]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4683 : PLift (scan archive 4683 hs4683 = true) := ⟨by decide +kernel⟩
theorem group4683 : good archive 4683 24 := good_scan 4683 hs4683 proof4683.down
def hs4707 : List ℕ := [46, 14, 802, 94, 11, 22, 7, 975, 6, 6, 818, 5398, 107, 11, 27, 7, 14, 27, 34, 7, 7, 11, 6135, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4707 : PLift (scan archive 4707 hs4707 = true) := ⟨by decide +kernel⟩
theorem group4707 : good archive 4707 24 := good_scan 4707 hs4707 proof4707.down
def hs4731 : List ℕ := [7, 0, 6, 6, 7, 1227, 27, 23, 521355299, 6, 1, 3326, 7, 3413258, 47, 7, 11, 7, 11, 512783, 7, 26, 65486667255, 10]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4731 : PLift (scan archive 4731 hs4731 = true) := ⟨by decide +kernel⟩
theorem group4731 : good archive 4731 24 := good_scan 4731 hs4731 proof4731.down
def hs4755 : List ℕ := [7, 15, 39, 26, 195, 1623, 7, 719, 6, 63, 0, 7, 6, 7, 192725687, 39, 39, 7, 7, 14979, 1, 7, 6, 23]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4755 : PLift (scan archive 4755 hs4755 = true) := ⟨by decide +kernel⟩
theorem group4755 : good archive 4755 24 := good_scan 4755 hs4755 proof4755.down
def hs4779 : List ℕ := [1, 7, 11, 7, 10264886, 1323, 11, 11, 27, 7, 14, 675, 7, 27, 226, 23, 63, 7, 298, 6, 7, 10215, 82, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4779 : PLift (scan archive 4779 hs4779 = true) := ⟨by decide +kernel⟩
theorem group4779 : good archive 4779 24 := good_scan 4779 hs4779 proof4779.down
def hs4803 : List ℕ := [6, 562, 7, 6, 7, 7, 2854, 143, 27, 10, 6, 7, 7, 15, 15, 7, 58035, 75, 14, 7, 11, 7, 22, 35]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4803 : PLift (scan archive 4803 hs4803 = true) := ⟨by decide +kernel⟩
theorem group4803 : good archive 4803 24 := good_scan 4803 hs4803 proof4803.down
def hs4827 : List ℕ := [7, 197143559, 7, 6, 24287, 15, 11, 215, 167, 0, 35, 83, 7, 7, 74, 7, 26, 47, 278, 699, 39, 7, 15, 14]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4827 : PLift (scan archive 4827 hs4827 = true) := ⟨by decide +kernel⟩
theorem group4827 : good archive 4827 24 := good_scan 4827 hs4827 proof4827.down
def hs4851 : List ℕ := [0, 7, 7, 6, 6, 335, 6585539, 567, 7, 82, 7, 9818, 7, 6, 65486667255, 7, 35, 7, 47, 95, 87, 3620843130625019, 47, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4851 : PLift (scan archive 4851 hs4851 = true) := ⟨by decide +kernel⟩
theorem group4851 : good archive 4851 24 := good_scan 4851 hs4851 proof4851.down
def hs4875 : List ℕ := [87513334, 7, 7, 14, 7, 63, 83, 7, 6, 6, 47, 7, 7, 694, 7, 22, 7, 275, 7, 838, 11, 35, 6, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4875 : PLift (scan archive 4875 hs4875 = true) := ⟨by decide +kernel⟩
theorem group4875 : good archive 4875 24 := good_scan 4875 hs4875 proof4875.down
def hs4899 : List ℕ := [7, 74, 135, 7, 23, 87, 6, 7, 7, 250953519, 6, 7, 7, 7, 7, 7, 6, 1, 7, 10, 11, 143, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4899 : PLift (scan archive 4899 hs4899 = true) := ⟨by decide +kernel⟩
theorem group4899 : good archive 4899 24 := good_scan 4899 hs4899 proof4899.down
def hs4923 : List ℕ := [254, 6, 7, 1113184704854, 6, 1, 95, 7, 10, 7, 86, 5687, 3862, 6, 6, 86, 197143559, 11, 75, 215, 7, 6, 0, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4923 : PLift (scan archive 4923 hs4923 = true) := ⟨by decide +kernel⟩
theorem group4923 : good archive 4923 24 := good_scan 4923 hs4923 proof4923.down
def hs4947 : List ℕ := [7, 1, 22707, 22, 7, 7, 7, 13935, 10, 347, 27, 7, 7, 215, 7, 10, 6, 6, 27, 11, 22, 6, 35, 318695]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4947 : PLift (scan archive 4947 hs4947 = true) := ⟨by decide +kernel⟩
theorem group4947 : good archive 4947 24 := good_scan 4947 hs4947 proof4947.down
def hs4971 : List ℕ := [7, 6, 7, 7, 23, 11, 7, 39, 26, 11, 35, 95, 7, 227, 7, 7, 35, 7, 6, 6, 7, 7, 63, 23]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4971 : PLift (scan archive 4971 hs4971 = true) := ⟨by decide +kernel⟩
theorem group4971 : good archive 4971 24 := good_scan 4971 hs4971 proof4971.down
def hs4995 : List ℕ := [39, 1115, 1, 7, 15, 562, 7, 26, 123, 7, 7, 11, 34, 37607, 11, 107, 6, 1, 43478, 107, 758, 7, 15, 147]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof4995 : PLift (scan archive 4995 hs4995 = true) := ⟨by decide +kernel⟩
theorem group4995 : good archive 4995 24 := good_scan 4995 hs4995 proof4995.down
def hs5019 : List ℕ := [1895, 11, 34, 185510115, 7, 27, 1, 7, 95, 10, 7, 6, 7, 7, 11703, 6, 6, 15, 7, 7, 6, 7, 7, 87]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5019 : PLift (scan archive 5019 hs5019 = true) := ⟨by decide +kernel⟩
theorem group5019 : good archive 5019 24 := good_scan 5019 hs5019 proof5019.down
def hs5043 : List ℕ := [74, 10, 15, 63, 23, 7, 0, 512783, 6, 7, 23, 23, 10215, 26, 11, 296807354, 6, 166, 7, 202, 7, 95, 627, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5043 : PLift (scan archive 5043 hs5043 = true) := ⟨by decide +kernel⟩
theorem group5043 : good archive 5043 24 := good_scan 5043 hs5043 proof5043.down
def hs5067 : List ℕ := [83, 7, 1, 482, 1, 1019, 27, 6, 47, 14, 6, 11, 11, 46, 34, 7, 83, 95, 46, 11, 7, 6, 7, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5067 : PLift (scan archive 5067 hs5067 = true) := ⟨by decide +kernel⟩
theorem group5067 : good archive 5067 24 := good_scan 5067 hs5067 proof5067.down
def hs5091 : List ℕ := [11, 7, 7, 1, 635, 11, 134, 6, 10, 194, 25967, 0, 119, 179, 13386639, 218, 7, 11, 226, 26, 7, 7, 75, 24083]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5091 : PLift (scan archive 5091 hs5091 = true) := ⟨by decide +kernel⟩
theorem group5091 : good archive 5091 24 := good_scan 5091 hs5091 proof5091.down
def hs5115 : List ℕ := [11, 27, 119, 75, 15, 26, 23, 66299, 107, 3419, 27, 7, 7, 773438, 383, 11, 0, 34, 11, 38, 1, 7, 7, 35]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5115 : PLift (scan archive 5115 hs5115 = true) := ⟨by decide +kernel⟩
theorem group5115 : good archive 5115 24 := good_scan 5115 hs5115 proof5115.down
def hs5139 : List ℕ := [0, 6, 7, 7, 135, 7, 23, 7, 7, 7, 11, 46, 27, 7, 7, 6, 0, 15, 7, 226, 95, 7, 135, 147]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5139 : PLift (scan archive 5139 hs5139 = true) := ⟨by decide +kernel⟩
theorem group5139 : good archive 5139 24 := good_scan 5139 hs5139 proof5139.down
def hs5163 : List ℕ := [23, 47, 4815406, 7, 27, 135, 7, 0, 49526, 7, 1047, 7, 27, 6, 10942827, 11, 7, 10, 35, 15, 1, 36706, 6, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5163 : PLift (scan archive 5163 hs5163 = true) := ⟨by decide +kernel⟩
theorem group5163 : good archive 5163 24 := good_scan 5163 hs5163 proof5163.down
def hs5187 : List ℕ := [75, 1217746, 7, 35, 38, 6, 6, 383, 7, 1, 7, 23, 975, 302, 7, 6, 11, 36099, 14, 194655, 6, 7, 59, 1351779]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5187 : PLift (scan archive 5187 hs5187 = true) := ⟨by decide +kernel⟩
theorem group5187 : good archive 5187 24 := good_scan 5187 hs5187 proof5187.down
def hs5211 : List ℕ := [7, 19023, 15, 6, 6, 14, 1, 915, 4127, 14, 215, 6, 15, 915, 22, 7, 7, 7, 7, 16905159, 7, 6, 1, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5211 : PLift (scan archive 5211 hs5211 = true) := ⟨by decide +kernel⟩
theorem group5211 : good archive 5211 24 := good_scan 5211 hs5211 proof5211.down
def hs5235 : List ℕ := [26, 6, 95, 14, 887, 63, 22, 47, 47, 330926, 1, 7, 227, 6, 39, 7, 7, 4875, 39, 22, 7, 10, 279, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5235 : PLift (scan archive 5235 hs5235 = true) := ⟨by decide +kernel⟩
theorem group5235 : good archive 5235 24 := good_scan 5235 hs5235 proof5235.down
def hs5259 : List ℕ := [195, 10, 7, 11, 7, 6, 15, 7, 1127, 11, 6, 7, 7, 7, 63, 11, 46, 23, 0, 7, 10, 7, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5259 : PLift (scan archive 5259 hs5259 = true) := ⟨by decide +kernel⟩
theorem group5259 : good archive 5259 24 := good_scan 5259 hs5259 proof5259.down
def hs5283 : List ℕ := [1127, 23, 7, 1351779, 7, 63, 7, 11, 82, 7, 1351779, 10647, 7, 27, 47, 11, 7, 11, 39, 15, 7, 7, 10, 26]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5283 : PLift (scan archive 5283 hs5283 = true) := ⟨by decide +kernel⟩
theorem group5283 : good archive 5283 24 := good_scan 5283 hs5283 proof5283.down
def hs5307 : List ℕ := [7, 15, 7, 10, 7, 7, 6, 7, 27, 0, 7, 15, 11528122, 63, 27, 7, 62, 63, 482, 10, 7, 15, 15, 23]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5307 : PLift (scan archive 5307 hs5307 = true) := ⟨by decide +kernel⟩
theorem group5307 : good archive 5307 24 := good_scan 5307 hs5307 proof5307.down
def hs5331 : List ℕ := [7, 3902927, 226, 6, 7, 7, 11, 7, 7, 6, 11528122, 6, 1955, 7, 7, 7, 14, 215, 7, 766, 27, 1, 38, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5331 : PLift (scan archive 5331 hs5331 = true) := ⟨by decide +kernel⟩
theorem group5331 : good archive 5331 24 := good_scan 5331 hs5331 proof5331.down
def hs5355 : List ℕ := [2065443, 38, 1043343, 7, 6, 1, 7, 7, 15, 11, 278, 7815, 275, 6, 0, 7, 15, 7, 6, 50235, 7, 11, 15, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5355 : PLift (scan archive 5355 hs5355 = true) := ⟨by decide +kernel⟩
theorem group5355 : good archive 5355 24 := good_scan 5355 hs5355 proof5355.down
def hs5379 : List ℕ := [7, 11, 1203, 459, 83, 7, 7, 1659, 15, 14, 7, 0, 15, 7, 0, 6, 11, 14, 7, 27, 7, 63, 70805498, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5379 : PLift (scan archive 5379 hs5379 = true) := ⟨by decide +kernel⟩
theorem group5379 : good archive 5379 24 := good_scan 5379 hs5379 proof5379.down
def hs5403 : List ℕ := [7, 7, 15, 7, 61379, 203, 4059, 7, 35, 27243447, 5, 38, 38, 11, 14, 6, 23, 562, 47, 6, 6, 218, 278, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5403 : PLift (scan archive 5403 hs5403 = true) := ⟨by decide +kernel⟩
theorem group5403 : good archive 5403 24 := good_scan 5403 hs5403 proof5403.down
def hs5427 : List ℕ := [1347, 6, 7, 15, 6, 219, 7, 3419, 23, 39, 0, 69183, 1655, 7, 7, 1, 21598, 335, 74, 7, 11, 707, 7, 26]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5427 : PLift (scan archive 5427 hs5427 = true) := ⟨by decide +kernel⟩
theorem group5427 : good archive 5427 24 := good_scan 5427 hs5427 proof5427.down
def hs5451 : List ℕ := [10, 11, 7, 7, 16187, 15, 22, 7, 8188043123573664767, 38, 0, 7, 0, 7, 38, 7, 11, 11, 35, 27, 7, 7, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5451 : PLift (scan archive 5451 hs5451 = true) := ⟨by decide +kernel⟩
theorem group5451 : good archive 5451 24 := good_scan 5451 hs5451 proof5451.down
def hs5475 : List ℕ := [87513334, 7, 7, 15, 3320223, 38, 10, 394, 1047, 7, 707, 40384715, 2603, 15, 7, 23, 63, 7, 26, 10, 11, 14, 1895, 2986]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5475 : PLift (scan archive 5475 hs5475 = true) := ⟨by decide +kernel⟩
theorem group5475 : good archive 5475 24 := good_scan 5475 hs5475 proof5475.down
def hs5499 : List ℕ := [1, 6, 7, 6, 87, 27, 59, 6, 275, 75, 6, 22, 7, 58035, 11, 27, 7, 7, 6, 7, 6, 87513334, 58, 87]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5499 : PLift (scan archive 5499 hs5499 = true) := ⟨by decide +kernel⟩
theorem group5499 : good archive 5499 24 := good_scan 5499 hs5499 proof5499.down
def hs5523 : List ℕ := [279, 15, 7, 33743, 11, 7, 719, 167, 11, 7, 7, 10, 86, 262, 6, 59, 75, 95, 7, 6, 7, 35, 1, 562]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5523 : PLift (scan archive 5523 hs5523 = true) := ⟨by decide +kernel⟩
theorem group5523 : good archive 5523 24 := good_scan 5523 hs5523 proof5523.down
def hs5547 : List ℕ := [23, 22, 10, 278, 6, 698, 11, 23, 7, 2043, 22, 7, 15, 107, 15, 15, 6, 6, 23, 6, 10, 6, 279, 11847]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5547 : PLift (scan archive 5547 hs5547 = true) := ⟨by decide +kernel⟩
theorem group5547 : good archive 5547 24 := good_scan 5547 hs5547 proof5547.down
def hs5571 : List ℕ := [35, 83, 6, 10, 179, 26, 23, 11490927, 6, 6, 87, 899, 87, 7, 46, 327, 10, 7, 34, 7, 7, 94, 3555, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5571 : PLift (scan archive 5571 hs5571 = true) := ⟨by decide +kernel⟩
theorem group5571 : good archive 5571 24 := good_scan 5571 hs5571 proof5571.down
def hs5595 : List ℕ := [21418, 10, 11, 10, 848354735, 15, 6, 11, 7, 14, 10, 4779, 187743, 803, 7, 7, 35, 15, 147, 11, 5099, 10, 7, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5595 : PLift (scan archive 5595 hs5595 = true) := ⟨by decide +kernel⟩
theorem group5595 : good archive 5595 24 := good_scan 5595 hs5595 proof5595.down
def hs5619 : List ℕ := [37607, 278, 22, 6, 7, 15, 15, 7, 7, 7, 562, 87, 22, 35, 6, 478, 0, 7, 59, 7, 11, 11, 15, 3575]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5619 : PLift (scan archive 5619 hs5619 = true) := ⟨by decide +kernel⟩
theorem group5619 : good archive 5619 24 := good_scan 5619 hs5619 proof5619.down
def hs5643 : List ℕ := [7, 38, 7418, 14, 7, 47, 11, 10215, 9279, 7, 46, 6, 6, 15, 7, 7, 7, 14, 146, 7, 11, 6, 6, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5643 : PLift (scan archive 5643 hs5643 = true) := ⟨by decide +kernel⟩
theorem group5643 : good archive 5643 24 := good_scan 5643 hs5643 proof5643.down
def hs5667 : List ℕ := [27, 7, 23, 0, 6, 15, 7, 118, 11, 7, 119, 7, 7, 7, 15, 10, 46, 68106203, 7, 1438, 23, 6, 6375, 413615]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5667 : PLift (scan archive 5667 hs5667 = true) := ⟨by decide +kernel⟩
theorem group5667 : good archive 5667 24 := good_scan 5667 hs5667 proof5667.down
def hs5691 : List ℕ := [6, 143, 75, 1347, 87513334, 675, 7, 7, 23, 7, 347502687, 1, 7, 227, 7479, 10, 6, 6, 15, 7, 15, 0, 18959, 4307]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5691 : PLift (scan archive 5691 hs5691 = true) := ⟨by decide +kernel⟩
theorem group5691 : good archive 5691 24 := good_scan 5691 hs5691 proof5691.down
def hs5715 : List ℕ := [82, 2062, 167, 7, 15, 11, 35039, 7082, 7, 5, 11, 15, 26, 7, 2447, 14, 1, 39, 7, 9599, 197143559, 7, 6, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5715 : PLift (scan archive 5715 hs5715 = true) := ⟨by decide +kernel⟩
theorem group5715 : good archive 5715 24 := good_scan 5715 hs5715 proof5715.down
def hs5739 : List ℕ := [6, 7, 7, 22, 59, 75, 14, 818, 7, 7, 15, 15, 11, 10, 6, 7, 7, 447, 6, 7, 107, 10215, 159, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5739 : PLift (scan archive 5739 hs5739 = true) := ⟨by decide +kernel⟩
theorem group5739 : good archive 5739 24 := good_scan 5739 hs5739 proof5739.down
def hs5763 : List ℕ := [35, 11, 7, 62, 6, 7, 514, 2273734487, 8595, 7, 262, 23, 146550688875, 11, 1, 7, 11, 0, 7, 27, 23, 2426, 14, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5763 : PLift (scan archive 5763 hs5763 = true) := ⟨by decide +kernel⟩
theorem group5763 : good archive 5763 24 := good_scan 5763 hs5763 proof5763.down
def hs5787 : List ℕ := [11, 6, 7, 15, 316587298, 3495, 4138059, 10, 7, 1895, 7, 7925879, 11, 7, 27, 23, 6, 7, 7, 11, 11, 39, 1, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5787 : PLift (scan archive 5787 hs5787 = true) := ⟨by decide +kernel⟩
theorem group5787 : good archive 5787 24 := good_scan 5787 hs5787 proof5787.down
def hs5811 : List ℕ := [11, 7, 25295, 26, 15, 35, 0, 11, 206, 255, 22, 6, 6, 34, 85568579, 563, 7, 15, 7, 167, 1043271183, 122, 7, 23]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5811 : PLift (scan archive 5811 hs5811 = true) := ⟨by decide +kernel⟩
theorem group5811 : good archive 5811 24 := good_scan 5811 hs5811 proof5811.down
def hs5835 : List ℕ := [58, 7, 255059, 9271547, 6, 1, 6, 1, 7, 6, 6, 167, 7, 7, 15, 2192726, 35, 263, 7, 75, 7, 7, 6, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5835 : PLift (scan archive 5835 hs5835 = true) := ⟨by decide +kernel⟩
theorem group5835 : good archive 5835 24 := good_scan 5835 hs5835 proof5835.down
def hs5859 : List ℕ := [23, 7, 15, 204191674, 562, 7, 7, 87, 3242, 47, 11, 11, 14, 35, 7, 1347, 6, 6, 5639, 7, 114132469455, 7, 6, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5859 : PLift (scan archive 5859 hs5859 = true) := ⟨by decide +kernel⟩
theorem group5859 : good archive 5859 24 := good_scan 5859 hs5859 proof5859.down
def hs5883 : List ℕ := [265715, 899, 11, 903447, 6, 7, 4059, 613082, 11, 322815, 3602151845014, 4875, 2273734487, 1351779, 4703, 39, 87, 6, 35, 698, 63, 27, 215, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5883 : PLift (scan archive 5883 hs5883 = true) := ⟨by decide +kernel⟩
theorem group5883 : good archive 5883 24 := good_scan 5883 hs5883 proof5883.down
def hs5907 : List ℕ := [503, 7, 10942827, 6, 59, 15383, 7, 23, 6, 7, 58, 11, 0, 1, 15, 15, 7, 7, 35, 6, 7, 7, 15, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5907 : PLift (scan archive 5907 hs5907 = true) := ⟨by decide +kernel⟩
theorem group5907 : good archive 5907 24 := good_scan 5907 hs5907 proof5907.down
def hs5931 : List ℕ := [27, 6, 7, 33865787223, 0, 27, 515, 7, 7, 106, 7, 759, 1655, 5927, 296807354, 7, 11, 11, 227, 122, 7, 121479795, 1, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5931 : PLift (scan archive 5931 hs5931 = true) := ⟨by decide +kernel⟩
theorem group5931 : good archive 5931 24 := good_scan 5931 hs5931 proof5931.down
def hs5955 : List ℕ := [7, 14, 7, 12227, 7, 7, 7, 7, 7, 11, 7, 7, 6, 7, 7, 1, 6, 6, 23, 7, 63, 39, 10, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5955 : PLift (scan archive 5955 hs5955 = true) := ⟨by decide +kernel⟩
theorem group5955 : good archive 5955 24 := good_scan 5955 hs5955 proof5955.down
def hs5979 : List ℕ := [14, 255, 27, 7, 82, 1, 6, 205294, 35, 7, 803, 7, 10, 534334, 53426, 26, 15, 7, 59, 567, 7, 14, 7, 35]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof5979 : PLift (scan archive 5979 hs5979 = true) := ⟨by decide +kernel⟩
theorem group5979 : good archive 5979 24 := good_scan 5979 hs5979 proof5979.down
def hs6003 : List ℕ := [11, 14, 0, 7, 38, 11, 34, 7, 15, 7, 303, 26, 483, 15, 275, 15, 7479, 10, 11, 7, 15, 278, 6, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6003 : PLift (scan archive 6003 hs6003 = true) := ⟨by decide +kernel⟩
theorem group6003 : good archive 6003 24 := good_scan 6003 hs6003 proof6003.down
def hs6027 : List ℕ := [6, 1, 7, 4199, 6, 11, 22, 0, 7, 7, 11, 383, 10, 278, 7, 15, 1, 1187, 7, 10959, 6, 7, 119, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6027 : PLift (scan archive 6027 hs6027 = true) := ⟨by decide +kernel⟩
theorem group6027 : good archive 6027 24 := good_scan 6027 hs6027 proof6027.down
def hs6051 : List ℕ := [15, 291663802, 7, 27, 143, 7, 7, 1955, 35, 2876607, 6037166, 6, 975, 38, 27, 14, 7, 99119, 14, 7, 8003, 2342, 26, 159]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6051 : PLift (scan archive 6051 hs6051 = true) := ⟨by decide +kernel⟩
theorem group6051 : good archive 6051 24 := good_scan 6051 hs6051 proof6051.down
def hs6075 : List ℕ := [7, 3695, 35, 95, 122447, 1, 38, 1, 11, 7, 7, 23, 11, 6, 539, 22, 35, 539, 7, 7, 1351779, 7119, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6075 : PLift (scan archive 6075 hs6075 = true) := ⟨by decide +kernel⟩
theorem group6075 : good archive 6075 24 := good_scan 6075 hs6075 proof6075.down
def hs6099 : List ℕ := [14, 7, 14, 7, 23, 7, 7, 29482, 1, 7, 7, 7, 7, 7, 7, 7, 1215, 11, 299, 459, 7, 1, 11, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6099 : PLift (scan archive 6099 hs6099 = true) := ⟨by decide +kernel⟩
theorem group6099 : good archive 6099 24 := good_scan 6099 hs6099 proof6099.down
def hs6123 : List ℕ := [34, 15, 35, 6, 269735, 7, 718, 2065997315, 59, 7, 11, 39, 11, 35, 35, 7, 15, 7, 7, 13742, 23, 7, 11, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6123 : PLift (scan archive 6123 hs6123 = true) := ⟨by decide +kernel⟩
theorem group6123 : good archive 6123 24 := good_scan 6123 hs6123 proof6123.down
def hs6147 : List ℕ := [2614, 38, 7, 52715, 7, 1, 1, 15, 7, 62, 45755, 66374703, 7, 6, 6, 3107, 11, 75, 7, 167, 15, 39, 6, 59]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6147 : PLift (scan archive 6147 hs6147 = true) := ⟨by decide +kernel⟩
theorem group6147 : good archive 6147 24 := good_scan 6147 hs6147 proof6147.down
def hs6171 : List ℕ := [7, 2458, 7, 74, 39, 11847, 7, 395, 94, 0, 7, 7, 23, 63, 7, 7, 22, 7, 34, 27, 159, 7, 7, 27]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6171 : PLift (scan archive 6171 hs6171 = true) := ⟨by decide +kernel⟩
theorem group6171 : good archive 6171 24 := good_scan 6171 hs6171 proof6171.down
def hs6195 : List ℕ := [6, 23, 1007, 15, 59, 215, 75, 25967, 47, 6, 15, 11, 11, 22, 359, 82, 58, 7, 147, 46, 6, 6, 14, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6195 : PLift (scan archive 6195 hs6195 = true) := ⟨by decide +kernel⟩
theorem group6195 : good archive 6195 24 := good_scan 6195 hs6195 proof6195.down
def hs6219 : List ℕ := [179, 6, 15, 14, 10, 7, 7, 1239, 7, 14, 1, 7, 10, 1, 7, 14, 7, 23, 1187, 7, 15, 7, 262, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof6219 : PLift (scan archive 6219 hs6219 = true) := ⟨by decide +kernel⟩
theorem group6219 : good archive 6219 24 := good_scan 6219 hs6219 proof6219.down

end Shards
