import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Archive

/-
Adapted from Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE. Adapted to the Goldbach Proofs statement
and split into modules with separate numerical checks.
-/

namespace Shards
def hs1563 : List ℕ := [1100429678, 278, 779, 87, 6, 63, 15, 6, 142, 10, 30467, 7, 1, 10, 23, 1, 6, 35, 142, 39, 275, 27, 118, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1563 : PLift (scan archive 1563 hs1563 = true) := ⟨by decide +kernel⟩
theorem group1563 : good archive 1563 24 := good_scan 1563 hs1563 proof1563.down
def hs1587 : List ℕ := [7, 24902, 23, 7, 7, 23, 6, 75, 2327, 86, 194, 11, 38, 14, 7, 22, 11, 11, 6, 11, 11, 94, 7, 3398]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1587 : PLift (scan archive 1587 hs1587 = true) := ⟨by decide +kernel⟩
theorem group1587 : good archive 1587 24 := good_scan 1587 hs1587 proof1587.down
def hs1611 : List ℕ := [10, 38, 6, 14, 87, 1, 10, 35, 27, 7, 62, 7, 2800186, 255, 11, 194, 10, 11, 39, 14, 262, 1, 47, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1611 : PLift (scan archive 1611 hs1611 = true) := ⟨by decide +kernel⟩
theorem group1611 : good archive 1611 24 := good_scan 1611 hs1611 proof1611.down
def hs1635 : List ℕ := [6, 553258, 39, 3386, 23, 1115, 9035, 123, 39, 194, 10, 7, 158, 7, 586, 6, 14, 32206, 0, 7, 7275, 27, 6, 23]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1635 : PLift (scan archive 1635 hs1635 = true) := ⟨by decide +kernel⟩
theorem group1635 : good archive 1635 24 := good_scan 1635 hs1635 proof1635.down
def hs1659 : List ℕ := [34, 22, 10, 1, 206, 7, 22, 446, 10, 14, 6, 1, 11, 22, 15, 75, 7, 11, 1718, 6, 7, 11, 10, 22]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1659 : PLift (scan archive 1659 hs1659 = true) := ⟨by decide +kernel⟩
theorem group1659 : good archive 1659 24 := good_scan 1659 hs1659 proof1659.down
def hs1683 : List ℕ := [3465241679, 10, 22, 6, 6, 10, 7, 15, 7, 795, 6, 7, 1, 10, 383, 23, 59, 46, 7, 27, 59, 35, 14, 10]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1683 : PLift (scan archive 1683 hs1683 = true) := ⟨by decide +kernel⟩
theorem group1683 : good archive 1683 24 := good_scan 1683 hs1683 proof1683.down
def hs1707 : List ℕ := [1139, 7, 107, 108167, 14, 2602, 38, 6, 7, 7, 10, 772342443151858, 7, 142, 7, 10, 11, 59, 1, 6, 3086339, 454, 6, 14]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1707 : PLift (scan archive 1707 hs1707 = true) := ⟨by decide +kernel⟩
theorem group1707 : good archive 1707 24 := good_scan 1707 hs1707 proof1707.down
def hs1731 : List ℕ := [7, 7, 6, 47, 7, 7, 7, 119, 47, 7, 7, 6, 15, 1955, 7478, 11, 1, 7, 7, 1, 7, 142, 15, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1731 : PLift (scan archive 1731 hs1731 = true) := ⟨by decide +kernel⟩
theorem group1731 : good archive 1731 24 := good_scan 1731 hs1731 proof1731.down
def hs1755 : List ℕ := [10, 7, 7, 7, 7, 1, 7, 11, 38, 142, 7, 35, 7, 74, 0, 1, 46, 1, 47, 13274, 6, 0, 41962, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1755 : PLift (scan archive 1755 hs1755 = true) := ⟨by decide +kernel⟩
theorem group1755 : good archive 1755 24 := good_scan 1755 hs1755 proof1755.down
def hs1779 : List ℕ := [6, 10, 38, 6, 39, 7, 11, 7, 14, 11, 7, 11, 27, 22, 7, 7, 10, 595031747, 6, 6, 7, 638867, 295235, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1779 : PLift (scan archive 1779 hs1779 = true) := ⟨by decide +kernel⟩
theorem group1779 : good archive 1779 24 := good_scan 1779 hs1779 proof1779.down
def hs1803 : List ℕ := [6, 6, 7, 6, 34, 1, 7, 7, 11, 15, 15, 39, 146, 6, 11, 147, 6, 8027, 194, 27, 6, 6, 22, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1803 : PLift (scan archive 1803 hs1803 = true) := ⟨by decide +kernel⟩
theorem group1803 : good archive 1803 24 := good_scan 1803 hs1803 proof1803.down
def hs1827 : List ℕ := [22, 6, 7, 27, 74, 1439, 0, 2607, 7, 315, 59, 2587899, 14, 146, 6, 8199, 1, 15, 10, 6, 167, 6, 6, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1827 : PLift (scan archive 1827 hs1827 = true) := ⟨by decide +kernel⟩
theorem group1827 : good archive 1827 24 := good_scan 1827 hs1827 proof1827.down
def hs1851 : List ℕ := [59, 7, 15, 6, 447, 4, 7, 7, 11, 638867, 7, 7, 146, 6, 14, 10, 1642, 15, 15, 7, 23, 27, 7, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1851 : PLift (scan archive 1851 hs1851 = true) := ⟨by decide +kernel⟩
theorem group1851 : good archive 1851 24 := good_scan 1851 hs1851 proof1851.down
def hs1875 : List ℕ := [1, 11, 1859, 22, 39, 35, 82, 10, 26, 1, 3281896499, 7, 935, 7, 158, 527067, 6, 46, 7, 6, 6, 7, 194, 22]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1875 : PLift (scan archive 1875 hs1875 = true) := ⟨by decide +kernel⟩
theorem group1875 : good archive 1875 24 := good_scan 1875 hs1875 proof1875.down
def hs1899 : List ℕ := [7, 122, 6, 75, 455, 94, 7, 1726, 6, 0, 23, 74, 7, 6, 15, 998, 27359, 1007, 94, 1515, 7, 842, 11, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1899 : PLift (scan archive 1899 hs1899 = true) := ⟨by decide +kernel⟩
theorem group1899 : good archive 1899 24 := good_scan 1899 hs1899 proof1899.down
def hs1923 : List ℕ := [6, 6, 2343, 159, 7, 6, 11, 842, 106, 27, 23, 7, 6, 11, 14, 0, 78227, 7, 298, 62, 27, 7, 82, 0]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1923 : PLift (scan archive 1923 hs1923 = true) := ⟨by decide +kernel⟩
theorem group1923 : good archive 1923 24 := good_scan 1923 hs1923 proof1923.down
def hs1947 : List ℕ := [23, 15, 167, 38, 11, 2192726, 6, 7, 7275, 6, 9664546, 1, 1306, 142, 2273734487, 10, 7, 14, 41255, 1, 7, 6, 1, 23]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1947 : PLift (scan archive 1947 hs1947 = true) := ⟨by decide +kernel⟩
theorem group1947 : good archive 1947 24 := good_scan 1947 hs1947 proof1947.down
def hs1971 : List ℕ := [7, 59, 10, 39, 86, 767, 6, 383, 107, 82, 6, 82, 46, 7, 7, 6, 62, 11, 15, 35, 8796434, 7, 7, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1971 : PLift (scan archive 1971 hs1971 = true) := ⟨by decide +kernel⟩
theorem group1971 : good archive 1971 24 := good_scan 1971 hs1971 proof1971.down
def hs1995 : List ℕ := [23, 6, 7586, 982, 1502, 6, 14, 244951298, 7, 6, 26, 15, 382, 48274, 35, 1, 27, 6, 14, 134, 6, 14, 38, 39]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof1995 : PLift (scan archive 1995 hs1995 = true) := ⟨by decide +kernel⟩
theorem group1995 : good archive 1995 24 := good_scan 1995 hs1995 proof1995.down
def hs2019 : List ℕ := [14, 26, 7, 1, 14, 7, 1007, 2446, 22, 94, 26, 6, 6, 6, 0, 0, 422, 7, 1294, 62, 1, 75, 7, 626]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2019 : PLift (scan archive 2019 hs2019 = true) := ⟨by decide +kernel⟩
theorem group2019 : good archive 2019 24 := good_scan 2019 hs2019 proof2019.down
def hs2043 : List ℕ := [14, 122, 7, 7, 14, 7, 10, 142, 7, 83, 6, 1707, 22, 7, 1810827, 29006, 7, 6, 11, 11, 1, 1, 622, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2043 : PLift (scan archive 2043 hs2043 = true) := ⟨by decide +kernel⟩
theorem group2043 : good archive 2043 24 := good_scan 2043 hs2043 proof2043.down
def hs2067 : List ℕ := [6, 58, 7, 30467, 6, 4721381138798615, 23378, 35, 34, 5007, 7, 86, 4078, 7, 7, 74, 15, 2762, 39, 721539, 7, 6, 1139, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2067 : PLift (scan archive 2067 hs2067 = true) := ⟨by decide +kernel⟩
theorem group2067 : good archive 2067 24 := good_scan 2067 hs2067 proof2067.down
def hs2091 : List ℕ := [6814, 6, 6, 86, 15, 1, 7, 2836047, 42326, 39, 803568995, 1864415, 7, 587, 23, 7, 6, 6, 14, 10, 94187, 3862, 6, 512783]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2091 : PLift (scan archive 2091 hs2091 = true) := ⟨by decide +kernel⟩
theorem group2091 : good archive 2091 24 := good_scan 2091 hs2091 proof2091.down
def hs2115 : List ℕ := [422, 159, 15, 7, 15207818, 207454034, 11, 6, 15, 41576026, 27, 7, 0, 6, 6, 7, 26, 6, 178, 10, 147, 27, 1283, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2115 : PLift (scan archive 2115 hs2115 = true) := ⟨by decide +kernel⟩
theorem group2115 : good archive 2115 24 := good_scan 2115 hs2115 proof2115.down
def hs2139 : List ℕ := [6, 11, 7, 6, 83, 7, 15, 10, 6, 6, 6, 6, 75, 6, 6, 15, 27, 1175, 0, 1068946, 1164145789004578, 1, 731200475, 2903]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2139 : PLift (scan archive 2139 hs2139 = true) := ⟨by decide +kernel⟩
theorem group2139 : good archive 2139 24 := good_scan 2139 hs2139 proof2139.down
def hs2163 : List ℕ := [23, 0, 22, 23, 7, 23, 6, 6, 6, 95, 7, 14, 2327, 147, 15, 27, 23, 3759, 18591598, 194, 24503, 0, 581423422, 819]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2163 : PLift (scan archive 2163 hs2163 = true) := ⟨by decide +kernel⟩
theorem group2163 : good archive 2163 24 := good_scan 2163 hs2163 proof2163.down
def hs2187 : List ℕ := [0, 95, 62, 27359, 6, 42626, 7, 11, 7, 1762, 459, 6, 159, 195, 7, 14, 7, 7, 60267, 1, 6, 7, 119, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2187 : PLift (scan archive 2187 hs2187 = true) := ⟨by decide +kernel⟩
theorem group2187 : good archive 2187 24 := good_scan 2187 hs2187 proof2187.down
def hs2211 : List ℕ := [7, 2013502, 6, 7, 6, 143, 11, 14, 7, 7, 6, 7, 22, 7, 23, 6, 7, 7, 3219, 194, 7, 84926, 207454034, 10703]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2211 : PLift (scan archive 2211 hs2211 = true) := ⟨by decide +kernel⟩
theorem group2211 : good archive 2211 24 := good_scan 2211 hs2211 proof2211.down
def hs2235 : List ℕ := [4, 38, 27, 0, 82, 0, 7, 383, 75, 22, 11, 7, 6, 35, 11, 4585739, 47, 6, 14, 86, 15, 1, 1502, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2235 : PLift (scan archive 2235 hs2235 = true) := ⟨by decide +kernel⟩
theorem group2235 : good archive 2235 24 := good_scan 2235 hs2235 proof2235.down
def hs2259 : List ℕ := [7, 6, 6, 23, 7, 14, 11, 7, 10, 515, 6, 23, 6, 107, 6, 898, 22, 10, 7, 62, 11, 58, 3098, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2259 : PLift (scan archive 2259 hs2259 = true) := ⟨by decide +kernel⟩
theorem group2259 : good archive 2259 24 := good_scan 2259 hs2259 proof2259.down
def hs2283 : List ℕ := [46, 11, 23, 6, 263, 7, 7, 167, 7, 437798614882, 0, 399, 22, 107204067, 7, 14, 14, 7, 14, 7, 635, 6, 10, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2283 : PLift (scan archive 2283 hs2283 = true) := ⟨by decide +kernel⟩
theorem group2283 : good archive 2283 24 := good_scan 2283 hs2283 proof2283.down
def hs2307 : List ℕ := [143, 7, 159, 15, 39, 7, 38, 7, 0, 38, 6459, 7, 1, 62, 39, 17846, 122, 47, 4865087, 7, 7, 22, 7, 47]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2307 : PLift (scan archive 2307 hs2307 = true) := ⟨by decide +kernel⟩
theorem group2307 : good archive 2307 24 := good_scan 2307 hs2307 proof2307.down
def hs2331 : List ℕ := [58, 27, 27, 6, 6, 35, 15, 38, 23, 38, 11, 347, 75, 0, 122, 7, 6, 7, 47986, 59, 2595, 147, 1419, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2331 : PLift (scan archive 2331 hs2331 = true) := ⟨by decide +kernel⟩
theorem group2331 : good archive 2331 24 := good_scan 2331 hs2331 proof2331.down
def hs2355 : List ℕ := [779, 58, 10, 7, 6, 190858, 0, 34, 10, 346, 580054, 7, 7, 7, 11, 7, 1, 6, 7, 7, 1, 6, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2355 : PLift (scan archive 2355 hs2355 = true) := ⟨by decide +kernel⟩
theorem group2355 : good archive 2355 24 := good_scan 2355 hs2355 proof2355.down
def hs2379 : List ℕ := [7, 1, 8240006, 0, 11, 6, 779, 6, 7, 1810827, 6, 2038, 27, 23, 10, 7, 5135758, 146, 15, 7, 7, 422, 424342287, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2379 : PLift (scan archive 2379 hs2379 = true) := ⟨by decide +kernel⟩
theorem group2379 : good archive 2379 24 := good_scan 2379 hs2379 proof2379.down
def hs2403 : List ℕ := [7, 7, 75, 1, 63, 6, 38, 35, 123, 6, 178, 6, 554, 7, 3779, 15, 275, 59, 27, 6, 6, 11735, 35, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2403 : PLift (scan archive 2403 hs2403 = true) := ⟨by decide +kernel⟩
theorem group2403 : good archive 2403 24 := good_scan 2403 hs2403 proof2403.down
def hs2427 : List ℕ := [15, 6, 22, 454, 6, 7, 11, 35, 58, 914678, 190858, 22, 0, 35, 26, 47, 7, 23, 22, 9459, 227, 7, 1, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2427 : PLift (scan archive 2427 hs2427 = true) := ⟨by decide +kernel⟩
theorem group2427 : good archive 2427 24 := good_scan 2427 hs2427 proof2427.down
def hs2451 : List ℕ := [95, 7, 14, 15, 7, 64185434, 39, 7, 1, 7, 7, 23, 6, 1502, 6814, 23, 106, 6, 7, 359, 7, 10, 14, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2451 : PLift (scan archive 2451 hs2451 = true) := ⟨by decide +kernel⟩
theorem group2451 : good archive 2451 24 := good_scan 2451 hs2451 proof2451.down
def hs2475 : List ℕ := [23, 26, 6, 47, 6, 278, 14, 7, 15, 5415, 10, 7674998, 11, 7, 7, 58, 26, 302, 15, 7, 39, 23, 2075787, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2475 : PLift (scan archive 2475 hs2475 = true) := ⟨by decide +kernel⟩
theorem group2475 : good archive 2475 24 := good_scan 2475 hs2475 proof2475.down
def hs2499 : List ℕ := [46, 107204067, 7779, 6, 1916975, 6, 15, 6, 0, 38, 10, 7, 39, 27, 26, 778, 7, 15, 23, 22, 11, 14, 15, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2499 : PLift (scan archive 2499 hs2499 = true) := ⟨by decide +kernel⟩
theorem group2499 : good archive 2499 24 := good_scan 2499 hs2499 proof2499.down
def hs2523 : List ℕ := [190858, 15, 866, 7, 7, 195, 7, 14, 7, 1, 10, 10, 30986, 5330998, 94, 23, 7, 998, 7, 10, 6, 482, 262, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2523 : PLift (scan archive 2523 hs2523 = true) := ⟨by decide +kernel⟩
theorem group2523 : good archive 2523 24 := good_scan 2523 hs2523 proof2523.down
def hs2547 : List ℕ := [15, 10, 83, 35, 34, 7, 27, 6, 7, 11, 6, 11603, 915, 6, 7, 34, 275, 1334135782763, 15, 695, 7, 12347, 6, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2547 : PLift (scan archive 2547 hs2547 = true) := ⟨by decide +kernel⟩
theorem group2547 : good archive 2547 24 := good_scan 2547 hs2547 proof2547.down
def hs2571 : List ℕ := [122, 7, 2566, 6, 26518755, 1, 35, 6, 7, 14, 7, 6, 11, 6, 6, 7, 0, 7, 11, 7, 1, 32507, 1, 26]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2571 : PLift (scan archive 2571 hs2571 = true) := ⟨by decide +kernel⟩
theorem group2571 : good archive 2571 24 := good_scan 2571 hs2571 proof2571.down
def hs2595 : List ℕ := [47, 1438, 818, 7, 4619, 27, 15, 7, 1, 11, 7, 7, 538, 47, 0, 1859, 6, 345083, 7, 117814, 58, 11, 46, 10]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2595 : PLift (scan archive 2595 hs2595 = true) := ⟨by decide +kernel⟩
theorem group2595 : good archive 2595 24 := good_scan 2595 hs2595 proof2595.down
def hs2619 : List ℕ := [6, 7, 123, 1788876912623, 1810827, 7, 6, 6, 7, 195, 11, 7, 0, 458, 7, 359, 6, 26, 6, 34, 0, 10, 23, 14]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2619 : PLift (scan archive 2619 hs2619 = true) := ⟨by decide +kernel⟩
theorem group2619 : good archive 2619 24 := good_scan 2619 hs2619 proof2619.down
def hs2643 : List ℕ := [22, 7, 14, 34, 7, 59, 14, 7, 7, 934, 254, 9599, 7, 26, 7, 195, 159, 11, 1, 818, 1233047, 14, 47, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2643 : PLift (scan archive 2643 hs2643 = true) := ⟨by decide +kernel⟩
theorem group2643 : good archive 2643 24 := good_scan 2643 hs2643 proof2643.down
def hs2667 : List ℕ := [278, 1810827, 29794, 39, 27, 6, 75, 32206, 11, 6, 11, 0, 1, 46, 7, 7, 7, 23, 14, 7, 7, 7, 58, 39]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2667 : PLift (scan archive 2667 hs2667 = true) := ⟨by decide +kernel⟩
theorem group2667 : good archive 2667 24 := good_scan 2667 hs2667 proof2667.down
def hs2691 : List ℕ := [7, 27, 27, 7, 10, 0, 7, 135, 14, 34, 27, 7, 31287, 7, 23, 195, 15, 359, 14, 11, 55803, 7, 14, 1]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2691 : PLift (scan archive 2691 hs2691 = true) := ⟨by decide +kernel⟩
theorem group2691 : good archive 2691 24 := good_scan 2691 hs2691 proof2691.down
def hs2715 : List ℕ := [46, 6, 7, 998, 47, 7, 14319, 6, 10, 20059342, 6, 27, 23, 11, 179, 3386, 6, 10, 14, 7, 6, 23, 6, 14]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2715 : PLift (scan archive 2715 hs2715 = true) := ⟨by decide +kernel⟩
theorem group2715 : good archive 2715 24 := good_scan 2715 hs2715 proof2715.down
def hs2739 : List ℕ := [7, 6, 6, 7, 38, 10, 10, 1234341335, 7, 22350555, 62, 218, 1, 0, 1523, 22, 22, 130787, 7, 0, 6, 7275, 6, 11]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2739 : PLift (scan archive 2739 hs2739 = true) := ⟨by decide +kernel⟩
theorem group2739 : good archive 2739 24 := good_scan 2739 hs2739 proof2739.down
def hs2763 : List ℕ := [298, 7, 7, 1875, 11, 7, 1, 7, 14, 9662, 7, 47, 10, 10, 11, 27, 10, 6, 2554228619, 23, 15, 23, 25966, 23]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2763 : PLift (scan archive 2763 hs2763 = true) := ⟨by decide +kernel⟩
theorem group2763 : good archive 2763 24 := good_scan 2763 hs2763 proof2763.down
def hs2787 : List ℕ := [10, 7, 7, 7, 38, 75, 58, 23, 10215, 15, 15, 11, 7, 1139, 95, 34761737619, 4918, 106, 1139, 7, 7, 82, 10, 39]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2787 : PLift (scan archive 2787 hs2787 = true) := ⟨by decide +kernel⟩
theorem group2787 : good archive 2787 24 := good_scan 2787 hs2787 proof2787.down
def hs2811 : List ℕ := [35, 6, 6, 10, 6, 11, 10, 35, 35, 3465241679, 11, 1334135782763, 27, 7, 22, 15, 6, 7, 0, 3087, 118, 458, 10, 0]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2811 : PLift (scan archive 2811 hs2811 = true) := ⟨by decide +kernel⟩
theorem group2811 : good archive 2811 24 := good_scan 2811 hs2811 proof2811.down
def hs2835 : List ℕ := [8027, 7, 159, 1042, 7, 7, 38, 14, 83, 11, 28862, 7, 7, 35, 6, 22, 10, 759, 23, 2406387, 11, 7, 11, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2835 : PLift (scan archive 2835 hs2835 = true) := ⟨by decide +kernel⟩
theorem group2835 : good archive 2835 24 := good_scan 2835 hs2835 proof2835.down
def hs2859 : List ℕ := [2043, 107, 34, 1973184586, 27, 11, 6, 7, 1, 7, 22, 11, 15, 467, 7, 11, 10, 7, 2157905242, 14, 87, 1466, 279, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2859 : PLift (scan archive 2859 hs2859 = true) := ⟨by decide +kernel⟩
theorem group2859 : good archive 2859 24 := good_scan 2859 hs2859 proof2859.down
def hs2883 : List ℕ := [8872046, 6, 15, 6, 47, 7, 7, 7, 7119, 7, 1306, 14, 147, 145954, 7, 6, 47, 3107, 23, 7, 1650013655, 7, 39, 26]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2883 : PLift (scan archive 2883 hs2883 = true) := ⟨by decide +kernel⟩
theorem group2883 : good archive 2883 24 := good_scan 2883 hs2883 proof2883.down
def hs2907 : List ℕ := [7, 15, 6, 67787, 23, 7, 14, 7, 11, 46, 35, 166, 627, 7, 7, 279, 39, 15, 6, 7, 26, 7, 7, 82]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2907 : PLift (scan archive 2907 hs2907 = true) := ⟨by decide +kernel⟩
theorem group2907 : good archive 2907 24 := good_scan 2907 hs2907 proof2907.down
def hs2931 : List ℕ := [7, 6, 15, 39, 7, 34, 1, 7, 35, 74795962, 15, 7, 466, 299, 1, 1294858176862, 278, 59, 0, 22714264235, 7, 15, 7, 10]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2931 : PLift (scan archive 2931 hs2931 = true) := ⟨by decide +kernel⟩
theorem group2931 : good archive 2931 24 := good_scan 2931 hs2931 proof2931.down
def hs2955 : List ℕ := [11, 7, 147387, 7, 7, 1, 911434, 0, 2427, 159, 7, 1, 74, 7, 10, 10, 11, 6, 7, 14, 278, 6, 7, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2955 : PLift (scan archive 2955 hs2955 = true) := ⟨by decide +kernel⟩
theorem group2955 : good archive 2955 24 := good_scan 2955 hs2955 proof2955.down
def hs2979 : List ℕ := [64803, 482, 75, 11, 27, 14, 22, 2042, 1, 11, 46, 7, 6, 6, 7, 7, 1, 22, 11, 7, 14, 2994675, 23, 7]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof2979 : PLift (scan archive 2979 hs2979 = true) := ⟨by decide +kernel⟩
theorem group2979 : good archive 2979 24 := good_scan 2979 hs2979 proof2979.down
def hs3003 : List ℕ := [6, 6, 2906, 7, 194, 15, 11, 7, 35, 6, 734, 719, 22, 35, 1, 7, 11, 10, 23, 7, 7, 23, 22, 146]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3003 : PLift (scan archive 3003 hs3003 = true) := ⟨by decide +kernel⟩
theorem group3003 : good archive 3003 24 := good_scan 3003 hs3003 proof3003.down
def hs3027 : List ℕ := [15, 23, 46, 14, 10, 6, 7, 7, 1115, 0, 23, 10, 86, 7, 7, 14, 123716966, 75, 6, 7, 7, 6, 11, 15]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3027 : PLift (scan archive 3027 hs3027 = true) := ⟨by decide +kernel⟩
theorem group3027 : good archive 3027 24 := good_scan 3027 hs3027 proof3027.down
def hs3051 : List ℕ := [7, 82, 1, 48143, 3465241679, 6, 386, 1, 11, 22, 14, 7523, 298, 123, 14, 6, 98372458047, 14, 6, 299, 59, 15, 87, 227]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3051 : PLift (scan archive 3051 hs3051 = true) := ⟨by decide +kernel⟩
theorem group3051 : good archive 3051 24 := good_scan 3051 hs3051 proof3051.down
def hs3075 : List ℕ := [1235, 11, 6, 10, 179, 7, 6, 0, 13595619, 15, 10, 7, 6, 1, 35, 6, 35, 15, 87, 14, 2777935214, 7, 2155486, 6]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3075 : PLift (scan archive 3075 hs3075 = true) := ⟨by decide +kernel⟩
theorem group3075 : good archive 3075 24 := good_scan 3075 hs3075 proof3075.down
def hs3099 : List ℕ := [35, 7, 29475, 6, 14, 87, 6, 34, 4988315, 6, 0, 22, 2273734487, 23, 7, 1775, 158, 109155, 6, 123, 7, 47, 15, 45920555]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 60000000 in
def proof3099 : PLift (scan archive 3099 hs3099 = true) := ⟨by decide +kernel⟩
theorem group3099 : good archive 3099 24 := good_scan 3099 hs3099 proof3099.down

end Shards
