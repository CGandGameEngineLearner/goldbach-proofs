import Conjectures.TriangleLogSaving.Oe03.FrontBlock0
import Conjectures.TriangleLogSaving.Oe03.FrontBlock1
import Conjectures.TriangleLogSaving.Oe03.FrontBlock10
import Conjectures.TriangleLogSaving.Oe03.FrontBlock11
import Conjectures.TriangleLogSaving.Oe03.FrontBlock12
import Conjectures.TriangleLogSaving.Oe03.FrontBlock13
import Conjectures.TriangleLogSaving.Oe03.FrontBlock14
import Conjectures.TriangleLogSaving.Oe03.FrontBlock15
import Conjectures.TriangleLogSaving.Oe03.FrontBlock16
import Conjectures.TriangleLogSaving.Oe03.FrontBlock17
import Conjectures.TriangleLogSaving.Oe03.FrontBlock18
import Conjectures.TriangleLogSaving.Oe03.FrontBlock19
import Conjectures.TriangleLogSaving.Oe03.FrontBlock2
import Conjectures.TriangleLogSaving.Oe03.FrontBlock20
import Conjectures.TriangleLogSaving.Oe03.FrontBlock21
import Conjectures.TriangleLogSaving.Oe03.FrontBlock3
import Conjectures.TriangleLogSaving.Oe03.FrontBlock4
import Conjectures.TriangleLogSaving.Oe03.FrontBlock5
import Conjectures.TriangleLogSaving.Oe03.FrontBlock6
import Conjectures.TriangleLogSaving.Oe03.FrontBlock7
import Conjectures.TriangleLogSaving.Oe03.FrontBlock8
import Conjectures.TriangleLogSaving.Oe03.FrontBlock9

namespace O3
open JG13KPrime
set_option maxHeartbeats 6000000 in
theorem line0 (j : ℕ) (lo : 1 ≤ j) (hi : j < 171) : mid 0 j = true := by
  by_cases h0 : j < 19
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line0Part0 j lo h0
  by_cases h1 : j < 52
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line0Part1 j (Nat.le_of_not_gt h0) h1
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line0Part2 j (Nat.le_of_not_gt h1) hi

set_option maxHeartbeats 6000000 in
theorem line1 (j : ℕ) (lo : 2 ≤ j) (hi : j < 171) : mid 1 j = true := by
  by_cases h0 : j < 21
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line1Part0 j lo h0
  by_cases h1 : j < 56
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line1Part1 j (Nat.le_of_not_gt h0) h1
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line1Part2 j (Nat.le_of_not_gt h1) hi

set_option maxHeartbeats 6000000 in
theorem line2 (j : ℕ) (lo : 3 ≤ j) (hi : j < 171) : mid 2 j = true := by
  by_cases h0 : j < 23
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line2Part0 j lo h0
  by_cases h1 : j < 61
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line2Part1 j (Nat.le_of_not_gt h0) h1
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line2Part2 j (Nat.le_of_not_gt h1) hi

set_option maxHeartbeats 6000000 in
theorem line3 (j : ℕ) (lo : 4 ≤ j) (hi : j < 171) : mid 3 j = true := by
  by_cases h0 : j < 24
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line3Part0 j lo h0
  by_cases h1 : j < 64
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line3Part1 j (Nat.le_of_not_gt h0) h1
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line3Part2 j (Nat.le_of_not_gt h1) hi

set_option maxHeartbeats 6000000 in
theorem line4 (j : ℕ) (lo : 5 ≤ j) (hi : j < 171) : mid 4 j = true := by
  by_cases h0 : j < 26
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line4Part0 j lo h0
  by_cases h1 : j < 70
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line4Part1 j (Nat.le_of_not_gt h0) h1
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line4Part2 j (Nat.le_of_not_gt h1) hi

set_option maxHeartbeats 6000000 in
theorem line5 (j : ℕ) (lo : 6 ≤ j) (hi : j < 171) : mid 5 j = true := by
  by_cases h0 : j < 27
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line5Part0 j lo h0
  by_cases h1 : j < 73
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line5Part1 j (Nat.le_of_not_gt h0) h1
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line5Part2 j (Nat.le_of_not_gt h1) hi

set_option maxHeartbeats 6000000 in
theorem line6 (j : ℕ) (lo : 7 ≤ j) (hi : j < 171) : mid 6 j = true := by
  by_cases h0 : j < 29
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line6Part0 j lo h0
  by_cases h1 : j < 80
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line6Part1 j (Nat.le_of_not_gt h0) h1
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line6Part2 j (Nat.le_of_not_gt h1) hi

set_option maxHeartbeats 6000000 in
theorem line7 (j : ℕ) (lo : 8 ≤ j) (hi : j < 171) : mid 7 j = true := by
  by_cases h0 : j < 31
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line7Part0 j lo h0
  by_cases h1 : j < 88
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line7Part1 j (Nat.le_of_not_gt h0) h1
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line7Part2 j (Nat.le_of_not_gt h1) hi

set_option maxHeartbeats 6000000 in
theorem line8 (j : ℕ) (lo : 9 ≤ j) (hi : j < 171) : mid 8 j = true := by
  by_cases h0 : j < 32
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line8Part0 j lo h0
  by_cases h1 : j < 93
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line8Part1 j (Nat.le_of_not_gt h0) h1
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line8Part2 j (Nat.le_of_not_gt h1) hi

set_option maxHeartbeats 6000000 in
theorem line9 (j : ℕ) (lo : 10 ≤ j) (hi : j < 171) : mid 9 j = true := by
  by_cases h0 : j < 34
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line9Part0 j lo h0
  by_cases h1 : j < 104
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line9Part1 j (Nat.le_of_not_gt h0) h1
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line9Part2 j (Nat.le_of_not_gt h1) hi

set_option maxHeartbeats 6000000 in
theorem line10 (j : ℕ) (lo : 11 ≤ j) (hi : j < 171) : mid 10 j = true := by
  by_cases h0 : j < 36
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line10Part0 j lo h0
  by_cases h1 : j < 119
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line10Part1 j (Nat.le_of_not_gt h0) h1
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line10Part2 j (Nat.le_of_not_gt h1) hi

set_option maxHeartbeats 6000000 in
theorem line11 (j : ℕ) (lo : 12 ≤ j) (hi : j < 171) : mid 11 j = true := by
  by_cases h0 : j < 38
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line11Part0 j lo h0
  by_cases h1 : j < 146
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line11Part1 j (Nat.le_of_not_gt h0) h1
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line11Part2 j (Nat.le_of_not_gt h1) hi

set_option maxHeartbeats 6000000 in
theorem line12 (j : ℕ) (lo : 13 ≤ j) (hi : j < 171) : mid 12 j = true := by
  by_cases h0 : j < 40
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line12Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line12Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem line13 (j : ℕ) (lo : 14 ≤ j) (hi : j < 171) : mid 13 j = true := by
  by_cases h0 : j < 41
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line13Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line13Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem line14 (j : ℕ) (lo : 15 ≤ j) (hi : j < 171) : mid 14 j = true := by
  by_cases h0 : j < 43
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line14Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line14Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem line15 (j : ℕ) (lo : 16 ≤ j) (hi : j < 171) : mid 15 j = true := by
  by_cases h0 : j < 45
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line15Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line15Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem line16 (j : ℕ) (lo : 17 ≤ j) (hi : j < 171) : mid 16 j = true := by
  by_cases h0 : j < 47
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line16Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line16Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem line17 (j : ℕ) (lo : 18 ≤ j) (hi : j < 171) : mid 17 j = true := by
  by_cases h0 : j < 50
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line17Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line17Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem line18 (j : ℕ) (lo : 19 ≤ j) (hi : j < 171) : mid 18 j = true := by
  by_cases h0 : j < 52
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line18Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line18Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem line19 (j : ℕ) (lo : 20 ≤ j) (hi : j < 171) : mid 19 j = true := by
  by_cases h0 : j < 54
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line19Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line19Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem line20 (j : ℕ) (lo : 21 ≤ j) (hi : j < 171) : mid 20 j = true := by
  by_cases h0 : j < 56
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line20Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line20Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem line21 (j : ℕ) (lo : 22 ≤ j) (hi : j < 171) : mid 21 j = true := by
  by_cases h0 : j < 59
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line21Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line21Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem line22 (j : ℕ) (lo : 23 ≤ j) (hi : j < 171) : mid 22 j = true := by
  by_cases h0 : j < 61
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line22Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line22Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem line23 (j : ℕ) (lo : 24 ≤ j) (hi : j < 171) : mid 23 j = true := by
  by_cases h0 : j < 64
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line23Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line23Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem line24 (j : ℕ) (lo : 25 ≤ j) (hi : j < 171) : mid 24 j = true := by
  by_cases h0 : j < 67
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line24Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line24Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem line25 (j : ℕ) (lo : 26 ≤ j) (hi : j < 171) : mid 25 j = true := by
  by_cases h0 : j < 70
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line25Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line25Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem line26 (j : ℕ) (lo : 27 ≤ j) (hi : j < 171) : mid 26 j = true := by
  by_cases h0 : j < 73
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line26Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line26Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem line27 (j : ℕ) (lo : 28 ≤ j) (hi : j < 171) : mid 27 j = true := by
  by_cases h0 : j < 76
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line27Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line27Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem line28 (j : ℕ) (lo : 29 ≤ j) (hi : j < 171) : mid 28 j = true := by
  by_cases h0 : j < 80
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line28Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line28Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem line29 (j : ℕ) (lo : 30 ≤ j) (hi : j < 171) : mid 29 j = true := by
  by_cases h0 : j < 84
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line29Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line29Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem line30 (j : ℕ) (lo : 31 ≤ j) (hi : j < 171) : mid 30 j = true := by
  by_cases h0 : j < 88
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line30Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line30Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem line31 (j : ℕ) (lo : 32 ≤ j) (hi : j < 171) : mid 31 j = true := by
  by_cases h0 : j < 93
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line31Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line31Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem line32 (j : ℕ) (lo : 33 ≤ j) (hi : j < 171) : mid 32 j = true := by
  by_cases h0 : j < 98
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line32Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line32Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem line33 (j : ℕ) (lo : 34 ≤ j) (hi : j < 171) : mid 33 j = true := by
  by_cases h0 : j < 104
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line33Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line33Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem line34 (j : ℕ) (lo : 35 ≤ j) (hi : j < 171) : mid 34 j = true := by
  by_cases h0 : j < 111
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line34Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line34Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem line35 (j : ℕ) (lo : 36 ≤ j) (hi : j < 171) : mid 35 j = true := by
  by_cases h0 : j < 119
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line35Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line35Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem line36 (j : ℕ) (lo : 37 ≤ j) (hi : j < 171) : mid 36 j = true := by
  by_cases h0 : j < 130
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line36Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line36Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem line37 (j : ℕ) (lo : 38 ≤ j) (hi : j < 171) : mid 37 j = true := by
  by_cases h0 : j < 146
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp line37Part0 j lo h0
  exact (rangeSliceAll_eq_true_iff _ _ _).mp line37Part1 j (Nat.le_of_not_gt h0) hi

set_option maxHeartbeats 6000000 in
theorem lines (j : ℕ) (lo : 38 ≤ j) (hi : j < 170) : front j = true := by
  by_cases h0 : j < 39
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart0 j lo h0
  by_cases h1 : j < 40
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart1 j (Nat.le_of_not_gt h0) h1
  by_cases h2 : j < 41
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart2 j (Nat.le_of_not_gt h1) h2
  by_cases h3 : j < 42
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart3 j (Nat.le_of_not_gt h2) h3
  by_cases h4 : j < 43
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart4 j (Nat.le_of_not_gt h3) h4
  by_cases h5 : j < 44
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart5 j (Nat.le_of_not_gt h4) h5
  by_cases h6 : j < 45
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart6 j (Nat.le_of_not_gt h5) h6
  by_cases h7 : j < 46
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart7 j (Nat.le_of_not_gt h6) h7
  by_cases h8 : j < 47
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart8 j (Nat.le_of_not_gt h7) h8
  by_cases h9 : j < 48
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart9 j (Nat.le_of_not_gt h8) h9
  by_cases h10 : j < 49
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart10 j (Nat.le_of_not_gt h9) h10
  by_cases h11 : j < 50
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart11 j (Nat.le_of_not_gt h10) h11
  by_cases h12 : j < 51
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart12 j (Nat.le_of_not_gt h11) h12
  by_cases h13 : j < 52
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart13 j (Nat.le_of_not_gt h12) h13
  by_cases h14 : j < 53
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart14 j (Nat.le_of_not_gt h13) h14
  by_cases h15 : j < 54
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart15 j (Nat.le_of_not_gt h14) h15
  by_cases h16 : j < 55
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart16 j (Nat.le_of_not_gt h15) h16
  by_cases h17 : j < 56
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart17 j (Nat.le_of_not_gt h16) h17
  by_cases h18 : j < 57
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart18 j (Nat.le_of_not_gt h17) h18
  by_cases h19 : j < 58
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart19 j (Nat.le_of_not_gt h18) h19
  by_cases h20 : j < 59
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart20 j (Nat.le_of_not_gt h19) h20
  by_cases h21 : j < 60
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart21 j (Nat.le_of_not_gt h20) h21
  by_cases h22 : j < 61
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart22 j (Nat.le_of_not_gt h21) h22
  by_cases h23 : j < 62
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart23 j (Nat.le_of_not_gt h22) h23
  by_cases h24 : j < 64
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart24 j (Nat.le_of_not_gt h23) h24
  by_cases h25 : j < 66
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart25 j (Nat.le_of_not_gt h24) h25
  by_cases h26 : j < 68
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart26 j (Nat.le_of_not_gt h25) h26
  by_cases h27 : j < 70
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart27 j (Nat.le_of_not_gt h26) h27
  by_cases h28 : j < 72
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart28 j (Nat.le_of_not_gt h27) h28
  by_cases h29 : j < 74
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart29 j (Nat.le_of_not_gt h28) h29
  by_cases h30 : j < 76
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart30 j (Nat.le_of_not_gt h29) h30
  by_cases h31 : j < 79
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart31 j (Nat.le_of_not_gt h30) h31
  by_cases h32 : j < 82
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart32 j (Nat.le_of_not_gt h31) h32
  by_cases h33 : j < 85
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart33 j (Nat.le_of_not_gt h32) h33
  by_cases h34 : j < 89
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart34 j (Nat.le_of_not_gt h33) h34
  by_cases h35 : j < 93
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart35 j (Nat.le_of_not_gt h34) h35
  by_cases h36 : j < 98
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart36 j (Nat.le_of_not_gt h35) h36
  by_cases h37 : j < 104
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart37 j (Nat.le_of_not_gt h36) h37
  by_cases h38 : j < 112
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart38 j (Nat.le_of_not_gt h37) h38
  by_cases h39 : j < 125
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart39 j (Nat.le_of_not_gt h38) h39
  exact (rangeSliceAll_eq_true_iff _ _ _).mp linesPart40 j (Nat.le_of_not_gt h39) hi

set_option maxHeartbeats 24000000 in
theorem mid_ok (i j : ℕ) (hi : i < j) (hj : j < 171) : mid i j = true := by
  by_cases h0 : i = 0
  · subst i; exact line0 j hi hj
  by_cases h1 : i = 1
  · subst i; exact line1 j hi hj
  by_cases h2 : i = 2
  · subst i; exact line2 j hi hj
  by_cases h3 : i = 3
  · subst i; exact line3 j hi hj
  by_cases h4 : i = 4
  · subst i; exact line4 j hi hj
  by_cases h5 : i = 5
  · subst i; exact line5 j hi hj
  by_cases h6 : i = 6
  · subst i; exact line6 j hi hj
  by_cases h7 : i = 7
  · subst i; exact line7 j hi hj
  by_cases h8 : i = 8
  · subst i; exact line8 j hi hj
  by_cases h9 : i = 9
  · subst i; exact line9 j hi hj
  by_cases h10 : i = 10
  · subst i; exact line10 j hi hj
  by_cases h11 : i = 11
  · subst i; exact line11 j hi hj
  by_cases h12 : i = 12
  · subst i; exact line12 j hi hj
  by_cases h13 : i = 13
  · subst i; exact line13 j hi hj
  by_cases h14 : i = 14
  · subst i; exact line14 j hi hj
  by_cases h15 : i = 15
  · subst i; exact line15 j hi hj
  by_cases h16 : i = 16
  · subst i; exact line16 j hi hj
  by_cases h17 : i = 17
  · subst i; exact line17 j hi hj
  by_cases h18 : i = 18
  · subst i; exact line18 j hi hj
  by_cases h19 : i = 19
  · subst i; exact line19 j hi hj
  by_cases h20 : i = 20
  · subst i; exact line20 j hi hj
  by_cases h21 : i = 21
  · subst i; exact line21 j hi hj
  by_cases h22 : i = 22
  · subst i; exact line22 j hi hj
  by_cases h23 : i = 23
  · subst i; exact line23 j hi hj
  by_cases h24 : i = 24
  · subst i; exact line24 j hi hj
  by_cases h25 : i = 25
  · subst i; exact line25 j hi hj
  by_cases h26 : i = 26
  · subst i; exact line26 j hi hj
  by_cases h27 : i = 27
  · subst i; exact line27 j hi hj
  by_cases h28 : i = 28
  · subst i; exact line28 j hi hj
  by_cases h29 : i = 29
  · subst i; exact line29 j hi hj
  by_cases h30 : i = 30
  · subst i; exact line30 j hi hj
  by_cases h31 : i = 31
  · subst i; exact line31 j hi hj
  by_cases h32 : i = 32
  · subst i; exact line32 j hi hj
  by_cases h33 : i = 33
  · subst i; exact line33 j hi hj
  by_cases h34 : i = 34
  · subst i; exact line34 j hi hj
  by_cases h35 : i = 35
  · subst i; exact line35 j hi hj
  by_cases h36 : i = 36
  · subst i; exact line36 j hi hj
  by_cases h37 : i = 37
  · subst i; exact line37 j hi hj
  have h := lines i (by omega) (by omega)
  unfold front at h
  exact (rangeSliceAll_eq_true_iff _ _ _).mp h j (by omega) (by omega)
end O3
