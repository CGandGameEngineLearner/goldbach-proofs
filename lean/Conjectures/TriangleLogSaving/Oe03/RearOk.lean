import Conjectures.TriangleLogSaving.Oe03.RearBlock0
import Conjectures.TriangleLogSaving.Oe03.RearBlock1
import Conjectures.TriangleLogSaving.Oe03.RearBlock2
import Conjectures.TriangleLogSaving.Oe03.RearBlock3
import Conjectures.TriangleLogSaving.Oe03.RearBlock4
import Conjectures.TriangleLogSaving.Oe03.RearBlock5
import Conjectures.TriangleLogSaving.Oe03.RearBlock6
import Conjectures.TriangleLogSaving.Oe03.RearBlock7
import Conjectures.TriangleLogSaving.Oe03.RearBlock8
import Conjectures.TriangleLogSaving.Oe03.RearBlock9

namespace O3
open JG13KPrime
set_option maxHeartbeats 6000000 in
theorem rear_ok (j : ℕ) (lo : 3 ≤ j) (hi : j < 173) : rear j = true := by
  by_cases h0 : j < 4
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart0 j lo h0
  by_cases h1 : j < 5
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart1 j (Nat.le_of_not_gt h0) h1
  by_cases h2 : j < 6
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart2 j (Nat.le_of_not_gt h1) h2
  by_cases h3 : j < 7
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart3 j (Nat.le_of_not_gt h2) h3
  by_cases h4 : j < 8
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart4 j (Nat.le_of_not_gt h3) h4
  by_cases h5 : j < 9
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart5 j (Nat.le_of_not_gt h4) h5
  by_cases h6 : j < 10
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart6 j (Nat.le_of_not_gt h5) h6
  by_cases h7 : j < 11
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart7 j (Nat.le_of_not_gt h6) h7
  by_cases h8 : j < 12
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart8 j (Nat.le_of_not_gt h7) h8
  by_cases h9 : j < 13
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart9 j (Nat.le_of_not_gt h8) h9
  by_cases h10 : j < 14
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart10 j (Nat.le_of_not_gt h9) h10
  by_cases h11 : j < 15
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart11 j (Nat.le_of_not_gt h10) h11
  by_cases h12 : j < 16
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart12 j (Nat.le_of_not_gt h11) h12
  by_cases h13 : j < 17
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart13 j (Nat.le_of_not_gt h12) h13
  by_cases h14 : j < 18
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart14 j (Nat.le_of_not_gt h13) h14
  by_cases h15 : j < 19
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart15 j (Nat.le_of_not_gt h14) h15
  by_cases h16 : j < 20
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart16 j (Nat.le_of_not_gt h15) h16
  by_cases h17 : j < 21
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart17 j (Nat.le_of_not_gt h16) h17
  by_cases h18 : j < 22
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart18 j (Nat.le_of_not_gt h17) h18
  by_cases h19 : j < 23
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart19 j (Nat.le_of_not_gt h18) h19
  by_cases h20 : j < 24
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart20 j (Nat.le_of_not_gt h19) h20
  by_cases h21 : j < 25
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart21 j (Nat.le_of_not_gt h20) h21
  by_cases h22 : j < 26
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart22 j (Nat.le_of_not_gt h21) h22
  by_cases h23 : j < 27
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart23 j (Nat.le_of_not_gt h22) h23
  by_cases h24 : j < 28
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart24 j (Nat.le_of_not_gt h23) h24
  by_cases h25 : j < 29
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart25 j (Nat.le_of_not_gt h24) h25
  by_cases h26 : j < 30
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart26 j (Nat.le_of_not_gt h25) h26
  by_cases h27 : j < 31
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart27 j (Nat.le_of_not_gt h26) h27
  by_cases h28 : j < 32
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart28 j (Nat.le_of_not_gt h27) h28
  by_cases h29 : j < 33
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart29 j (Nat.le_of_not_gt h28) h29
  by_cases h30 : j < 34
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart30 j (Nat.le_of_not_gt h29) h30
  by_cases h31 : j < 35
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart31 j (Nat.le_of_not_gt h30) h31
  by_cases h32 : j < 36
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart32 j (Nat.le_of_not_gt h31) h32
  by_cases h33 : j < 37
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart33 j (Nat.le_of_not_gt h32) h33
  by_cases h34 : j < 38
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart34 j (Nat.le_of_not_gt h33) h34
  by_cases h35 : j < 39
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart35 j (Nat.le_of_not_gt h34) h35
  by_cases h36 : j < 40
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart36 j (Nat.le_of_not_gt h35) h36
  by_cases h37 : j < 41
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart37 j (Nat.le_of_not_gt h36) h37
  by_cases h38 : j < 42
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart38 j (Nat.le_of_not_gt h37) h38
  by_cases h39 : j < 43
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart39 j (Nat.le_of_not_gt h38) h39
  by_cases h40 : j < 44
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart40 j (Nat.le_of_not_gt h39) h40
  by_cases h41 : j < 45
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart41 j (Nat.le_of_not_gt h40) h41
  by_cases h42 : j < 46
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart42 j (Nat.le_of_not_gt h41) h42
  by_cases h43 : j < 47
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart43 j (Nat.le_of_not_gt h42) h43
  by_cases h44 : j < 48
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart44 j (Nat.le_of_not_gt h43) h44
  by_cases h45 : j < 49
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart45 j (Nat.le_of_not_gt h44) h45
  by_cases h46 : j < 50
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart46 j (Nat.le_of_not_gt h45) h46
  by_cases h47 : j < 51
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart47 j (Nat.le_of_not_gt h46) h47
  by_cases h48 : j < 52
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart48 j (Nat.le_of_not_gt h47) h48
  by_cases h49 : j < 53
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart49 j (Nat.le_of_not_gt h48) h49
  by_cases h50 : j < 55
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart50 j (Nat.le_of_not_gt h49) h50
  by_cases h51 : j < 57
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart51 j (Nat.le_of_not_gt h50) h51
  by_cases h52 : j < 59
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart52 j (Nat.le_of_not_gt h51) h52
  by_cases h53 : j < 61
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart53 j (Nat.le_of_not_gt h52) h53
  by_cases h54 : j < 63
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart54 j (Nat.le_of_not_gt h53) h54
  by_cases h55 : j < 65
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart55 j (Nat.le_of_not_gt h54) h55
  by_cases h56 : j < 67
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart56 j (Nat.le_of_not_gt h55) h56
  by_cases h57 : j < 69
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart57 j (Nat.le_of_not_gt h56) h57
  by_cases h58 : j < 71
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart58 j (Nat.le_of_not_gt h57) h58
  by_cases h59 : j < 73
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart59 j (Nat.le_of_not_gt h58) h59
  by_cases h60 : j < 75
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart60 j (Nat.le_of_not_gt h59) h60
  by_cases h61 : j < 78
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart61 j (Nat.le_of_not_gt h60) h61
  by_cases h62 : j < 81
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart62 j (Nat.le_of_not_gt h61) h62
  by_cases h63 : j < 84
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart63 j (Nat.le_of_not_gt h62) h63
  by_cases h64 : j < 87
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart64 j (Nat.le_of_not_gt h63) h64
  by_cases h65 : j < 91
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart65 j (Nat.le_of_not_gt h64) h65
  by_cases h66 : j < 95
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart66 j (Nat.le_of_not_gt h65) h66
  by_cases h67 : j < 99
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart67 j (Nat.le_of_not_gt h66) h67
  by_cases h68 : j < 104
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart68 j (Nat.le_of_not_gt h67) h68
  by_cases h69 : j < 110
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart69 j (Nat.le_of_not_gt h68) h69
  by_cases h70 : j < 118
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart70 j (Nat.le_of_not_gt h69) h70
  by_cases h71 : j < 129
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart71 j (Nat.le_of_not_gt h70) h71
  by_cases h72 : j < 158
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart72 j (Nat.le_of_not_gt h71) h72
  exact (rangeSliceAll_eq_true_iff _ _ _).mp rear_okPart73 j (Nat.le_of_not_gt h72) hi

end O3
