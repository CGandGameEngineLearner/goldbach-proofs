import Mathlib
import Conjectures.TriangleLogSaving.Gz01.CEmpty
import Conjectures.TriangleLogSaving.Gz01.C00
import Conjectures.TriangleLogSaving.Gz01.C01
import Conjectures.TriangleLogSaving.Gz01.C02
import Conjectures.TriangleLogSaving.Gz01.C03
import Conjectures.TriangleLogSaving.Gz01.C04
import Conjectures.TriangleLogSaving.Gz01.C05
import Conjectures.TriangleLogSaving.Gz01.C06
import Conjectures.TriangleLogSaving.Gz01.C07
import Conjectures.TriangleLogSaving.Gz01.C08
import Conjectures.TriangleLogSaving.Gz01.C09
import Conjectures.TriangleLogSaving.Gz01.C10
import Conjectures.TriangleLogSaving.Gz01.C11
import Conjectures.TriangleLogSaving.Gz01.C12
import Conjectures.TriangleLogSaving.Gz01.C13
import Conjectures.TriangleLogSaving.Gz01.C14
import Conjectures.TriangleLogSaving.Gz01.C15
import Conjectures.TriangleLogSaving.Gz01.C16
import Conjectures.TriangleLogSaving.Gz01.C17
import Conjectures.TriangleLogSaving.Gz01.C18
import Conjectures.TriangleLogSaving.Gz01.C19
import Conjectures.TriangleLogSaving.Gz01.C20
import Conjectures.TriangleLogSaving.Gz01.C21
import Conjectures.TriangleLogSaving.Gz01.C22
import Conjectures.TriangleLogSaving.Gz01.C23
import Conjectures.TriangleLogSaving.Gz01.C24
import Conjectures.TriangleLogSaving.Gz01.C25
import Conjectures.TriangleLogSaving.Gz01.C26
import Conjectures.TriangleLogSaving.Gz01.C27
import Conjectures.TriangleLogSaving.Gz01.C28
import Conjectures.TriangleLogSaving.Gz01.C29
import Conjectures.TriangleLogSaving.Gz01.C30
import Conjectures.TriangleLogSaving.Gz01.C31
import Conjectures.TriangleLogSaving.Gz01.C32
import Conjectures.TriangleLogSaving.Gz01.C33
import Conjectures.TriangleLogSaving.Gz01.C34
import Conjectures.TriangleLogSaving.Gz01.C35
import Conjectures.TriangleLogSaving.Gz01.C36
import Conjectures.TriangleLogSaving.Gz01.C37
import Conjectures.TriangleLogSaving.Gz01.C38
import Conjectures.TriangleLogSaving.Gz01.C39
import Conjectures.TriangleLogSaving.Gz01.C40
import Conjectures.TriangleLogSaving.Gz01.C41
import Conjectures.TriangleLogSaving.Gz01.C42
import Conjectures.TriangleLogSaving.Gz01.C43
import Conjectures.TriangleLogSaving.Gz01.C44
import Conjectures.TriangleLogSaving.Gz01.C45
import Conjectures.TriangleLogSaving.Gz01.C46
import Conjectures.TriangleLogSaving.Gz01.C47
import Conjectures.TriangleLogSaving.Gz01.C48
import Conjectures.TriangleLogSaving.Gz01.C49
import Conjectures.TriangleLogSaving.Gz01.C50
import Conjectures.TriangleLogSaving.Gz01.C51
import Conjectures.TriangleLogSaving.Gz01.C52
import Conjectures.TriangleLogSaving.Gz01.C53
import Conjectures.TriangleLogSaving.Gz01.C54
import Conjectures.TriangleLogSaving.Gz01.C55
import Conjectures.TriangleLogSaving.Gz01.C56
import Conjectures.TriangleLogSaving.Gz01.C57
import Conjectures.TriangleLogSaving.Gz01.C58
import Conjectures.TriangleLogSaving.Gz01.C59
import Conjectures.TriangleLogSaving.Gz01.C60
import Conjectures.TriangleLogSaving.Gz01.C61
import Conjectures.TriangleLogSaving.Gz01.C62
import Conjectures.TriangleLogSaving.Gz01.C63
import Conjectures.TriangleLogSaving.Gz01.C64
import Conjectures.TriangleLogSaving.Gz01.C65
import Conjectures.TriangleLogSaving.Gz01.C66
import Conjectures.TriangleLogSaving.Gz01.C67
import Conjectures.TriangleLogSaving.Gz01.C68

namespace Gz01

lemma empty_shift_0 (shNeg : Bool) (shAbs : Nat) (h : (shNeg, shAbs) ∈ emptyShifts0) :
    ∃ cs, checkShift 0 B128 U128 Blist shNeg shAbs cs = true :=
  ⟨[], List.all_eq_true.mp ok_empty0 (shNeg, shAbs) h⟩

theorem all_m0_p (shAbs : Nat) (h1 : 1 ≤ shAbs) (h2 : shAbs ≤ 127) :
    ∃ cs, checkShift 0 B128 U128 Blist false shAbs cs = true := by
  match shAbs with
  | 0 => omega
  | 1 => exact ok_m0_p1
  | 2 => exact ok_m0_p2
  | 3 => exact ok_m0_p3
  | 4 => exact ok_m0_p4
  | 5 => exact ok_m0_p5
  | 6 => exact ok_m0_p6
  | 7 => exact ok_m0_p7
  | 8 => exact ok_m0_p8
  | 9 => exact ok_m0_p9
  | 10 => exact ok_m0_p10
  | 11 => exact ok_m0_p11
  | 12 => exact ok_m0_p12
  | 13 => exact ok_m0_p13
  | 14 => exact ok_m0_p14
  | 15 => exact ok_m0_p15
  | 16 => exact ok_m0_p16
  | 17 => exact ok_m0_p17
  | 18 => exact ok_m0_p18
  | 19 => exact ok_m0_p19
  | 20 => exact ok_m0_p20
  | 21 => exact ok_m0_p21
  | 22 => exact ok_m0_p22
  | 23 => exact ok_m0_p23
  | 24 => exact ok_m0_p24
  | 25 => exact ok_m0_p25
  | 26 => exact ok_m0_p26
  | 27 => exact ok_m0_p27
  | 28 => exact ok_m0_p28
  | 29 => exact ok_m0_p29
  | 30 => exact ok_m0_p30
  | 31 => exact ok_m0_p31
  | 32 => exact ok_m0_p32
  | 33 => exact ok_m0_p33
  | 34 => exact ok_m0_p34
  | 35 => exact ok_m0_p35
  | 36 => exact ok_m0_p36
  | 37 => exact ok_m0_p37
  | 38 => exact ok_m0_p38
  | 39 => exact ok_m0_p39
  | 40 => exact ok_m0_p40
  | 41 => exact ok_m0_p41
  | 42 => exact ok_m0_p42
  | 43 => exact ok_m0_p43
  | 44 => exact ok_m0_p44
  | 45 => exact ok_m0_p45
  | 46 => exact ok_m0_p46
  | 47 => exact ok_m0_p47
  | 48 => exact ok_m0_p48
  | 49 => exact ok_m0_p49
  | 50 => exact ok_m0_p50
  | 51 => exact ok_m0_p51
  | 52 => exact ok_m0_p52
  | 53 => exact ok_m0_p53
  | 54 => exact ok_m0_p54
  | 55 => exact ok_m0_p55
  | 56 => exact ok_m0_p56
  | 57 => exact ok_m0_p57
  | 58 => exact ok_m0_p58
  | 59 => exact ok_m0_p59
  | 60 => exact ok_m0_p60
  | 61 => exact ok_m0_p61
  | 62 => exact ok_m0_p62
  | 63 => exact ok_m0_p63
  | 64 => exact ok_m0_p64
  | 65 => exact ok_m0_p65
  | 66 => exact ok_m0_p66
  | 67 => exact ok_m0_p67
  | 68 => exact ok_m0_p68
  | 69 => exact ok_m0_p69
  | 70 => exact ok_m0_p70
  | 71 => exact ok_m0_p71
  | 72 => exact ok_m0_p72
  | 73 => exact ok_m0_p73
  | 74 => exact ok_m0_p74
  | 75 => exact ok_m0_p75
  | 76 => exact ok_m0_p76
  | 77 => exact ok_m0_p77
  | 78 => exact ok_m0_p78
  | 79 => exact ok_m0_p79
  | 80 => exact ok_m0_p80
  | 81 => exact ok_m0_p81
  | 82 => exact ok_m0_p82
  | 83 => exact empty_shift_0 false 83 (by decide)
  | 84 => exact ok_m0_p84
  | 85 => exact ok_m0_p85
  | 86 => exact ok_m0_p86
  | 87 => exact ok_m0_p87
  | 88 => exact ok_m0_p88
  | 89 => exact empty_shift_0 false 89 (by decide)
  | 90 => exact ok_m0_p90
  | 91 => exact ok_m0_p91
  | 92 => exact empty_shift_0 false 92 (by decide)
  | 93 => exact ok_m0_p93
  | 94 => exact ok_m0_p94
  | 95 => exact empty_shift_0 false 95 (by decide)
  | 96 => exact ok_m0_p96
  | 97 => exact empty_shift_0 false 97 (by decide)
  | 98 => exact empty_shift_0 false 98 (by decide)
  | 99 => exact ok_m0_p99
  | 100 => exact ok_m0_p100
  | 101 => exact empty_shift_0 false 101 (by decide)
  | 102 => exact ok_m0_p102
  | 103 => exact ok_m0_p103
  | 104 => exact empty_shift_0 false 104 (by decide)
  | 105 => exact ok_m0_p105
  | 106 => exact empty_shift_0 false 106 (by decide)
  | 107 => exact empty_shift_0 false 107 (by decide)
  | 108 => exact ok_m0_p108
  | 109 => exact empty_shift_0 false 109 (by decide)
  | 110 => exact empty_shift_0 false 110 (by decide)
  | 111 => exact empty_shift_0 false 111 (by decide)
  | 112 => exact empty_shift_0 false 112 (by decide)
  | 113 => exact empty_shift_0 false 113 (by decide)
  | 114 => exact empty_shift_0 false 114 (by decide)
  | 115 => exact empty_shift_0 false 115 (by decide)
  | 116 => exact empty_shift_0 false 116 (by decide)
  | 117 => exact empty_shift_0 false 117 (by decide)
  | 118 => exact empty_shift_0 false 118 (by decide)
  | 119 => exact empty_shift_0 false 119 (by decide)
  | 120 => exact empty_shift_0 false 120 (by decide)
  | 121 => exact empty_shift_0 false 121 (by decide)
  | 122 => exact empty_shift_0 false 122 (by decide)
  | 123 => exact empty_shift_0 false 123 (by decide)
  | 124 => exact empty_shift_0 false 124 (by decide)
  | 125 => exact empty_shift_0 false 125 (by decide)
  | 126 => exact empty_shift_0 false 126 (by decide)
  | 127 => exact empty_shift_0 false 127 (by decide)
  | _ + 128 => omega

theorem all_m0_n (shAbs : Nat) (h1 : 1 ≤ shAbs) (h2 : shAbs ≤ 127) :
    ∃ cs, checkShift 0 B128 U128 Blist true shAbs cs = true := by
  match shAbs with
  | 0 => omega
  | 1 => exact ok_m0_n1
  | 2 => exact ok_m0_n2
  | 3 => exact ok_m0_n3
  | 4 => exact ok_m0_n4
  | 5 => exact ok_m0_n5
  | 6 => exact ok_m0_n6
  | 7 => exact ok_m0_n7
  | 8 => exact ok_m0_n8
  | 9 => exact ok_m0_n9
  | 10 => exact ok_m0_n10
  | 11 => exact ok_m0_n11
  | 12 => exact ok_m0_n12
  | 13 => exact ok_m0_n13
  | 14 => exact ok_m0_n14
  | 15 => exact ok_m0_n15
  | 16 => exact ok_m0_n16
  | 17 => exact ok_m0_n17
  | 18 => exact ok_m0_n18
  | 19 => exact ok_m0_n19
  | 20 => exact ok_m0_n20
  | 21 => exact ok_m0_n21
  | 22 => exact ok_m0_n22
  | 23 => exact ok_m0_n23
  | 24 => exact ok_m0_n24
  | 25 => exact ok_m0_n25
  | 26 => exact ok_m0_n26
  | 27 => exact ok_m0_n27
  | 28 => exact ok_m0_n28
  | 29 => exact ok_m0_n29
  | 30 => exact ok_m0_n30
  | 31 => exact ok_m0_n31
  | 32 => exact ok_m0_n32
  | 33 => exact ok_m0_n33
  | 34 => exact ok_m0_n34
  | 35 => exact ok_m0_n35
  | 36 => exact ok_m0_n36
  | 37 => exact ok_m0_n37
  | 38 => exact ok_m0_n38
  | 39 => exact ok_m0_n39
  | 40 => exact ok_m0_n40
  | 41 => exact ok_m0_n41
  | 42 => exact ok_m0_n42
  | 43 => exact ok_m0_n43
  | 44 => exact ok_m0_n44
  | 45 => exact ok_m0_n45
  | 46 => exact ok_m0_n46
  | 47 => exact ok_m0_n47
  | 48 => exact ok_m0_n48
  | 49 => exact ok_m0_n49
  | 50 => exact ok_m0_n50
  | 51 => exact ok_m0_n51
  | 52 => exact ok_m0_n52
  | 53 => exact ok_m0_n53
  | 54 => exact ok_m0_n54
  | 55 => exact ok_m0_n55
  | 56 => exact ok_m0_n56
  | 57 => exact ok_m0_n57
  | 58 => exact ok_m0_n58
  | 59 => exact ok_m0_n59
  | 60 => exact ok_m0_n60
  | 61 => exact ok_m0_n61
  | 62 => exact ok_m0_n62
  | 63 => exact ok_m0_n63
  | 64 => exact ok_m0_n64
  | 65 => exact ok_m0_n65
  | 66 => exact ok_m0_n66
  | 67 => exact ok_m0_n67
  | 68 => exact ok_m0_n68
  | 69 => exact ok_m0_n69
  | 70 => exact ok_m0_n70
  | 71 => exact ok_m0_n71
  | 72 => exact ok_m0_n72
  | 73 => exact ok_m0_n73
  | 74 => exact empty_shift_0 true 74 (by decide)
  | 75 => exact ok_m0_n75
  | 76 => exact ok_m0_n76
  | 77 => exact ok_m0_n77
  | 78 => exact ok_m0_n78
  | 79 => exact ok_m0_n79
  | 80 => exact ok_m0_n80
  | 81 => exact ok_m0_n81
  | 82 => exact ok_m0_n82
  | 83 => exact empty_shift_0 true 83 (by decide)
  | 84 => exact ok_m0_n84
  | 85 => exact ok_m0_n85
  | 86 => exact ok_m0_n86
  | 87 => exact ok_m0_n87
  | 88 => exact ok_m0_n88
  | 89 => exact empty_shift_0 true 89 (by decide)
  | 90 => exact ok_m0_n90
  | 91 => exact ok_m0_n91
  | 92 => exact empty_shift_0 true 92 (by decide)
  | 93 => exact ok_m0_n93
  | 94 => exact ok_m0_n94
  | 95 => exact ok_m0_n95
  | 96 => exact ok_m0_n96
  | 97 => exact empty_shift_0 true 97 (by decide)
  | 98 => exact empty_shift_0 true 98 (by decide)
  | 99 => exact ok_m0_n99
  | 100 => exact empty_shift_0 true 100 (by decide)
  | 101 => exact empty_shift_0 true 101 (by decide)
  | 102 => exact ok_m0_n102
  | 103 => exact empty_shift_0 true 103 (by decide)
  | 104 => exact empty_shift_0 true 104 (by decide)
  | 105 => exact ok_m0_n105
  | 106 => exact empty_shift_0 true 106 (by decide)
  | 107 => exact empty_shift_0 true 107 (by decide)
  | 108 => exact empty_shift_0 true 108 (by decide)
  | 109 => exact empty_shift_0 true 109 (by decide)
  | 110 => exact empty_shift_0 true 110 (by decide)
  | 111 => exact empty_shift_0 true 111 (by decide)
  | 112 => exact empty_shift_0 true 112 (by decide)
  | 113 => exact empty_shift_0 true 113 (by decide)
  | 114 => exact empty_shift_0 true 114 (by decide)
  | 115 => exact empty_shift_0 true 115 (by decide)
  | 116 => exact empty_shift_0 true 116 (by decide)
  | 117 => exact empty_shift_0 true 117 (by decide)
  | 118 => exact empty_shift_0 true 118 (by decide)
  | 119 => exact empty_shift_0 true 119 (by decide)
  | 120 => exact empty_shift_0 true 120 (by decide)
  | 121 => exact empty_shift_0 true 121 (by decide)
  | 122 => exact empty_shift_0 true 122 (by decide)
  | 123 => exact empty_shift_0 true 123 (by decide)
  | 124 => exact empty_shift_0 true 124 (by decide)
  | 125 => exact empty_shift_0 true 125 (by decide)
  | 126 => exact empty_shift_0 true 126 (by decide)
  | 127 => exact empty_shift_0 true 127 (by decide)
  | _ + 128 => omega

lemma empty_shift_1 (shNeg : Bool) (shAbs : Nat) (h : (shNeg, shAbs) ∈ emptyShifts1) :
    ∃ cs, checkShift 1 B128 I128 Blist shNeg shAbs cs = true :=
  ⟨[], List.all_eq_true.mp ok_empty1 (shNeg, shAbs) h⟩

theorem all_m1_p (shAbs : Nat) (h1 : 1 ≤ shAbs) (h2 : shAbs ≤ 127) :
    ∃ cs, checkShift 1 B128 I128 Blist false shAbs cs = true := by
  match shAbs with
  | 0 => omega
  | 1 => exact ok_m1_p1
  | 2 => exact ok_m1_p2
  | 3 => exact ok_m1_p3
  | 4 => exact ok_m1_p4
  | 5 => exact ok_m1_p5
  | 6 => exact ok_m1_p6
  | 7 => exact ok_m1_p7
  | 8 => exact ok_m1_p8
  | 9 => exact ok_m1_p9
  | 10 => exact ok_m1_p10
  | 11 => exact ok_m1_p11
  | 12 => exact ok_m1_p12
  | 13 => exact ok_m1_p13
  | 14 => exact ok_m1_p14
  | 15 => exact ok_m1_p15
  | 16 => exact ok_m1_p16
  | 17 => exact ok_m1_p17
  | 18 => exact ok_m1_p18
  | 19 => exact ok_m1_p19
  | 20 => exact ok_m1_p20
  | 21 => exact ok_m1_p21
  | 22 => exact ok_m1_p22
  | 23 => exact ok_m1_p23
  | 24 => exact ok_m1_p24
  | 25 => exact ok_m1_p25
  | 26 => exact ok_m1_p26
  | 27 => exact ok_m1_p27
  | 28 => exact ok_m1_p28
  | 29 => exact ok_m1_p29
  | 30 => exact ok_m1_p30
  | 31 => exact ok_m1_p31
  | 32 => exact ok_m1_p32
  | 33 => exact ok_m1_p33
  | 34 => exact ok_m1_p34
  | 35 => exact ok_m1_p35
  | 36 => exact ok_m1_p36
  | 37 => exact ok_m1_p37
  | 38 => exact ok_m1_p38
  | 39 => exact ok_m1_p39
  | 40 => exact ok_m1_p40
  | 41 => exact ok_m1_p41
  | 42 => exact ok_m1_p42
  | 43 => exact ok_m1_p43
  | 44 => exact ok_m1_p44
  | 45 => exact ok_m1_p45
  | 46 => exact ok_m1_p46
  | 47 => exact ok_m1_p47
  | 48 => exact ok_m1_p48
  | 49 => exact ok_m1_p49
  | 50 => exact ok_m1_p50
  | 51 => exact ok_m1_p51
  | 52 => exact ok_m1_p52
  | 53 => exact ok_m1_p53
  | 54 => exact ok_m1_p54
  | 55 => exact ok_m1_p55
  | 56 => exact ok_m1_p56
  | 57 => exact ok_m1_p57
  | 58 => exact ok_m1_p58
  | 59 => exact ok_m1_p59
  | 60 => exact ok_m1_p60
  | 61 => exact ok_m1_p61
  | 62 => exact ok_m1_p62
  | 63 => exact ok_m1_p63
  | 64 => exact ok_m1_p64
  | 65 => exact ok_m1_p65
  | 66 => exact ok_m1_p66
  | 67 => exact ok_m1_p67
  | 68 => exact ok_m1_p68
  | 69 => exact ok_m1_p69
  | 70 => exact ok_m1_p70
  | 71 => exact ok_m1_p71
  | 72 => exact ok_m1_p72
  | 73 => exact ok_m1_p73
  | 74 => exact ok_m1_p74
  | 75 => exact ok_m1_p75
  | 76 => exact ok_m1_p76
  | 77 => exact ok_m1_p77
  | 78 => exact ok_m1_p78
  | 79 => exact ok_m1_p79
  | 80 => exact ok_m1_p80
  | 81 => exact ok_m1_p81
  | 82 => exact ok_m1_p82
  | 83 => exact ok_m1_p83
  | 84 => exact ok_m1_p84
  | 85 => exact ok_m1_p85
  | 86 => exact ok_m1_p86
  | 87 => exact ok_m1_p87
  | 88 => exact ok_m1_p88
  | 89 => exact ok_m1_p89
  | 90 => exact ok_m1_p90
  | 91 => exact ok_m1_p91
  | 92 => exact ok_m1_p92
  | 93 => exact ok_m1_p93
  | 94 => exact ok_m1_p94
  | 95 => exact ok_m1_p95
  | 96 => exact ok_m1_p96
  | 97 => exact ok_m1_p97
  | 98 => exact ok_m1_p98
  | 99 => exact ok_m1_p99
  | 100 => exact ok_m1_p100
  | 101 => exact ok_m1_p101
  | 102 => exact ok_m1_p102
  | 103 => exact ok_m1_p103
  | 104 => exact ok_m1_p104
  | 105 => exact ok_m1_p105
  | 106 => exact ok_m1_p106
  | 107 => exact ok_m1_p107
  | 108 => exact ok_m1_p108
  | 109 => exact ok_m1_p109
  | 110 => exact ok_m1_p110
  | 111 => exact ok_m1_p111
  | 112 => exact ok_m1_p112
  | 113 => exact ok_m1_p113
  | 114 => exact ok_m1_p114
  | 115 => exact ok_m1_p115
  | 116 => exact ok_m1_p116
  | 117 => exact ok_m1_p117
  | 118 => exact ok_m1_p118
  | 119 => exact ok_m1_p119
  | 120 => exact empty_shift_1 false 120 (by decide)
  | 121 => exact empty_shift_1 false 121 (by decide)
  | 122 => exact empty_shift_1 false 122 (by decide)
  | 123 => exact empty_shift_1 false 123 (by decide)
  | 124 => exact empty_shift_1 false 124 (by decide)
  | 125 => exact empty_shift_1 false 125 (by decide)
  | 126 => exact empty_shift_1 false 126 (by decide)
  | 127 => exact empty_shift_1 false 127 (by decide)
  | _ + 128 => omega

theorem all_m1_n (shAbs : Nat) (h1 : 1 ≤ shAbs) (h2 : shAbs ≤ 127) :
    ∃ cs, checkShift 1 B128 I128 Blist true shAbs cs = true := by
  match shAbs with
  | 0 => omega
  | 1 => exact ok_m1_n1
  | 2 => exact ok_m1_n2
  | 3 => exact ok_m1_n3
  | 4 => exact ok_m1_n4
  | 5 => exact ok_m1_n5
  | 6 => exact ok_m1_n6
  | 7 => exact ok_m1_n7
  | 8 => exact ok_m1_n8
  | 9 => exact ok_m1_n9
  | 10 => exact ok_m1_n10
  | 11 => exact ok_m1_n11
  | 12 => exact ok_m1_n12
  | 13 => exact ok_m1_n13
  | 14 => exact ok_m1_n14
  | 15 => exact ok_m1_n15
  | 16 => exact ok_m1_n16
  | 17 => exact ok_m1_n17
  | 18 => exact ok_m1_n18
  | 19 => exact ok_m1_n19
  | 20 => exact ok_m1_n20
  | 21 => exact ok_m1_n21
  | 22 => exact ok_m1_n22
  | 23 => exact ok_m1_n23
  | 24 => exact ok_m1_n24
  | 25 => exact ok_m1_n25
  | 26 => exact ok_m1_n26
  | 27 => exact ok_m1_n27
  | 28 => exact ok_m1_n28
  | 29 => exact ok_m1_n29
  | 30 => exact ok_m1_n30
  | 31 => exact ok_m1_n31
  | 32 => exact ok_m1_n32
  | 33 => exact ok_m1_n33
  | 34 => exact ok_m1_n34
  | 35 => exact ok_m1_n35
  | 36 => exact ok_m1_n36
  | 37 => exact ok_m1_n37
  | 38 => exact ok_m1_n38
  | 39 => exact ok_m1_n39
  | 40 => exact ok_m1_n40
  | 41 => exact ok_m1_n41
  | 42 => exact ok_m1_n42
  | 43 => exact ok_m1_n43
  | 44 => exact ok_m1_n44
  | 45 => exact ok_m1_n45
  | 46 => exact ok_m1_n46
  | 47 => exact ok_m1_n47
  | 48 => exact ok_m1_n48
  | 49 => exact ok_m1_n49
  | 50 => exact ok_m1_n50
  | 51 => exact ok_m1_n51
  | 52 => exact ok_m1_n52
  | 53 => exact ok_m1_n53
  | 54 => exact ok_m1_n54
  | 55 => exact ok_m1_n55
  | 56 => exact ok_m1_n56
  | 57 => exact ok_m1_n57
  | 58 => exact ok_m1_n58
  | 59 => exact ok_m1_n59
  | 60 => exact ok_m1_n60
  | 61 => exact ok_m1_n61
  | 62 => exact ok_m1_n62
  | 63 => exact ok_m1_n63
  | 64 => exact ok_m1_n64
  | 65 => exact ok_m1_n65
  | 66 => exact ok_m1_n66
  | 67 => exact ok_m1_n67
  | 68 => exact ok_m1_n68
  | 69 => exact ok_m1_n69
  | 70 => exact ok_m1_n70
  | 71 => exact ok_m1_n71
  | 72 => exact ok_m1_n72
  | 73 => exact ok_m1_n73
  | 74 => exact ok_m1_n74
  | 75 => exact ok_m1_n75
  | 76 => exact ok_m1_n76
  | 77 => exact ok_m1_n77
  | 78 => exact ok_m1_n78
  | 79 => exact ok_m1_n79
  | 80 => exact ok_m1_n80
  | 81 => exact ok_m1_n81
  | 82 => exact ok_m1_n82
  | 83 => exact ok_m1_n83
  | 84 => exact ok_m1_n84
  | 85 => exact ok_m1_n85
  | 86 => exact ok_m1_n86
  | 87 => exact ok_m1_n87
  | 88 => exact ok_m1_n88
  | 89 => exact ok_m1_n89
  | 90 => exact ok_m1_n90
  | 91 => exact ok_m1_n91
  | 92 => exact ok_m1_n92
  | 93 => exact ok_m1_n93
  | 94 => exact ok_m1_n94
  | 95 => exact ok_m1_n95
  | 96 => exact ok_m1_n96
  | 97 => exact ok_m1_n97
  | 98 => exact ok_m1_n98
  | 99 => exact ok_m1_n99
  | 100 => exact ok_m1_n100
  | 101 => exact ok_m1_n101
  | 102 => exact ok_m1_n102
  | 103 => exact ok_m1_n103
  | 104 => exact ok_m1_n104
  | 105 => exact ok_m1_n105
  | 106 => exact ok_m1_n106
  | 107 => exact ok_m1_n107
  | 108 => exact ok_m1_n108
  | 109 => exact ok_m1_n109
  | 110 => exact ok_m1_n110
  | 111 => exact ok_m1_n111
  | 112 => exact ok_m1_n112
  | 113 => exact ok_m1_n113
  | 114 => exact empty_shift_1 true 114 (by decide)
  | 115 => exact empty_shift_1 true 115 (by decide)
  | 116 => exact empty_shift_1 true 116 (by decide)
  | 117 => exact empty_shift_1 true 117 (by decide)
  | 118 => exact empty_shift_1 true 118 (by decide)
  | 119 => exact empty_shift_1 true 119 (by decide)
  | 120 => exact empty_shift_1 true 120 (by decide)
  | 121 => exact empty_shift_1 true 121 (by decide)
  | 122 => exact empty_shift_1 true 122 (by decide)
  | 123 => exact empty_shift_1 true 123 (by decide)
  | 124 => exact empty_shift_1 true 124 (by decide)
  | 125 => exact empty_shift_1 true 125 (by decide)
  | 126 => exact empty_shift_1 true 126 (by decide)
  | 127 => exact empty_shift_1 true 127 (by decide)
  | _ + 128 => omega

lemma empty_shift_2 (shNeg : Bool) (shAbs : Nat) (h : (shNeg, shAbs) ∈ emptyShifts2) :
    ∃ cs, checkShift 2 U128 U128 Ulist shNeg shAbs cs = true :=
  ⟨[], List.all_eq_true.mp ok_empty2 (shNeg, shAbs) h⟩

theorem all_m2_p (shAbs : Nat) (h1 : 1 ≤ shAbs) (h2 : shAbs ≤ 127) :
    ∃ cs, checkShift 2 U128 U128 Ulist false shAbs cs = true := by
  match shAbs with
  | 0 => omega
  | 1 => exact ok_m2_p1
  | 2 => exact ok_m2_p2
  | 3 => exact ok_m2_p3
  | 4 => exact ok_m2_p4
  | 5 => exact ok_m2_p5
  | 6 => exact ok_m2_p6
  | 7 => exact ok_m2_p7
  | 8 => exact ok_m2_p8
  | 9 => exact ok_m2_p9
  | 10 => exact ok_m2_p10
  | 11 => exact ok_m2_p11
  | 12 => exact ok_m2_p12
  | 13 => exact ok_m2_p13
  | 14 => exact ok_m2_p14
  | 15 => exact ok_m2_p15
  | 16 => exact ok_m2_p16
  | 17 => exact ok_m2_p17
  | 18 => exact ok_m2_p18
  | 19 => exact ok_m2_p19
  | 20 => exact ok_m2_p20
  | 21 => exact ok_m2_p21
  | 22 => exact ok_m2_p22
  | 23 => exact ok_m2_p23
  | 24 => exact ok_m2_p24
  | 25 => exact ok_m2_p25
  | 26 => exact ok_m2_p26
  | 27 => exact ok_m2_p27
  | 28 => exact ok_m2_p28
  | 29 => exact ok_m2_p29
  | 30 => exact ok_m2_p30
  | 31 => exact ok_m2_p31
  | 32 => exact ok_m2_p32
  | 33 => exact ok_m2_p33
  | 34 => exact ok_m2_p34
  | 35 => exact ok_m2_p35
  | 36 => exact ok_m2_p36
  | 37 => exact ok_m2_p37
  | 38 => exact ok_m2_p38
  | 39 => exact ok_m2_p39
  | 40 => exact ok_m2_p40
  | 41 => exact ok_m2_p41
  | 42 => exact ok_m2_p42
  | 43 => exact ok_m2_p43
  | 44 => exact ok_m2_p44
  | 45 => exact ok_m2_p45
  | 46 => exact ok_m2_p46
  | 47 => exact ok_m2_p47
  | 48 => exact ok_m2_p48
  | 49 => exact ok_m2_p49
  | 50 => exact ok_m2_p50
  | 51 => exact ok_m2_p51
  | 52 => exact ok_m2_p52
  | 53 => exact ok_m2_p53
  | 54 => exact ok_m2_p54
  | 55 => exact ok_m2_p55
  | 56 => exact ok_m2_p56
  | 57 => exact ok_m2_p57
  | 58 => exact ok_m2_p58
  | 59 => exact ok_m2_p59
  | 60 => exact ok_m2_p60
  | 61 => exact ok_m2_p61
  | 62 => exact ok_m2_p62
  | 63 => exact ok_m2_p63
  | 64 => exact ok_m2_p64
  | 65 => exact ok_m2_p65
  | 66 => exact ok_m2_p66
  | 67 => exact ok_m2_p67
  | 68 => exact ok_m2_p68
  | 69 => exact ok_m2_p69
  | 70 => exact ok_m2_p70
  | 71 => exact ok_m2_p71
  | 72 => exact ok_m2_p72
  | 73 => exact ok_m2_p73
  | 74 => exact ok_m2_p74
  | 75 => exact ok_m2_p75
  | 76 => exact ok_m2_p76
  | 77 => exact ok_m2_p77
  | 78 => exact ok_m2_p78
  | 79 => exact ok_m2_p79
  | 80 => exact ok_m2_p80
  | 81 => exact ok_m2_p81
  | 82 => exact ok_m2_p82
  | 83 => exact empty_shift_2 false 83 (by decide)
  | 84 => exact ok_m2_p84
  | 85 => exact ok_m2_p85
  | 86 => exact ok_m2_p86
  | 87 => exact ok_m2_p87
  | 88 => exact ok_m2_p88
  | 89 => exact empty_shift_2 false 89 (by decide)
  | 90 => exact ok_m2_p90
  | 91 => exact ok_m2_p91
  | 92 => exact ok_m2_p92
  | 93 => exact ok_m2_p93
  | 94 => exact ok_m2_p94
  | 95 => exact ok_m2_p95
  | 96 => exact ok_m2_p96
  | 97 => exact empty_shift_2 false 97 (by decide)
  | 98 => exact empty_shift_2 false 98 (by decide)
  | 99 => exact ok_m2_p99
  | 100 => exact ok_m2_p100
  | 101 => exact empty_shift_2 false 101 (by decide)
  | 102 => exact ok_m2_p102
  | 103 => exact ok_m2_p103
  | 104 => exact empty_shift_2 false 104 (by decide)
  | 105 => exact ok_m2_p105
  | 106 => exact empty_shift_2 false 106 (by decide)
  | 107 => exact empty_shift_2 false 107 (by decide)
  | 108 => exact ok_m2_p108
  | 109 => exact empty_shift_2 false 109 (by decide)
  | 110 => exact empty_shift_2 false 110 (by decide)
  | 111 => exact empty_shift_2 false 111 (by decide)
  | 112 => exact empty_shift_2 false 112 (by decide)
  | 113 => exact empty_shift_2 false 113 (by decide)
  | 114 => exact empty_shift_2 false 114 (by decide)
  | 115 => exact empty_shift_2 false 115 (by decide)
  | 116 => exact empty_shift_2 false 116 (by decide)
  | 117 => exact empty_shift_2 false 117 (by decide)
  | 118 => exact empty_shift_2 false 118 (by decide)
  | 119 => exact empty_shift_2 false 119 (by decide)
  | 120 => exact empty_shift_2 false 120 (by decide)
  | 121 => exact empty_shift_2 false 121 (by decide)
  | 122 => exact empty_shift_2 false 122 (by decide)
  | 123 => exact empty_shift_2 false 123 (by decide)
  | 124 => exact empty_shift_2 false 124 (by decide)
  | 125 => exact empty_shift_2 false 125 (by decide)
  | 126 => exact empty_shift_2 false 126 (by decide)
  | 127 => exact empty_shift_2 false 127 (by decide)
  | _ + 128 => omega

end Gz01
