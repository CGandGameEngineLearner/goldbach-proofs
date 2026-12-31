import Mathlib
import Conjectures.TriangleLogSaving.Gk05.CertChecker
import Conjectures.TriangleLogSaving.Gk05.Cert_m30_part0
import Conjectures.TriangleLogSaving.Gk05.Cert_m30_part1
import Conjectures.TriangleLogSaving.Gk05.Cert_m30
import Conjectures.TriangleLogSaving.Gk05.Cert_m10_part0
import Conjectures.TriangleLogSaving.Gk05.Cert_m10_part1
import Conjectures.TriangleLogSaving.Gk05.Cert_m10
import Conjectures.TriangleLogSaving.Gk05.Cert_m7_part0
import Conjectures.TriangleLogSaving.Gk05.Cert_m7_part1
import Conjectures.TriangleLogSaving.Gk05.Cert_m7
import Conjectures.TriangleLogSaving.Gk05.Cert_m3_part0
import Conjectures.TriangleLogSaving.Gk05.Cert_m3_part1
import Conjectures.TriangleLogSaving.Gk05.Cert_m3
import Conjectures.TriangleLogSaving.Gk05.Cert_p15_part0
import Conjectures.TriangleLogSaving.Gk05.Cert_p15_part1
import Conjectures.TriangleLogSaving.Gk05.Cert_p15
import Conjectures.TriangleLogSaving.Gk05.Cert_p30_part0
import Conjectures.TriangleLogSaving.Gk05.Cert_p30_part1
import Conjectures.TriangleLogSaving.Gk05.Cert_p30_part2
import Conjectures.TriangleLogSaving.Gk05.Cert_p30_part3
import Conjectures.TriangleLogSaving.Gk05.Cert_p30
import Conjectures.TriangleLogSaving.Gk05.Cert01
import Conjectures.TriangleLogSaving.Gk05.Cert02
import Conjectures.TriangleLogSaving.Gk05.Cert03
import Conjectures.TriangleLogSaving.Gk05.Cert04
import Conjectures.TriangleLogSaving.Gk05.Cert05
import Conjectures.TriangleLogSaving.Gk05.Cert06
import Conjectures.TriangleLogSaving.Gk05.Cert07
import Conjectures.TriangleLogSaving.Gk05.Cert08
import Conjectures.TriangleLogSaving.Gk05.Cert09
import Conjectures.TriangleLogSaving.Gk05.Cert10
import Conjectures.TriangleLogSaving.Gk05.Cert11
import Conjectures.TriangleLogSaving.Gk05.Cert12
import Conjectures.TriangleLogSaving.Gk05.Cert13
import Conjectures.TriangleLogSaving.Gk05.Cert14
import Conjectures.TriangleLogSaving.Gk05.Cert15
import Conjectures.TriangleLogSaving.Gk05.Cert16
import Conjectures.TriangleLogSaving.Gk05.Cert17
import Conjectures.TriangleLogSaving.Gk05.Cert18
import Conjectures.TriangleLogSaving.Gk05.Cert19
import Conjectures.TriangleLogSaving.Gk05.Cert20
import Conjectures.TriangleLogSaving.Gk05.Cert21
import Conjectures.TriangleLogSaving.Gk05.Cert22
import Conjectures.TriangleLogSaving.Gk05.Cert23
import Conjectures.TriangleLogSaving.Gk05.Cert24
import Conjectures.TriangleLogSaving.Gk05.Cert25
import Conjectures.TriangleLogSaving.Gk05.Cert26
import Conjectures.TriangleLogSaving.Gk05.Cert27
import Conjectures.TriangleLogSaving.Gk05.Cert28
import Conjectures.TriangleLogSaving.Gk05.Cert29
import Conjectures.TriangleLogSaving.Gk05.Cert30
import Conjectures.TriangleLogSaving.Gk05.Cert31

namespace Gk05

private lemma verify_hs_pos (hs : ℤ) (h1 : 1 ≤ hs) (h2 : hs ≤ 120) : ∃ c, checkForSCert hs c = true := by
  by_cases h : hs < 61
  ·
    by_cases h : hs < 31
    ·
      by_cases h : hs < 16
      ·
        by_cases h : hs < 8
        ·
          by_cases h : hs < 4
          ·
            by_cases h : hs < 2
            ·
              have heq : hs = 1 := by omega
              subst heq; exact verify_hs_p1
            ·
              by_cases h : hs < 3
              ·
                have heq : hs = 2 := by omega
                subst heq; exact verify_hs_p2
              ·
                have heq : hs = 3 := by omega
                subst heq; exact verify_hs_p3
          ·
            by_cases h : hs < 6
            ·
              by_cases h : hs < 5
              ·
                have heq : hs = 4 := by omega
                subst heq; exact verify_hs_p4
              ·
                have heq : hs = 5 := by omega
                subst heq; exact verify_hs_p5
            ·
              by_cases h : hs < 7
              ·
                have heq : hs = 6 := by omega
                subst heq; exact verify_hs_p6
              ·
                have heq : hs = 7 := by omega
                subst heq; exact verify_hs_p7
        ·
          by_cases h : hs < 12
          ·
            by_cases h : hs < 10
            ·
              by_cases h : hs < 9
              ·
                have heq : hs = 8 := by omega
                subst heq; exact verify_hs_p8
              ·
                have heq : hs = 9 := by omega
                subst heq; exact verify_hs_p9
            ·
              by_cases h : hs < 11
              ·
                have heq : hs = 10 := by omega
                subst heq; exact verify_hs_p10
              ·
                have heq : hs = 11 := by omega
                subst heq; exact verify_hs_p11
          ·
            by_cases h : hs < 14
            ·
              by_cases h : hs < 13
              ·
                have heq : hs = 12 := by omega
                subst heq; exact verify_hs_p12
              ·
                have heq : hs = 13 := by omega
                subst heq; exact verify_hs_p13
            ·
              by_cases h : hs < 15
              ·
                have heq : hs = 14 := by omega
                subst heq; exact verify_hs_p14
              ·
                have heq : hs = 15 := by omega
                subst heq; exact verify_hs_p15
      ·
        by_cases h : hs < 23
        ·
          by_cases h : hs < 19
          ·
            by_cases h : hs < 17
            ·
              have heq : hs = 16 := by omega
              subst heq; exact verify_hs_p16
            ·
              by_cases h : hs < 18
              ·
                have heq : hs = 17 := by omega
                subst heq; exact verify_hs_p17
              ·
                have heq : hs = 18 := by omega
                subst heq; exact verify_hs_p18
          ·
            by_cases h : hs < 21
            ·
              by_cases h : hs < 20
              ·
                have heq : hs = 19 := by omega
                subst heq; exact verify_hs_p19
              ·
                have heq : hs = 20 := by omega
                subst heq; exact verify_hs_p20
            ·
              by_cases h : hs < 22
              ·
                have heq : hs = 21 := by omega
                subst heq; exact verify_hs_p21
              ·
                have heq : hs = 22 := by omega
                subst heq; exact verify_hs_p22
        ·
          by_cases h : hs < 27
          ·
            by_cases h : hs < 25
            ·
              by_cases h : hs < 24
              ·
                have heq : hs = 23 := by omega
                subst heq; exact verify_hs_p23
              ·
                have heq : hs = 24 := by omega
                subst heq; exact verify_hs_p24
            ·
              by_cases h : hs < 26
              ·
                have heq : hs = 25 := by omega
                subst heq; exact verify_hs_p25
              ·
                have heq : hs = 26 := by omega
                subst heq; exact verify_hs_p26
          ·
            by_cases h : hs < 29
            ·
              by_cases h : hs < 28
              ·
                have heq : hs = 27 := by omega
                subst heq; exact verify_hs_p27
              ·
                have heq : hs = 28 := by omega
                subst heq; exact verify_hs_p28
            ·
              by_cases h : hs < 30
              ·
                have heq : hs = 29 := by omega
                subst heq; exact verify_hs_p29
              ·
                have heq : hs = 30 := by omega
                subst heq; exact verify_hs_p30
    ·
      by_cases h : hs < 46
      ·
        by_cases h : hs < 38
        ·
          by_cases h : hs < 34
          ·
            by_cases h : hs < 32
            ·
              have heq : hs = 31 := by omega
              subst heq; exact verify_hs_p31
            ·
              by_cases h : hs < 33
              ·
                have heq : hs = 32 := by omega
                subst heq; exact verify_hs_p32
              ·
                have heq : hs = 33 := by omega
                subst heq; exact verify_hs_p33
          ·
            by_cases h : hs < 36
            ·
              by_cases h : hs < 35
              ·
                have heq : hs = 34 := by omega
                subst heq; exact verify_hs_p34
              ·
                have heq : hs = 35 := by omega
                subst heq; exact verify_hs_p35
            ·
              by_cases h : hs < 37
              ·
                have heq : hs = 36 := by omega
                subst heq; exact verify_hs_p36
              ·
                have heq : hs = 37 := by omega
                subst heq; exact verify_hs_p37
        ·
          by_cases h : hs < 42
          ·
            by_cases h : hs < 40
            ·
              by_cases h : hs < 39
              ·
                have heq : hs = 38 := by omega
                subst heq; exact verify_hs_p38
              ·
                have heq : hs = 39 := by omega
                subst heq; exact verify_hs_p39
            ·
              by_cases h : hs < 41
              ·
                have heq : hs = 40 := by omega
                subst heq; exact verify_hs_p40
              ·
                have heq : hs = 41 := by omega
                subst heq; exact verify_hs_p41
          ·
            by_cases h : hs < 44
            ·
              by_cases h : hs < 43
              ·
                have heq : hs = 42 := by omega
                subst heq; exact verify_hs_p42
              ·
                have heq : hs = 43 := by omega
                subst heq; exact verify_hs_p43
            ·
              by_cases h : hs < 45
              ·
                have heq : hs = 44 := by omega
                subst heq; exact verify_hs_p44
              ·
                have heq : hs = 45 := by omega
                subst heq; exact verify_hs_p45
      ·
        by_cases h : hs < 53
        ·
          by_cases h : hs < 49
          ·
            by_cases h : hs < 47
            ·
              have heq : hs = 46 := by omega
              subst heq; exact verify_hs_p46
            ·
              by_cases h : hs < 48
              ·
                have heq : hs = 47 := by omega
                subst heq; exact verify_hs_p47
              ·
                have heq : hs = 48 := by omega
                subst heq; exact verify_hs_p48
          ·
            by_cases h : hs < 51
            ·
              by_cases h : hs < 50
              ·
                have heq : hs = 49 := by omega
                subst heq; exact verify_hs_p49
              ·
                have heq : hs = 50 := by omega
                subst heq; exact verify_hs_p50
            ·
              by_cases h : hs < 52
              ·
                have heq : hs = 51 := by omega
                subst heq; exact verify_hs_p51
              ·
                have heq : hs = 52 := by omega
                subst heq; exact verify_hs_p52
        ·
          by_cases h : hs < 57
          ·
            by_cases h : hs < 55
            ·
              by_cases h : hs < 54
              ·
                have heq : hs = 53 := by omega
                subst heq; exact verify_hs_p53
              ·
                have heq : hs = 54 := by omega
                subst heq; exact verify_hs_p54
            ·
              by_cases h : hs < 56
              ·
                have heq : hs = 55 := by omega
                subst heq; exact verify_hs_p55
              ·
                have heq : hs = 56 := by omega
                subst heq; exact verify_hs_p56
          ·
            by_cases h : hs < 59
            ·
              by_cases h : hs < 58
              ·
                have heq : hs = 57 := by omega
                subst heq; exact verify_hs_p57
              ·
                have heq : hs = 58 := by omega
                subst heq; exact verify_hs_p58
            ·
              by_cases h : hs < 60
              ·
                have heq : hs = 59 := by omega
                subst heq; exact verify_hs_p59
              ·
                have heq : hs = 60 := by omega
                subst heq; exact verify_hs_p60
  ·
    by_cases h : hs < 91
    ·
      by_cases h : hs < 76
      ·
        by_cases h : hs < 68
        ·
          by_cases h : hs < 64
          ·
            by_cases h : hs < 62
            ·
              have heq : hs = 61 := by omega
              subst heq; exact verify_hs_p61
            ·
              by_cases h : hs < 63
              ·
                have heq : hs = 62 := by omega
                subst heq; exact verify_hs_p62
              ·
                have heq : hs = 63 := by omega
                subst heq; exact verify_hs_p63
          ·
            by_cases h : hs < 66
            ·
              by_cases h : hs < 65
              ·
                have heq : hs = 64 := by omega
                subst heq; exact verify_hs_p64
              ·
                have heq : hs = 65 := by omega
                subst heq; exact verify_hs_p65
            ·
              by_cases h : hs < 67
              ·
                have heq : hs = 66 := by omega
                subst heq; exact verify_hs_p66
              ·
                have heq : hs = 67 := by omega
                subst heq; exact verify_hs_p67
        ·
          by_cases h : hs < 72
          ·
            by_cases h : hs < 70
            ·
              by_cases h : hs < 69
              ·
                have heq : hs = 68 := by omega
                subst heq; exact verify_hs_p68
              ·
                have heq : hs = 69 := by omega
                subst heq; exact verify_hs_p69
            ·
              by_cases h : hs < 71
              ·
                have heq : hs = 70 := by omega
                subst heq; exact verify_hs_p70
              ·
                have heq : hs = 71 := by omega
                subst heq; exact verify_hs_p71
          ·
            by_cases h : hs < 74
            ·
              by_cases h : hs < 73
              ·
                have heq : hs = 72 := by omega
                subst heq; exact verify_hs_p72
              ·
                have heq : hs = 73 := by omega
                subst heq; exact verify_hs_p73
            ·
              by_cases h : hs < 75
              ·
                have heq : hs = 74 := by omega
                subst heq; exact verify_hs_p74
              ·
                have heq : hs = 75 := by omega
                subst heq; exact verify_hs_p75
      ·
        by_cases h : hs < 83
        ·
          by_cases h : hs < 79
          ·
            by_cases h : hs < 77
            ·
              have heq : hs = 76 := by omega
              subst heq; exact verify_hs_p76
            ·
              by_cases h : hs < 78
              ·
                have heq : hs = 77 := by omega
                subst heq; exact verify_hs_p77
              ·
                have heq : hs = 78 := by omega
                subst heq; exact verify_hs_p78
          ·
            by_cases h : hs < 81
            ·
              by_cases h : hs < 80
              ·
                have heq : hs = 79 := by omega
                subst heq; exact verify_hs_p79
              ·
                have heq : hs = 80 := by omega
                subst heq; exact verify_hs_p80
            ·
              by_cases h : hs < 82
              ·
                have heq : hs = 81 := by omega
                subst heq; exact verify_hs_p81
              ·
                have heq : hs = 82 := by omega
                subst heq; exact verify_hs_p82
        ·
          by_cases h : hs < 87
          ·
            by_cases h : hs < 85
            ·
              by_cases h : hs < 84
              ·
                have heq : hs = 83 := by omega
                subst heq; exact verify_hs_p83
              ·
                have heq : hs = 84 := by omega
                subst heq; exact verify_hs_p84
            ·
              by_cases h : hs < 86
              ·
                have heq : hs = 85 := by omega
                subst heq; exact verify_hs_p85
              ·
                have heq : hs = 86 := by omega
                subst heq; exact verify_hs_p86
          ·
            by_cases h : hs < 89
            ·
              by_cases h : hs < 88
              ·
                have heq : hs = 87 := by omega
                subst heq; exact verify_hs_p87
              ·
                have heq : hs = 88 := by omega
                subst heq; exact verify_hs_p88
            ·
              by_cases h : hs < 90
              ·
                have heq : hs = 89 := by omega
                subst heq; exact verify_hs_p89
              ·
                have heq : hs = 90 := by omega
                subst heq; exact verify_hs_p90
    ·
      by_cases h : hs < 106
      ·
        by_cases h : hs < 98
        ·
          by_cases h : hs < 94
          ·
            by_cases h : hs < 92
            ·
              have heq : hs = 91 := by omega
              subst heq; exact verify_hs_p91
            ·
              by_cases h : hs < 93
              ·
                have heq : hs = 92 := by omega
                subst heq; exact verify_hs_p92
              ·
                have heq : hs = 93 := by omega
                subst heq; exact verify_hs_p93
          ·
            by_cases h : hs < 96
            ·
              by_cases h : hs < 95
              ·
                have heq : hs = 94 := by omega
                subst heq; exact verify_hs_p94
              ·
                have heq : hs = 95 := by omega
                subst heq; exact verify_hs_p95
            ·
              by_cases h : hs < 97
              ·
                have heq : hs = 96 := by omega
                subst heq; exact verify_hs_p96
              ·
                have heq : hs = 97 := by omega
                subst heq; exact verify_hs_p97
        ·
          by_cases h : hs < 102
          ·
            by_cases h : hs < 100
            ·
              by_cases h : hs < 99
              ·
                have heq : hs = 98 := by omega
                subst heq; exact verify_hs_p98
              ·
                have heq : hs = 99 := by omega
                subst heq; exact verify_hs_p99
            ·
              by_cases h : hs < 101
              ·
                have heq : hs = 100 := by omega
                subst heq; exact verify_hs_p100
              ·
                have heq : hs = 101 := by omega
                subst heq; exact verify_hs_p101
          ·
            by_cases h : hs < 104
            ·
              by_cases h : hs < 103
              ·
                have heq : hs = 102 := by omega
                subst heq; exact verify_hs_p102
              ·
                have heq : hs = 103 := by omega
                subst heq; exact verify_hs_p103
            ·
              by_cases h : hs < 105
              ·
                have heq : hs = 104 := by omega
                subst heq; exact verify_hs_p104
              ·
                have heq : hs = 105 := by omega
                subst heq; exact verify_hs_p105
      ·
        by_cases h : hs < 113
        ·
          by_cases h : hs < 109
          ·
            by_cases h : hs < 107
            ·
              have heq : hs = 106 := by omega
              subst heq; exact verify_hs_p106
            ·
              by_cases h : hs < 108
              ·
                have heq : hs = 107 := by omega
                subst heq; exact verify_hs_p107
              ·
                have heq : hs = 108 := by omega
                subst heq; exact verify_hs_p108
          ·
            by_cases h : hs < 111
            ·
              by_cases h : hs < 110
              ·
                have heq : hs = 109 := by omega
                subst heq; exact verify_hs_p109
              ·
                have heq : hs = 110 := by omega
                subst heq; exact verify_hs_p110
            ·
              by_cases h : hs < 112
              ·
                have heq : hs = 111 := by omega
                subst heq; exact verify_hs_p111
              ·
                have heq : hs = 112 := by omega
                subst heq; exact verify_hs_p112
        ·
          by_cases h : hs < 117
          ·
            by_cases h : hs < 115
            ·
              by_cases h : hs < 114
              ·
                have heq : hs = 113 := by omega
                subst heq; exact verify_hs_p113
              ·
                have heq : hs = 114 := by omega
                subst heq; exact verify_hs_p114
            ·
              by_cases h : hs < 116
              ·
                have heq : hs = 115 := by omega
                subst heq; exact verify_hs_p115
              ·
                have heq : hs = 116 := by omega
                subst heq; exact verify_hs_p116
          ·
            by_cases h : hs < 119
            ·
              by_cases h : hs < 118
              ·
                have heq : hs = 117 := by omega
                subst heq; exact verify_hs_p117
              ·
                have heq : hs = 118 := by omega
                subst heq; exact verify_hs_p118
            ·
              by_cases h : hs < 120
              ·
                have heq : hs = 119 := by omega
                subst heq; exact verify_hs_p119
              ·
                have heq : hs = 120 := by omega
                subst heq; exact verify_hs_p120

private lemma verify_hs_neg (hs : ℤ) (h1 : -120 ≤ hs) (h2 : hs ≤ -1) : ∃ c, checkForSCert hs c = true := by
  by_cases h : hs < -60
  ·
    by_cases h : hs < -90
    ·
      by_cases h : hs < -105
      ·
        by_cases h : hs < -113
        ·
          by_cases h : hs < -117
          ·
            by_cases h : hs < -119
            ·
              have heq : hs = -120 := by omega
              subst heq; exact verify_hs_m120
            ·
              by_cases h : hs < -118
              ·
                have heq : hs = -119 := by omega
                subst heq; exact verify_hs_m119
              ·
                have heq : hs = -118 := by omega
                subst heq; exact verify_hs_m118
          ·
            by_cases h : hs < -115
            ·
              by_cases h : hs < -116
              ·
                have heq : hs = -117 := by omega
                subst heq; exact verify_hs_m117
              ·
                have heq : hs = -116 := by omega
                subst heq; exact verify_hs_m116
            ·
              by_cases h : hs < -114
              ·
                have heq : hs = -115 := by omega
                subst heq; exact verify_hs_m115
              ·
                have heq : hs = -114 := by omega
                subst heq; exact verify_hs_m114
        ·
          by_cases h : hs < -109
          ·
            by_cases h : hs < -111
            ·
              by_cases h : hs < -112
              ·
                have heq : hs = -113 := by omega
                subst heq; exact verify_hs_m113
              ·
                have heq : hs = -112 := by omega
                subst heq; exact verify_hs_m112
            ·
              by_cases h : hs < -110
              ·
                have heq : hs = -111 := by omega
                subst heq; exact verify_hs_m111
              ·
                have heq : hs = -110 := by omega
                subst heq; exact verify_hs_m110
          ·
            by_cases h : hs < -107
            ·
              by_cases h : hs < -108
              ·
                have heq : hs = -109 := by omega
                subst heq; exact verify_hs_m109
              ·
                have heq : hs = -108 := by omega
                subst heq; exact verify_hs_m108
            ·
              by_cases h : hs < -106
              ·
                have heq : hs = -107 := by omega
                subst heq; exact verify_hs_m107
              ·
                have heq : hs = -106 := by omega
                subst heq; exact verify_hs_m106
      ·
        by_cases h : hs < -98
        ·
          by_cases h : hs < -102
          ·
            by_cases h : hs < -104
            ·
              have heq : hs = -105 := by omega
              subst heq; exact verify_hs_m105
            ·
              by_cases h : hs < -103
              ·
                have heq : hs = -104 := by omega
                subst heq; exact verify_hs_m104
              ·
                have heq : hs = -103 := by omega
                subst heq; exact verify_hs_m103
          ·
            by_cases h : hs < -100
            ·
              by_cases h : hs < -101
              ·
                have heq : hs = -102 := by omega
                subst heq; exact verify_hs_m102
              ·
                have heq : hs = -101 := by omega
                subst heq; exact verify_hs_m101
            ·
              by_cases h : hs < -99
              ·
                have heq : hs = -100 := by omega
                subst heq; exact verify_hs_m100
              ·
                have heq : hs = -99 := by omega
                subst heq; exact verify_hs_m99
        ·
          by_cases h : hs < -94
          ·
            by_cases h : hs < -96
            ·
              by_cases h : hs < -97
              ·
                have heq : hs = -98 := by omega
                subst heq; exact verify_hs_m98
              ·
                have heq : hs = -97 := by omega
                subst heq; exact verify_hs_m97
            ·
              by_cases h : hs < -95
              ·
                have heq : hs = -96 := by omega
                subst heq; exact verify_hs_m96
              ·
                have heq : hs = -95 := by omega
                subst heq; exact verify_hs_m95
          ·
            by_cases h : hs < -92
            ·
              by_cases h : hs < -93
              ·
                have heq : hs = -94 := by omega
                subst heq; exact verify_hs_m94
              ·
                have heq : hs = -93 := by omega
                subst heq; exact verify_hs_m93
            ·
              by_cases h : hs < -91
              ·
                have heq : hs = -92 := by omega
                subst heq; exact verify_hs_m92
              ·
                have heq : hs = -91 := by omega
                subst heq; exact verify_hs_m91
    ·
      by_cases h : hs < -75
      ·
        by_cases h : hs < -83
        ·
          by_cases h : hs < -87
          ·
            by_cases h : hs < -89
            ·
              have heq : hs = -90 := by omega
              subst heq; exact verify_hs_m90
            ·
              by_cases h : hs < -88
              ·
                have heq : hs = -89 := by omega
                subst heq; exact verify_hs_m89
              ·
                have heq : hs = -88 := by omega
                subst heq; exact verify_hs_m88
          ·
            by_cases h : hs < -85
            ·
              by_cases h : hs < -86
              ·
                have heq : hs = -87 := by omega
                subst heq; exact verify_hs_m87
              ·
                have heq : hs = -86 := by omega
                subst heq; exact verify_hs_m86
            ·
              by_cases h : hs < -84
              ·
                have heq : hs = -85 := by omega
                subst heq; exact verify_hs_m85
              ·
                have heq : hs = -84 := by omega
                subst heq; exact verify_hs_m84
        ·
          by_cases h : hs < -79
          ·
            by_cases h : hs < -81
            ·
              by_cases h : hs < -82
              ·
                have heq : hs = -83 := by omega
                subst heq; exact verify_hs_m83
              ·
                have heq : hs = -82 := by omega
                subst heq; exact verify_hs_m82
            ·
              by_cases h : hs < -80
              ·
                have heq : hs = -81 := by omega
                subst heq; exact verify_hs_m81
              ·
                have heq : hs = -80 := by omega
                subst heq; exact verify_hs_m80
          ·
            by_cases h : hs < -77
            ·
              by_cases h : hs < -78
              ·
                have heq : hs = -79 := by omega
                subst heq; exact verify_hs_m79
              ·
                have heq : hs = -78 := by omega
                subst heq; exact verify_hs_m78
            ·
              by_cases h : hs < -76
              ·
                have heq : hs = -77 := by omega
                subst heq; exact verify_hs_m77
              ·
                have heq : hs = -76 := by omega
                subst heq; exact verify_hs_m76
      ·
        by_cases h : hs < -68
        ·
          by_cases h : hs < -72
          ·
            by_cases h : hs < -74
            ·
              have heq : hs = -75 := by omega
              subst heq; exact verify_hs_m75
            ·
              by_cases h : hs < -73
              ·
                have heq : hs = -74 := by omega
                subst heq; exact verify_hs_m74
              ·
                have heq : hs = -73 := by omega
                subst heq; exact verify_hs_m73
          ·
            by_cases h : hs < -70
            ·
              by_cases h : hs < -71
              ·
                have heq : hs = -72 := by omega
                subst heq; exact verify_hs_m72
              ·
                have heq : hs = -71 := by omega
                subst heq; exact verify_hs_m71
            ·
              by_cases h : hs < -69
              ·
                have heq : hs = -70 := by omega
                subst heq; exact verify_hs_m70
              ·
                have heq : hs = -69 := by omega
                subst heq; exact verify_hs_m69
        ·
          by_cases h : hs < -64
          ·
            by_cases h : hs < -66
            ·
              by_cases h : hs < -67
              ·
                have heq : hs = -68 := by omega
                subst heq; exact verify_hs_m68
              ·
                have heq : hs = -67 := by omega
                subst heq; exact verify_hs_m67
            ·
              by_cases h : hs < -65
              ·
                have heq : hs = -66 := by omega
                subst heq; exact verify_hs_m66
              ·
                have heq : hs = -65 := by omega
                subst heq; exact verify_hs_m65
          ·
            by_cases h : hs < -62
            ·
              by_cases h : hs < -63
              ·
                have heq : hs = -64 := by omega
                subst heq; exact verify_hs_m64
              ·
                have heq : hs = -63 := by omega
                subst heq; exact verify_hs_m63
            ·
              by_cases h : hs < -61
              ·
                have heq : hs = -62 := by omega
                subst heq; exact verify_hs_m62
              ·
                have heq : hs = -61 := by omega
                subst heq; exact verify_hs_m61
  ·
    by_cases h : hs < -30
    ·
      by_cases h : hs < -45
      ·
        by_cases h : hs < -53
        ·
          by_cases h : hs < -57
          ·
            by_cases h : hs < -59
            ·
              have heq : hs = -60 := by omega
              subst heq; exact verify_hs_m60
            ·
              by_cases h : hs < -58
              ·
                have heq : hs = -59 := by omega
                subst heq; exact verify_hs_m59
              ·
                have heq : hs = -58 := by omega
                subst heq; exact verify_hs_m58
          ·
            by_cases h : hs < -55
            ·
              by_cases h : hs < -56
              ·
                have heq : hs = -57 := by omega
                subst heq; exact verify_hs_m57
              ·
                have heq : hs = -56 := by omega
                subst heq; exact verify_hs_m56
            ·
              by_cases h : hs < -54
              ·
                have heq : hs = -55 := by omega
                subst heq; exact verify_hs_m55
              ·
                have heq : hs = -54 := by omega
                subst heq; exact verify_hs_m54
        ·
          by_cases h : hs < -49
          ·
            by_cases h : hs < -51
            ·
              by_cases h : hs < -52
              ·
                have heq : hs = -53 := by omega
                subst heq; exact verify_hs_m53
              ·
                have heq : hs = -52 := by omega
                subst heq; exact verify_hs_m52
            ·
              by_cases h : hs < -50
              ·
                have heq : hs = -51 := by omega
                subst heq; exact verify_hs_m51
              ·
                have heq : hs = -50 := by omega
                subst heq; exact verify_hs_m50
          ·
            by_cases h : hs < -47
            ·
              by_cases h : hs < -48
              ·
                have heq : hs = -49 := by omega
                subst heq; exact verify_hs_m49
              ·
                have heq : hs = -48 := by omega
                subst heq; exact verify_hs_m48
            ·
              by_cases h : hs < -46
              ·
                have heq : hs = -47 := by omega
                subst heq; exact verify_hs_m47
              ·
                have heq : hs = -46 := by omega
                subst heq; exact verify_hs_m46
      ·
        by_cases h : hs < -38
        ·
          by_cases h : hs < -42
          ·
            by_cases h : hs < -44
            ·
              have heq : hs = -45 := by omega
              subst heq; exact verify_hs_m45
            ·
              by_cases h : hs < -43
              ·
                have heq : hs = -44 := by omega
                subst heq; exact verify_hs_m44
              ·
                have heq : hs = -43 := by omega
                subst heq; exact verify_hs_m43
          ·
            by_cases h : hs < -40
            ·
              by_cases h : hs < -41
              ·
                have heq : hs = -42 := by omega
                subst heq; exact verify_hs_m42
              ·
                have heq : hs = -41 := by omega
                subst heq; exact verify_hs_m41
            ·
              by_cases h : hs < -39
              ·
                have heq : hs = -40 := by omega
                subst heq; exact verify_hs_m40
              ·
                have heq : hs = -39 := by omega
                subst heq; exact verify_hs_m39
        ·
          by_cases h : hs < -34
          ·
            by_cases h : hs < -36
            ·
              by_cases h : hs < -37
              ·
                have heq : hs = -38 := by omega
                subst heq; exact verify_hs_m38
              ·
                have heq : hs = -37 := by omega
                subst heq; exact verify_hs_m37
            ·
              by_cases h : hs < -35
              ·
                have heq : hs = -36 := by omega
                subst heq; exact verify_hs_m36
              ·
                have heq : hs = -35 := by omega
                subst heq; exact verify_hs_m35
          ·
            by_cases h : hs < -32
            ·
              by_cases h : hs < -33
              ·
                have heq : hs = -34 := by omega
                subst heq; exact verify_hs_m34
              ·
                have heq : hs = -33 := by omega
                subst heq; exact verify_hs_m33
            ·
              by_cases h : hs < -31
              ·
                have heq : hs = -32 := by omega
                subst heq; exact verify_hs_m32
              ·
                have heq : hs = -31 := by omega
                subst heq; exact verify_hs_m31
    ·
      by_cases h : hs < -15
      ·
        by_cases h : hs < -23
        ·
          by_cases h : hs < -27
          ·
            by_cases h : hs < -29
            ·
              have heq : hs = -30 := by omega
              subst heq; exact verify_hs_m30
            ·
              by_cases h : hs < -28
              ·
                have heq : hs = -29 := by omega
                subst heq; exact verify_hs_m29
              ·
                have heq : hs = -28 := by omega
                subst heq; exact verify_hs_m28
          ·
            by_cases h : hs < -25
            ·
              by_cases h : hs < -26
              ·
                have heq : hs = -27 := by omega
                subst heq; exact verify_hs_m27
              ·
                have heq : hs = -26 := by omega
                subst heq; exact verify_hs_m26
            ·
              by_cases h : hs < -24
              ·
                have heq : hs = -25 := by omega
                subst heq; exact verify_hs_m25
              ·
                have heq : hs = -24 := by omega
                subst heq; exact verify_hs_m24
        ·
          by_cases h : hs < -19
          ·
            by_cases h : hs < -21
            ·
              by_cases h : hs < -22
              ·
                have heq : hs = -23 := by omega
                subst heq; exact verify_hs_m23
              ·
                have heq : hs = -22 := by omega
                subst heq; exact verify_hs_m22
            ·
              by_cases h : hs < -20
              ·
                have heq : hs = -21 := by omega
                subst heq; exact verify_hs_m21
              ·
                have heq : hs = -20 := by omega
                subst heq; exact verify_hs_m20
          ·
            by_cases h : hs < -17
            ·
              by_cases h : hs < -18
              ·
                have heq : hs = -19 := by omega
                subst heq; exact verify_hs_m19
              ·
                have heq : hs = -18 := by omega
                subst heq; exact verify_hs_m18
            ·
              by_cases h : hs < -16
              ·
                have heq : hs = -17 := by omega
                subst heq; exact verify_hs_m17
              ·
                have heq : hs = -16 := by omega
                subst heq; exact verify_hs_m16
      ·
        by_cases h : hs < -8
        ·
          by_cases h : hs < -12
          ·
            by_cases h : hs < -14
            ·
              have heq : hs = -15 := by omega
              subst heq; exact verify_hs_m15
            ·
              by_cases h : hs < -13
              ·
                have heq : hs = -14 := by omega
                subst heq; exact verify_hs_m14
              ·
                have heq : hs = -13 := by omega
                subst heq; exact verify_hs_m13
          ·
            by_cases h : hs < -10
            ·
              by_cases h : hs < -11
              ·
                have heq : hs = -12 := by omega
                subst heq; exact verify_hs_m12
              ·
                have heq : hs = -11 := by omega
                subst heq; exact verify_hs_m11
            ·
              by_cases h : hs < -9
              ·
                have heq : hs = -10 := by omega
                subst heq; exact verify_hs_m10
              ·
                have heq : hs = -9 := by omega
                subst heq; exact verify_hs_m9
        ·
          by_cases h : hs < -4
          ·
            by_cases h : hs < -6
            ·
              by_cases h : hs < -7
              ·
                have heq : hs = -8 := by omega
                subst heq; exact verify_hs_m8
              ·
                have heq : hs = -7 := by omega
                subst heq; exact verify_hs_m7
            ·
              by_cases h : hs < -5
              ·
                have heq : hs = -6 := by omega
                subst heq; exact verify_hs_m6
              ·
                have heq : hs = -5 := by omega
                subst heq; exact verify_hs_m5
          ·
            by_cases h : hs < -2
            ·
              by_cases h : hs < -3
              ·
                have heq : hs = -4 := by omega
                subst heq; exact verify_hs_m4
              ·
                have heq : hs = -3 := by omega
                subst heq; exact verify_hs_m3
            ·
              by_cases h : hs < -1
              ·
                have heq : hs = -2 := by omega
                subst heq; exact verify_hs_m2
              ·
                have heq : hs = -1 := by omega
                subst heq; exact verify_hs_m1

theorem checkForSCert_all (hs : ℤ) (hlo : -120 ≤ hs) (hhi : hs ≤ 120) (hne : hs ≠ 0) :
    ∃ c, checkForSCert hs c = true := by
  by_cases hpos : 0 < hs
  · exact verify_hs_pos hs (by omega) hhi
  · exact verify_hs_neg hs hlo (by omega)

end Gk05
