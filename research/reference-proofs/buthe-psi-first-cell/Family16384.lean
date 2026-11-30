import DiagPilot16384
import Diag16384Part001
import Diag16384Part002
import Diag16384Part003
import Diag16384Part004
import Diag16384Part005
import Diag16384Part006
import TruePrefix
namespace ButheAnchor.Seven.Family16384
private theorem s0_1 : Span (fun j => ValidRow (16384*j)) 1 2 := by
  intro j a b
  obtain rfl : j=1 := by omega
  exact DiagPilot16384.r16384
private theorem s1_2 : Span (fun j => ValidRow (16384*j)) 2 3 := by
  intro j a b
  obtain rfl : j=2 := by omega
  exact Diag16384Part001.r32768
private theorem s2_3 : Span (fun j => ValidRow (16384*j)) 3 4 := by
  intro j a b
  obtain rfl : j=3 := by omega
  exact Diag16384Part001.r49152
private theorem s1_3 : Span (fun j => ValidRow (16384*j)) 2 4 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=2) (cut:=3) (hi:=4) s1_2 s2_3
private theorem s0_3 : Span (fun j => ValidRow (16384*j)) 1 4 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=1) (cut:=2) (hi:=4) s0_1 s1_3
private theorem s3_4 : Span (fun j => ValidRow (16384*j)) 4 5 := by
  intro j a b
  obtain rfl : j=4 := by omega
  exact Diag16384Part001.r65536
private theorem s4_5 : Span (fun j => ValidRow (16384*j)) 5 6 := by
  intro j a b
  obtain rfl : j=5 := by omega
  exact Diag16384Part001.r81920
private theorem s3_5 : Span (fun j => ValidRow (16384*j)) 4 6 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=4) (cut:=5) (hi:=6) s3_4 s4_5
private theorem s5_6 : Span (fun j => ValidRow (16384*j)) 6 7 := by
  intro j a b
  obtain rfl : j=6 := by omega
  exact Diag16384Part002.r98304
private theorem s6_7 : Span (fun j => ValidRow (16384*j)) 7 8 := by
  intro j a b
  obtain rfl : j=7 := by omega
  exact Diag16384Part002.r114688
private theorem s5_7 : Span (fun j => ValidRow (16384*j)) 6 8 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=6) (cut:=7) (hi:=8) s5_6 s6_7
private theorem s3_7 : Span (fun j => ValidRow (16384*j)) 4 8 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=4) (cut:=6) (hi:=8) s3_5 s5_7
private theorem s0_7 : Span (fun j => ValidRow (16384*j)) 1 8 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=1) (cut:=4) (hi:=8) s0_3 s3_7
private theorem s7_8 : Span (fun j => ValidRow (16384*j)) 8 9 := by
  intro j a b
  obtain rfl : j=8 := by omega
  exact Diag16384Part002.r131072
private theorem s8_9 : Span (fun j => ValidRow (16384*j)) 9 10 := by
  intro j a b
  obtain rfl : j=9 := by omega
  exact Diag16384Part002.r147456
private theorem s7_9 : Span (fun j => ValidRow (16384*j)) 8 10 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=8) (cut:=9) (hi:=10) s7_8 s8_9
private theorem s9_10 : Span (fun j => ValidRow (16384*j)) 10 11 := by
  intro j a b
  obtain rfl : j=10 := by omega
  exact Diag16384Part002.r163840
private theorem s10_11 : Span (fun j => ValidRow (16384*j)) 11 12 := by
  intro j a b
  obtain rfl : j=11 := by omega
  exact Diag16384Part002.r180224
private theorem s9_11 : Span (fun j => ValidRow (16384*j)) 10 12 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=10) (cut:=11) (hi:=12) s9_10 s10_11
private theorem s7_11 : Span (fun j => ValidRow (16384*j)) 8 12 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=8) (cut:=10) (hi:=12) s7_9 s9_11
private theorem s11_12 : Span (fun j => ValidRow (16384*j)) 12 13 := by
  intro j a b
  obtain rfl : j=12 := by omega
  exact Diag16384Part002.r196608
private theorem s12_13 : Span (fun j => ValidRow (16384*j)) 13 14 := by
  intro j a b
  obtain rfl : j=13 := by omega
  exact Diag16384Part003.r212992
private theorem s11_13 : Span (fun j => ValidRow (16384*j)) 12 14 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=12) (cut:=13) (hi:=14) s11_12 s12_13
private theorem s13_14 : Span (fun j => ValidRow (16384*j)) 14 15 := by
  intro j a b
  obtain rfl : j=14 := by omega
  exact Diag16384Part003.r229376
private theorem s14_15 : Span (fun j => ValidRow (16384*j)) 15 16 := by
  intro j a b
  obtain rfl : j=15 := by omega
  exact Diag16384Part003.r245760
private theorem s13_15 : Span (fun j => ValidRow (16384*j)) 14 16 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=14) (cut:=15) (hi:=16) s13_14 s14_15
private theorem s11_15 : Span (fun j => ValidRow (16384*j)) 12 16 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=12) (cut:=14) (hi:=16) s11_13 s13_15
private theorem s7_15 : Span (fun j => ValidRow (16384*j)) 8 16 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=8) (cut:=12) (hi:=16) s7_11 s11_15
private theorem s0_15 : Span (fun j => ValidRow (16384*j)) 1 16 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=1) (cut:=8) (hi:=16) s0_7 s7_15
private theorem s15_16 : Span (fun j => ValidRow (16384*j)) 16 17 := by
  intro j a b
  obtain rfl : j=16 := by omega
  exact Diag16384Part003.r262144
private theorem s16_17 : Span (fun j => ValidRow (16384*j)) 17 18 := by
  intro j a b
  obtain rfl : j=17 := by omega
  exact Diag16384Part003.r278528
private theorem s17_18 : Span (fun j => ValidRow (16384*j)) 18 19 := by
  intro j a b
  obtain rfl : j=18 := by omega
  exact Diag16384Part003.r294912
private theorem s16_18 : Span (fun j => ValidRow (16384*j)) 17 19 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=17) (cut:=18) (hi:=19) s16_17 s17_18
private theorem s15_18 : Span (fun j => ValidRow (16384*j)) 16 19 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=16) (cut:=17) (hi:=19) s15_16 s16_18
private theorem s18_19 : Span (fun j => ValidRow (16384*j)) 19 20 := by
  intro j a b
  obtain rfl : j=19 := by omega
  exact Diag16384Part003.r311296
private theorem s19_20 : Span (fun j => ValidRow (16384*j)) 20 21 := by
  intro j a b
  obtain rfl : j=20 := by omega
  exact Diag16384Part003.r327680
private theorem s18_20 : Span (fun j => ValidRow (16384*j)) 19 21 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=19) (cut:=20) (hi:=21) s18_19 s19_20
private theorem s20_21 : Span (fun j => ValidRow (16384*j)) 21 22 := by
  intro j a b
  obtain rfl : j=21 := by omega
  exact Diag16384Part003.r344064
private theorem s21_22 : Span (fun j => ValidRow (16384*j)) 22 23 := by
  intro j a b
  obtain rfl : j=22 := by omega
  exact Diag16384Part003.r360448
private theorem s20_22 : Span (fun j => ValidRow (16384*j)) 21 23 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=21) (cut:=22) (hi:=23) s20_21 s21_22
private theorem s18_22 : Span (fun j => ValidRow (16384*j)) 19 23 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=19) (cut:=21) (hi:=23) s18_20 s20_22
private theorem s15_22 : Span (fun j => ValidRow (16384*j)) 16 23 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=16) (cut:=19) (hi:=23) s15_18 s18_22
private theorem s22_23 : Span (fun j => ValidRow (16384*j)) 23 24 := by
  intro j a b
  obtain rfl : j=23 := by omega
  exact Diag16384Part004.r376832
private theorem s23_24 : Span (fun j => ValidRow (16384*j)) 24 25 := by
  intro j a b
  obtain rfl : j=24 := by omega
  exact Diag16384Part004.r393216
private theorem s22_24 : Span (fun j => ValidRow (16384*j)) 23 25 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=23) (cut:=24) (hi:=25) s22_23 s23_24
private theorem s24_25 : Span (fun j => ValidRow (16384*j)) 25 26 := by
  intro j a b
  obtain rfl : j=25 := by omega
  exact Diag16384Part004.r409600
private theorem s25_26 : Span (fun j => ValidRow (16384*j)) 26 27 := by
  intro j a b
  obtain rfl : j=26 := by omega
  exact Diag16384Part004.r425984
private theorem s24_26 : Span (fun j => ValidRow (16384*j)) 25 27 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=25) (cut:=26) (hi:=27) s24_25 s25_26
private theorem s22_26 : Span (fun j => ValidRow (16384*j)) 23 27 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=23) (cut:=25) (hi:=27) s22_24 s24_26
private theorem s26_27 : Span (fun j => ValidRow (16384*j)) 27 28 := by
  intro j a b
  obtain rfl : j=27 := by omega
  exact Diag16384Part004.r442368
private theorem s27_28 : Span (fun j => ValidRow (16384*j)) 28 29 := by
  intro j a b
  obtain rfl : j=28 := by omega
  exact Diag16384Part004.r458752
private theorem s26_28 : Span (fun j => ValidRow (16384*j)) 27 29 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=27) (cut:=28) (hi:=29) s26_27 s27_28
private theorem s28_29 : Span (fun j => ValidRow (16384*j)) 29 30 := by
  intro j a b
  obtain rfl : j=29 := by omega
  exact Diag16384Part004.r475136
private theorem s29_30 : Span (fun j => ValidRow (16384*j)) 30 31 := by
  intro j a b
  obtain rfl : j=30 := by omega
  exact Diag16384Part004.r491520
private theorem s28_30 : Span (fun j => ValidRow (16384*j)) 29 31 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=29) (cut:=30) (hi:=31) s28_29 s29_30
private theorem s26_30 : Span (fun j => ValidRow (16384*j)) 27 31 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=27) (cut:=29) (hi:=31) s26_28 s28_30
private theorem s22_30 : Span (fun j => ValidRow (16384*j)) 23 31 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=23) (cut:=27) (hi:=31) s22_26 s26_30
private theorem s15_30 : Span (fun j => ValidRow (16384*j)) 16 31 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=16) (cut:=23) (hi:=31) s15_22 s22_30
private theorem s0_30 : Span (fun j => ValidRow (16384*j)) 1 31 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=1) (cut:=16) (hi:=31) s0_15 s15_30
private theorem s30_31 : Span (fun j => ValidRow (16384*j)) 31 32 := by
  intro j a b
  obtain rfl : j=31 := by omega
  exact Diag16384Part004.r507904
private theorem s31_32 : Span (fun j => ValidRow (16384*j)) 32 33 := by
  intro j a b
  obtain rfl : j=32 := by omega
  exact Diag16384Part004.r524288
private theorem s32_33 : Span (fun j => ValidRow (16384*j)) 33 34 := by
  intro j a b
  obtain rfl : j=33 := by omega
  exact Diag16384Part004.r540672
private theorem s31_33 : Span (fun j => ValidRow (16384*j)) 32 34 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=32) (cut:=33) (hi:=34) s31_32 s32_33
private theorem s30_33 : Span (fun j => ValidRow (16384*j)) 31 34 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=31) (cut:=32) (hi:=34) s30_31 s31_33
private theorem s33_34 : Span (fun j => ValidRow (16384*j)) 34 35 := by
  intro j a b
  obtain rfl : j=34 := by omega
  exact Diag16384Part004.r557056
private theorem s34_35 : Span (fun j => ValidRow (16384*j)) 35 36 := by
  intro j a b
  obtain rfl : j=35 := by omega
  exact Diag16384Part004.r573440
private theorem s33_35 : Span (fun j => ValidRow (16384*j)) 34 36 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=34) (cut:=35) (hi:=36) s33_34 s34_35
private theorem s35_36 : Span (fun j => ValidRow (16384*j)) 36 37 := by
  intro j a b
  obtain rfl : j=36 := by omega
  exact Diag16384Part005.r589824
private theorem s36_37 : Span (fun j => ValidRow (16384*j)) 37 38 := by
  intro j a b
  obtain rfl : j=37 := by omega
  exact Diag16384Part005.r606208
private theorem s35_37 : Span (fun j => ValidRow (16384*j)) 36 38 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=36) (cut:=37) (hi:=38) s35_36 s36_37
private theorem s33_37 : Span (fun j => ValidRow (16384*j)) 34 38 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=34) (cut:=36) (hi:=38) s33_35 s35_37
private theorem s30_37 : Span (fun j => ValidRow (16384*j)) 31 38 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=31) (cut:=34) (hi:=38) s30_33 s33_37
private theorem s37_38 : Span (fun j => ValidRow (16384*j)) 38 39 := by
  intro j a b
  obtain rfl : j=38 := by omega
  exact Diag16384Part005.r622592
private theorem s38_39 : Span (fun j => ValidRow (16384*j)) 39 40 := by
  intro j a b
  obtain rfl : j=39 := by omega
  exact Diag16384Part005.r638976
private theorem s37_39 : Span (fun j => ValidRow (16384*j)) 38 40 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=38) (cut:=39) (hi:=40) s37_38 s38_39
private theorem s39_40 : Span (fun j => ValidRow (16384*j)) 40 41 := by
  intro j a b
  obtain rfl : j=40 := by omega
  exact Diag16384Part005.r655360
private theorem s40_41 : Span (fun j => ValidRow (16384*j)) 41 42 := by
  intro j a b
  obtain rfl : j=41 := by omega
  exact Diag16384Part005.r671744
private theorem s39_41 : Span (fun j => ValidRow (16384*j)) 40 42 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=40) (cut:=41) (hi:=42) s39_40 s40_41
private theorem s37_41 : Span (fun j => ValidRow (16384*j)) 38 42 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=38) (cut:=40) (hi:=42) s37_39 s39_41
private theorem s41_42 : Span (fun j => ValidRow (16384*j)) 42 43 := by
  intro j a b
  obtain rfl : j=42 := by omega
  exact Diag16384Part005.r688128
private theorem s42_43 : Span (fun j => ValidRow (16384*j)) 43 44 := by
  intro j a b
  obtain rfl : j=43 := by omega
  exact Diag16384Part005.r704512
private theorem s41_43 : Span (fun j => ValidRow (16384*j)) 42 44 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=42) (cut:=43) (hi:=44) s41_42 s42_43
private theorem s43_44 : Span (fun j => ValidRow (16384*j)) 44 45 := by
  intro j a b
  obtain rfl : j=44 := by omega
  exact Diag16384Part005.r720896
private theorem s44_45 : Span (fun j => ValidRow (16384*j)) 45 46 := by
  intro j a b
  obtain rfl : j=45 := by omega
  exact Diag16384Part005.r737280
private theorem s43_45 : Span (fun j => ValidRow (16384*j)) 44 46 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=44) (cut:=45) (hi:=46) s43_44 s44_45
private theorem s41_45 : Span (fun j => ValidRow (16384*j)) 42 46 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=42) (cut:=44) (hi:=46) s41_43 s43_45
private theorem s37_45 : Span (fun j => ValidRow (16384*j)) 38 46 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=38) (cut:=42) (hi:=46) s37_41 s41_45
private theorem s30_45 : Span (fun j => ValidRow (16384*j)) 31 46 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=31) (cut:=38) (hi:=46) s30_37 s37_45
private theorem s45_46 : Span (fun j => ValidRow (16384*j)) 46 47 := by
  intro j a b
  obtain rfl : j=46 := by omega
  exact Diag16384Part005.r753664
private theorem s46_47 : Span (fun j => ValidRow (16384*j)) 47 48 := by
  intro j a b
  obtain rfl : j=47 := by omega
  exact Diag16384Part005.r770048
private theorem s45_47 : Span (fun j => ValidRow (16384*j)) 46 48 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=46) (cut:=47) (hi:=48) s45_46 s46_47
private theorem s47_48 : Span (fun j => ValidRow (16384*j)) 48 49 := by
  intro j a b
  obtain rfl : j=48 := by omega
  exact Diag16384Part005.r786432
private theorem s48_49 : Span (fun j => ValidRow (16384*j)) 49 50 := by
  intro j a b
  obtain rfl : j=49 := by omega
  exact Diag16384Part005.r802816
private theorem s47_49 : Span (fun j => ValidRow (16384*j)) 48 50 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=48) (cut:=49) (hi:=50) s47_48 s48_49
private theorem s45_49 : Span (fun j => ValidRow (16384*j)) 46 50 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=46) (cut:=48) (hi:=50) s45_47 s47_49
private theorem s49_50 : Span (fun j => ValidRow (16384*j)) 50 51 := by
  intro j a b
  obtain rfl : j=50 := by omega
  exact Diag16384Part005.r819200
private theorem s50_51 : Span (fun j => ValidRow (16384*j)) 51 52 := by
  intro j a b
  obtain rfl : j=51 := by omega
  exact Diag16384Part005.r835584
private theorem s49_51 : Span (fun j => ValidRow (16384*j)) 50 52 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=50) (cut:=51) (hi:=52) s49_50 s50_51
private theorem s51_52 : Span (fun j => ValidRow (16384*j)) 52 53 := by
  intro j a b
  obtain rfl : j=52 := by omega
  exact Diag16384Part006.r851968
private theorem s52_53 : Span (fun j => ValidRow (16384*j)) 53 54 := by
  intro j a b
  obtain rfl : j=53 := by omega
  exact Diag16384Part006.r868352
private theorem s51_53 : Span (fun j => ValidRow (16384*j)) 52 54 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=52) (cut:=53) (hi:=54) s51_52 s52_53
private theorem s49_53 : Span (fun j => ValidRow (16384*j)) 50 54 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=50) (cut:=52) (hi:=54) s49_51 s51_53
private theorem s45_53 : Span (fun j => ValidRow (16384*j)) 46 54 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=46) (cut:=50) (hi:=54) s45_49 s49_53
private theorem s53_54 : Span (fun j => ValidRow (16384*j)) 54 55 := by
  intro j a b
  obtain rfl : j=54 := by omega
  exact Diag16384Part006.r884736
private theorem s54_55 : Span (fun j => ValidRow (16384*j)) 55 56 := by
  intro j a b
  obtain rfl : j=55 := by omega
  exact Diag16384Part006.r901120
private theorem s53_55 : Span (fun j => ValidRow (16384*j)) 54 56 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=54) (cut:=55) (hi:=56) s53_54 s54_55
private theorem s55_56 : Span (fun j => ValidRow (16384*j)) 56 57 := by
  intro j a b
  obtain rfl : j=56 := by omega
  exact Diag16384Part006.r917504
private theorem s56_57 : Span (fun j => ValidRow (16384*j)) 57 58 := by
  intro j a b
  obtain rfl : j=57 := by omega
  exact Diag16384Part006.r933888
private theorem s55_57 : Span (fun j => ValidRow (16384*j)) 56 58 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=56) (cut:=57) (hi:=58) s55_56 s56_57
private theorem s53_57 : Span (fun j => ValidRow (16384*j)) 54 58 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=54) (cut:=56) (hi:=58) s53_55 s55_57
private theorem s57_58 : Span (fun j => ValidRow (16384*j)) 58 59 := by
  intro j a b
  obtain rfl : j=58 := by omega
  exact Diag16384Part006.r950272
private theorem s58_59 : Span (fun j => ValidRow (16384*j)) 59 60 := by
  intro j a b
  obtain rfl : j=59 := by omega
  exact Diag16384Part006.r966656
private theorem s57_59 : Span (fun j => ValidRow (16384*j)) 58 60 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=58) (cut:=59) (hi:=60) s57_58 s58_59
private theorem s59_60 : Span (fun j => ValidRow (16384*j)) 60 61 := by
  intro j a b
  obtain rfl : j=60 := by omega
  exact Diag16384Part006.r983040
private theorem s60_61 : Span (fun j => ValidRow (16384*j)) 61 62 := by
  intro j a b
  obtain rfl : j=61 := by omega
  exact Diag16384Part006.r999424
private theorem s59_61 : Span (fun j => ValidRow (16384*j)) 60 62 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=60) (cut:=61) (hi:=62) s59_60 s60_61
private theorem s57_61 : Span (fun j => ValidRow (16384*j)) 58 62 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=58) (cut:=60) (hi:=62) s57_59 s59_61
private theorem s53_61 : Span (fun j => ValidRow (16384*j)) 54 62 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=54) (cut:=58) (hi:=62) s53_57 s57_61
private theorem s45_61 : Span (fun j => ValidRow (16384*j)) 46 62 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=46) (cut:=54) (hi:=62) s45_53 s53_61
private theorem s30_61 : Span (fun j => ValidRow (16384*j)) 31 62 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=31) (cut:=46) (hi:=62) s30_45 s45_61
private theorem s0_61 : Span (fun j => ValidRow (16384*j)) 1 62 := span_join (p:=fun j => ValidRow (16384*j)) (lo:=1) (cut:=31) (hi:=62) s0_30 s30_61
theorem family {j : ℕ} (h : 0 < j) (b : 16384*j ≤ R) : TrueAt (16384*j) :=
  family_sound (by decide : 0 < 16384) (fun _ hn => smallValue_correct hn) muValue_correct
    (fun k lo hi => s0_61 k lo (by dsimp [R] at hi; omega)) h b
theorem largest : mertens 61035156 = 1341 := by
  have h := family (j:=1) (by decide) (by decide);
  exact h.symm.trans (by decide +kernel : largeValue (16384*1) = 1341)
end ButheAnchor.Seven.Family16384
