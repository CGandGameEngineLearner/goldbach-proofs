module
public import RectOps
namespace ButheNumeric.Rect.RectHead8Part03
private theorem s0_1 : Sum (candidate 8) 98305 192 (-36538) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 8) 98497 192 (-40312) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 8) 98305 384 (-76850) := join (a:=98305) (n:=192) (m:=192) (z:=(-36538)) (w:=(-40312)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 8) 98689 192 (-27954) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 8) 98881 192 (-30040) := checked (by decide +kernel)
private theorem s2_4 : Sum (candidate 8) 98689 384 (-57994) := join (a:=98689) (n:=192) (m:=192) (z:=(-27954)) (w:=(-30040)) s2_3 s3_4
private theorem s0_4 : Sum (candidate 8) 98305 768 (-134844) := join (a:=98305) (n:=384) (m:=384) (z:=(-76850)) (w:=(-57994)) s0_2 s2_4
private theorem s4_5 : Sum (candidate 8) 99073 192 (-22648) := checked (by decide +kernel)
private theorem s5_6 : Sum (candidate 8) 99265 192 (-16710) := checked (by decide +kernel)
private theorem s4_6 : Sum (candidate 8) 99073 384 (-39358) := join (a:=99073) (n:=192) (m:=192) (z:=(-22648)) (w:=(-16710)) s4_5 s5_6
private theorem s6_7 : Sum (candidate 8) 99457 192 (-12029) := checked (by decide +kernel)
private theorem s7_8 : Sum (candidate 8) 99649 192 (-9114) := checked (by decide +kernel)
private theorem s6_8 : Sum (candidate 8) 99457 384 (-21143) := join (a:=99457) (n:=192) (m:=192) (z:=(-12029)) (w:=(-9114)) s6_7 s7_8
private theorem s4_8 : Sum (candidate 8) 99073 768 (-60501) := join (a:=99073) (n:=384) (m:=384) (z:=(-39358)) (w:=(-21143)) s4_6 s6_8
private theorem s0_8 : Sum (candidate 8) 98305 1536 (-195345) := join (a:=98305) (n:=768) (m:=768) (z:=(-134844)) (w:=(-60501)) s0_4 s4_8
private theorem s8_9 : Sum (candidate 8) 99841 192 (-4319) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 8) 100033 192 423 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 8) 99841 384 (-3896) := join (a:=99841) (n:=192) (m:=192) (z:=(-4319)) (w:=423) s8_9 s9_10
private theorem s10_11 : Sum (candidate 8) 100225 192 5663 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 8) 100417 192 9958 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 8) 100225 384 15621 := join (a:=100225) (n:=192) (m:=192) (z:=5663) (w:=9958) s10_11 s11_12
private theorem s8_12 : Sum (candidate 8) 99841 768 11725 := join (a:=99841) (n:=384) (m:=384) (z:=(-3896)) (w:=15621) s8_10 s10_12
private theorem s12_13 : Sum (candidate 8) 100609 192 8200 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 8) 100801 192 10144 := checked (by decide +kernel)
private theorem s12_14 : Sum (candidate 8) 100609 384 18344 := join (a:=100609) (n:=192) (m:=192) (z:=8200) (w:=10144) s12_13 s13_14
private theorem s14_15 : Sum (candidate 8) 100993 192 13501 := checked (by decide +kernel)
private theorem s15_16 : Sum (candidate 8) 101185 192 (-1127) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 8) 101377 192 (-15996) := checked (by decide +kernel)
private theorem s15_17 : Sum (candidate 8) 101185 384 (-17123) := join (a:=101185) (n:=192) (m:=192) (z:=(-1127)) (w:=(-15996)) s15_16 s16_17
private theorem s14_17 : Sum (candidate 8) 100993 576 (-3622) := join (a:=100993) (n:=192) (m:=384) (z:=13501) (w:=(-17123)) s14_15 s15_17
private theorem s12_17 : Sum (candidate 8) 100609 960 14722 := join (a:=100609) (n:=384) (m:=576) (z:=18344) (w:=(-3622)) s12_14 s14_17
private theorem s8_17 : Sum (candidate 8) 99841 1728 26447 := join (a:=99841) (n:=768) (m:=960) (z:=11725) (w:=14722) s8_12 s12_17
private theorem s0_17 : Sum (candidate 8) 98305 3264 (-168898) := join (a:=98305) (n:=1536) (m:=1728) (z:=(-195345)) (w:=26447) s0_8 s8_17
private theorem s17_18 : Sum (candidate 8) 101569 192 (-11827) := checked (by decide +kernel)
private theorem s18_19 : Sum (candidate 8) 101761 192 (-14962) := checked (by decide +kernel)
private theorem s17_19 : Sum (candidate 8) 101569 384 (-26789) := join (a:=101569) (n:=192) (m:=192) (z:=(-11827)) (w:=(-14962)) s17_18 s18_19
private theorem s19_20 : Sum (candidate 8) 101953 192 (-10070) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 8) 102145 192 (-14304) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 8) 101953 384 (-24374) := join (a:=101953) (n:=192) (m:=192) (z:=(-10070)) (w:=(-14304)) s19_20 s20_21
private theorem s17_21 : Sum (candidate 8) 101569 768 (-51163) := join (a:=101569) (n:=384) (m:=384) (z:=(-26789)) (w:=(-24374)) s17_19 s19_21
private theorem s21_22 : Sum (candidate 8) 102337 192 (-20708) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 8) 102529 192 (-19894) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 8) 102337 384 (-40602) := join (a:=102337) (n:=192) (m:=192) (z:=(-20708)) (w:=(-19894)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 8) 102721 192 (-18857) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 8) 102913 192 (-10800) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 8) 103105 192 (-7375) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 8) 102913 384 (-18175) := join (a:=102913) (n:=192) (m:=192) (z:=(-10800)) (w:=(-7375)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 8) 102721 576 (-37032) := join (a:=102721) (n:=192) (m:=384) (z:=(-18857)) (w:=(-18175)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 8) 102337 960 (-77634) := join (a:=102337) (n:=384) (m:=576) (z:=(-40602)) (w:=(-37032)) s21_23 s23_26
private theorem s17_26 : Sum (candidate 8) 101569 1728 (-128797) := join (a:=101569) (n:=768) (m:=960) (z:=(-51163)) (w:=(-77634)) s17_21 s21_26
private theorem s26_27 : Sum (candidate 8) 103297 192 (-1935) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 8) 103489 192 (-8866) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 8) 103297 384 (-10801) := join (a:=103297) (n:=192) (m:=192) (z:=(-1935)) (w:=(-8866)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 8) 103681 192 (-18354) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 8) 103873 192 (-22645) := checked (by decide +kernel)
private theorem s28_30 : Sum (candidate 8) 103681 384 (-40999) := join (a:=103681) (n:=192) (m:=192) (z:=(-18354)) (w:=(-22645)) s28_29 s29_30
private theorem s26_30 : Sum (candidate 8) 103297 768 (-51800) := join (a:=103297) (n:=384) (m:=384) (z:=(-10801)) (w:=(-40999)) s26_28 s28_30
private theorem s30_31 : Sum (candidate 8) 104065 192 (-26798) := checked (by decide +kernel)
private theorem s31_32 : Sum (candidate 8) 104257 192 (-28233) := checked (by decide +kernel)
private theorem s30_32 : Sum (candidate 8) 104065 384 (-55031) := join (a:=104065) (n:=192) (m:=192) (z:=(-26798)) (w:=(-28233)) s30_31 s31_32
private theorem s32_33 : Sum (candidate 8) 104449 192 (-28405) := checked (by decide +kernel)
private theorem s33_34 : Sum (candidate 8) 104641 192 (-31960) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 8) 104833 192 (-29528) := checked (by decide +kernel)
private theorem s33_35 : Sum (candidate 8) 104641 384 (-61488) := join (a:=104641) (n:=192) (m:=192) (z:=(-31960)) (w:=(-29528)) s33_34 s34_35
private theorem s32_35 : Sum (candidate 8) 104449 576 (-89893) := join (a:=104449) (n:=192) (m:=384) (z:=(-28405)) (w:=(-61488)) s32_33 s33_35
private theorem s30_35 : Sum (candidate 8) 104065 960 (-144924) := join (a:=104065) (n:=384) (m:=576) (z:=(-55031)) (w:=(-89893)) s30_32 s32_35
private theorem s26_35 : Sum (candidate 8) 103297 1728 (-196724) := join (a:=103297) (n:=768) (m:=960) (z:=(-51800)) (w:=(-144924)) s26_30 s30_35
private theorem s17_35 : Sum (candidate 8) 101569 3456 (-325521) := join (a:=101569) (n:=1728) (m:=1728) (z:=(-128797)) (w:=(-196724)) s17_26 s26_35
private theorem s0_35 : Sum (candidate 8) 98305 6720 (-494419) := join (a:=98305) (n:=3264) (m:=3456) (z:=(-168898)) (w:=(-325521)) s0_17 s17_35
private theorem s35_36 : Sum (candidate 8) 105025 192 (-33217) := checked (by decide +kernel)
private theorem s36_37 : Sum (candidate 8) 105217 192 (-26778) := checked (by decide +kernel)
private theorem s35_37 : Sum (candidate 8) 105025 384 (-59995) := join (a:=105025) (n:=192) (m:=192) (z:=(-33217)) (w:=(-26778)) s35_36 s36_37
private theorem s37_38 : Sum (candidate 8) 105409 192 (-30199) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 8) 105601 192 (-24761) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 8) 105409 384 (-54960) := join (a:=105409) (n:=192) (m:=192) (z:=(-30199)) (w:=(-24761)) s37_38 s38_39
private theorem s35_39 : Sum (candidate 8) 105025 768 (-114955) := join (a:=105025) (n:=384) (m:=384) (z:=(-59995)) (w:=(-54960)) s35_37 s37_39
private theorem s39_40 : Sum (candidate 8) 105793 192 (-13225) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 8) 105985 192 (-1711) := checked (by decide +kernel)
private theorem s39_41 : Sum (candidate 8) 105793 384 (-14936) := join (a:=105793) (n:=192) (m:=192) (z:=(-13225)) (w:=(-1711)) s39_40 s40_41
private theorem s41_42 : Sum (candidate 8) 106177 192 1913 := checked (by decide +kernel)
private theorem s42_43 : Sum (candidate 8) 106369 192 2317 := checked (by decide +kernel)
private theorem s41_43 : Sum (candidate 8) 106177 384 4230 := join (a:=106177) (n:=192) (m:=192) (z:=1913) (w:=2317) s41_42 s42_43
private theorem s39_43 : Sum (candidate 8) 105793 768 (-10706) := join (a:=105793) (n:=384) (m:=384) (z:=(-14936)) (w:=4230) s39_41 s41_43
private theorem s35_43 : Sum (candidate 8) 105025 1536 (-125661) := join (a:=105025) (n:=768) (m:=768) (z:=(-114955)) (w:=(-10706)) s35_39 s39_43
private theorem s43_44 : Sum (candidate 8) 106561 192 (-6845) := checked (by decide +kernel)
private theorem s44_45 : Sum (candidate 8) 106753 192 (-11731) := checked (by decide +kernel)
private theorem s43_45 : Sum (candidate 8) 106561 384 (-18576) := join (a:=106561) (n:=192) (m:=192) (z:=(-6845)) (w:=(-11731)) s43_44 s44_45
private theorem s45_46 : Sum (candidate 8) 106945 192 (-9621) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 8) 107137 192 (-12744) := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 8) 106945 384 (-22365) := join (a:=106945) (n:=192) (m:=192) (z:=(-9621)) (w:=(-12744)) s45_46 s46_47
private theorem s43_47 : Sum (candidate 8) 106561 768 (-40941) := join (a:=106561) (n:=384) (m:=384) (z:=(-18576)) (w:=(-22365)) s43_45 s45_47
private theorem s47_48 : Sum (candidate 8) 107329 192 (-7239) := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 8) 107521 192 334 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 8) 107329 384 (-6905) := join (a:=107329) (n:=192) (m:=192) (z:=(-7239)) (w:=334) s47_48 s48_49
private theorem s49_50 : Sum (candidate 8) 107713 192 10352 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 8) 107905 192 12315 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 8) 108097 192 16415 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 8) 107905 384 28730 := join (a:=107905) (n:=192) (m:=192) (z:=12315) (w:=16415) s50_51 s51_52
private theorem s49_52 : Sum (candidate 8) 107713 576 39082 := join (a:=107713) (n:=192) (m:=384) (z:=10352) (w:=28730) s49_50 s50_52
private theorem s47_52 : Sum (candidate 8) 107329 960 32177 := join (a:=107329) (n:=384) (m:=576) (z:=(-6905)) (w:=39082) s47_49 s49_52
private theorem s43_52 : Sum (candidate 8) 106561 1728 (-8764) := join (a:=106561) (n:=768) (m:=960) (z:=(-40941)) (w:=32177) s43_47 s47_52
private theorem s35_52 : Sum (candidate 8) 105025 3264 (-134425) := join (a:=105025) (n:=1536) (m:=1728) (z:=(-125661)) (w:=(-8764)) s35_43 s43_52
private theorem s52_53 : Sum (candidate 8) 108289 192 15004 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 8) 108481 192 10127 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 8) 108289 384 25131 := join (a:=108289) (n:=192) (m:=192) (z:=15004) (w:=10127) s52_53 s53_54
private theorem s54_55 : Sum (candidate 8) 108673 192 11843 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 8) 108865 192 7919 := checked (by decide +kernel)
private theorem s54_56 : Sum (candidate 8) 108673 384 19762 := join (a:=108673) (n:=192) (m:=192) (z:=11843) (w:=7919) s54_55 s55_56
private theorem s52_56 : Sum (candidate 8) 108289 768 44893 := join (a:=108289) (n:=384) (m:=384) (z:=25131) (w:=19762) s52_54 s54_56
private theorem s56_57 : Sum (candidate 8) 109057 192 6891 := checked (by decide +kernel)
private theorem s57_58 : Sum (candidate 8) 109249 192 (-1119) := checked (by decide +kernel)
private theorem s56_58 : Sum (candidate 8) 109057 384 5772 := join (a:=109057) (n:=192) (m:=192) (z:=6891) (w:=(-1119)) s56_57 s57_58
private theorem s58_59 : Sum (candidate 8) 109441 192 (-1890) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 8) 109633 192 (-5827) := checked (by decide +kernel)
private theorem s60_61 : Sum (candidate 8) 109825 192 (-9398) := checked (by decide +kernel)
private theorem s59_61 : Sum (candidate 8) 109633 384 (-15225) := join (a:=109633) (n:=192) (m:=192) (z:=(-5827)) (w:=(-9398)) s59_60 s60_61
private theorem s58_61 : Sum (candidate 8) 109441 576 (-17115) := join (a:=109441) (n:=192) (m:=384) (z:=(-1890)) (w:=(-15225)) s58_59 s59_61
private theorem s56_61 : Sum (candidate 8) 109057 960 (-11343) := join (a:=109057) (n:=384) (m:=576) (z:=5772) (w:=(-17115)) s56_58 s58_61
private theorem s52_61 : Sum (candidate 8) 108289 1728 33550 := join (a:=108289) (n:=768) (m:=960) (z:=44893) (w:=(-11343)) s52_56 s56_61
private theorem s61_62 : Sum (candidate 8) 110017 192 (-6548) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 8) 110209 192 429 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 8) 110017 384 (-6119) := join (a:=110017) (n:=192) (m:=192) (z:=(-6548)) (w:=429) s61_62 s62_63
private theorem s63_64 : Sum (candidate 8) 110401 192 7878 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 8) 110593 192 12754 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 8) 110401 384 20632 := join (a:=110401) (n:=192) (m:=192) (z:=7878) (w:=12754) s63_64 s64_65
private theorem s61_65 : Sum (candidate 8) 110017 768 14513 := join (a:=110017) (n:=384) (m:=384) (z:=(-6119)) (w:=20632) s61_63 s63_65
private theorem s65_66 : Sum (candidate 8) 110785 192 11950 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 8) 110977 192 10737 := checked (by decide +kernel)
private theorem s65_67 : Sum (candidate 8) 110785 384 22687 := join (a:=110785) (n:=192) (m:=192) (z:=11950) (w:=10737) s65_66 s66_67
private theorem s67_68 : Sum (candidate 8) 111169 192 7880 := checked (by decide +kernel)
private theorem s68_69 : Sum (candidate 8) 111361 192 7737 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 8) 111553 192 6402 := checked (by decide +kernel)
private theorem s68_70 : Sum (candidate 8) 111361 384 14139 := join (a:=111361) (n:=192) (m:=192) (z:=7737) (w:=6402) s68_69 s69_70
private theorem s67_70 : Sum (candidate 8) 111169 576 22019 := join (a:=111169) (n:=192) (m:=384) (z:=7880) (w:=14139) s67_68 s68_70
private theorem s65_70 : Sum (candidate 8) 110785 960 44706 := join (a:=110785) (n:=384) (m:=576) (z:=22687) (w:=22019) s65_67 s67_70
private theorem s61_70 : Sum (candidate 8) 110017 1728 59219 := join (a:=110017) (n:=768) (m:=960) (z:=14513) (w:=44706) s61_65 s65_70
private theorem s52_70 : Sum (candidate 8) 108289 3456 92769 := join (a:=108289) (n:=1728) (m:=1728) (z:=33550) (w:=59219) s52_61 s61_70
private theorem s35_70 : Sum (candidate 8) 105025 6720 (-41656) := join (a:=105025) (n:=3264) (m:=3456) (z:=(-134425)) (w:=92769) s35_52 s52_70
private theorem s0_70 : Sum (candidate 8) 98305 13440 (-536075) := join (a:=98305) (n:=6720) (m:=6720) (z:=(-494419)) (w:=(-41656)) s0_35 s35_70
private theorem s70_71 : Sum (candidate 8) 111745 192 (-2349) := checked (by decide +kernel)
private theorem s71_72 : Sum (candidate 8) 111937 192 (-5504) := checked (by decide +kernel)
private theorem s70_72 : Sum (candidate 8) 111745 384 (-7853) := join (a:=111745) (n:=192) (m:=192) (z:=(-2349)) (w:=(-5504)) s70_71 s71_72
private theorem s72_73 : Sum (candidate 8) 112129 192 2900 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 8) 112321 192 8654 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 8) 112129 384 11554 := join (a:=112129) (n:=192) (m:=192) (z:=2900) (w:=8654) s72_73 s73_74
private theorem s70_74 : Sum (candidate 8) 111745 768 3701 := join (a:=111745) (n:=384) (m:=384) (z:=(-7853)) (w:=11554) s70_72 s72_74
private theorem s74_75 : Sum (candidate 8) 112513 192 18414 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 8) 112705 192 26207 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 8) 112513 384 44621 := join (a:=112513) (n:=192) (m:=192) (z:=18414) (w:=26207) s74_75 s75_76
private theorem s76_77 : Sum (candidate 8) 112897 192 28121 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 8) 113089 192 32846 := checked (by decide +kernel)
private theorem s76_78 : Sum (candidate 8) 112897 384 60967 := join (a:=112897) (n:=192) (m:=192) (z:=28121) (w:=32846) s76_77 s77_78
private theorem s74_78 : Sum (candidate 8) 112513 768 105588 := join (a:=112513) (n:=384) (m:=384) (z:=44621) (w:=60967) s74_76 s76_78
private theorem s70_78 : Sum (candidate 8) 111745 1536 109289 := join (a:=111745) (n:=768) (m:=768) (z:=3701) (w:=105588) s70_74 s74_78
private theorem s78_79 : Sum (candidate 8) 113281 192 38202 := checked (by decide +kernel)
private theorem s79_80 : Sum (candidate 8) 113473 192 38029 := checked (by decide +kernel)
private theorem s78_80 : Sum (candidate 8) 113281 384 76231 := join (a:=113281) (n:=192) (m:=192) (z:=38202) (w:=38029) s78_79 s79_80
private theorem s80_81 : Sum (candidate 8) 113665 192 40767 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 8) 113857 192 28291 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 8) 113665 384 69058 := join (a:=113665) (n:=192) (m:=192) (z:=40767) (w:=28291) s80_81 s81_82
private theorem s78_82 : Sum (candidate 8) 113281 768 145289 := join (a:=113281) (n:=384) (m:=384) (z:=76231) (w:=69058) s78_80 s80_82
private theorem s82_83 : Sum (candidate 8) 114049 192 28305 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 8) 114241 192 37011 := checked (by decide +kernel)
private theorem s82_84 : Sum (candidate 8) 114049 384 65316 := join (a:=114049) (n:=192) (m:=192) (z:=28305) (w:=37011) s82_83 s83_84
private theorem s84_85 : Sum (candidate 8) 114433 192 48322 := checked (by decide +kernel)
private theorem s85_86 : Sum (candidate 8) 114625 192 52497 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 8) 114817 192 55267 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 8) 114625 384 107764 := join (a:=114625) (n:=192) (m:=192) (z:=52497) (w:=55267) s85_86 s86_87
private theorem s84_87 : Sum (candidate 8) 114433 576 156086 := join (a:=114433) (n:=192) (m:=384) (z:=48322) (w:=107764) s84_85 s85_87
private theorem s82_87 : Sum (candidate 8) 114049 960 221402 := join (a:=114049) (n:=384) (m:=576) (z:=65316) (w:=156086) s82_84 s84_87
private theorem s78_87 : Sum (candidate 8) 113281 1728 366691 := join (a:=113281) (n:=768) (m:=960) (z:=145289) (w:=221402) s78_82 s82_87
private theorem s70_87 : Sum (candidate 8) 111745 3264 475980 := join (a:=111745) (n:=1536) (m:=1728) (z:=109289) (w:=366691) s70_78 s78_87
private theorem s87_88 : Sum (candidate 8) 115009 192 52662 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 8) 115201 192 50747 := checked (by decide +kernel)
private theorem s87_89 : Sum (candidate 8) 115009 384 103409 := join (a:=115009) (n:=192) (m:=192) (z:=52662) (w:=50747) s87_88 s88_89
private theorem s89_90 : Sum (candidate 8) 115393 192 46640 := checked (by decide +kernel)
private theorem s90_91 : Sum (candidate 8) 115585 192 54794 := checked (by decide +kernel)
private theorem s89_91 : Sum (candidate 8) 115393 384 101434 := join (a:=115393) (n:=192) (m:=192) (z:=46640) (w:=54794) s89_90 s90_91
private theorem s87_91 : Sum (candidate 8) 115009 768 204843 := join (a:=115009) (n:=384) (m:=384) (z:=103409) (w:=101434) s87_89 s89_91
private theorem s91_92 : Sum (candidate 8) 115777 192 64917 := checked (by decide +kernel)
private theorem s92_93 : Sum (candidate 8) 115969 192 67035 := checked (by decide +kernel)
private theorem s91_93 : Sum (candidate 8) 115777 384 131952 := join (a:=115777) (n:=192) (m:=192) (z:=64917) (w:=67035) s91_92 s92_93
private theorem s93_94 : Sum (candidate 8) 116161 192 67209 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 8) 116353 192 68073 := checked (by decide +kernel)
private theorem s95_96 : Sum (candidate 8) 116545 192 64059 := checked (by decide +kernel)
private theorem s94_96 : Sum (candidate 8) 116353 384 132132 := join (a:=116353) (n:=192) (m:=192) (z:=68073) (w:=64059) s94_95 s95_96
private theorem s93_96 : Sum (candidate 8) 116161 576 199341 := join (a:=116161) (n:=192) (m:=384) (z:=67209) (w:=132132) s93_94 s94_96
private theorem s91_96 : Sum (candidate 8) 115777 960 331293 := join (a:=115777) (n:=384) (m:=576) (z:=131952) (w:=199341) s91_93 s93_96
private theorem s87_96 : Sum (candidate 8) 115009 1728 536136 := join (a:=115009) (n:=768) (m:=960) (z:=204843) (w:=331293) s87_91 s91_96
private theorem s96_97 : Sum (candidate 8) 116737 192 68941 := checked (by decide +kernel)
private theorem s97_98 : Sum (candidate 8) 116929 192 74793 := checked (by decide +kernel)
private theorem s96_98 : Sum (candidate 8) 116737 384 143734 := join (a:=116737) (n:=192) (m:=192) (z:=68941) (w:=74793) s96_97 s97_98
private theorem s98_99 : Sum (candidate 8) 117121 192 80484 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 8) 117313 192 73867 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 8) 117121 384 154351 := join (a:=117121) (n:=192) (m:=192) (z:=80484) (w:=73867) s98_99 s99_100
private theorem s96_100 : Sum (candidate 8) 116737 768 298085 := join (a:=116737) (n:=384) (m:=384) (z:=143734) (w:=154351) s96_98 s98_100
private theorem s100_101 : Sum (candidate 8) 117505 192 76294 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 8) 117697 192 69158 := checked (by decide +kernel)
private theorem s100_102 : Sum (candidate 8) 117505 384 145452 := join (a:=117505) (n:=192) (m:=192) (z:=76294) (w:=69158) s100_101 s101_102
private theorem s102_103 : Sum (candidate 8) 117889 192 65782 := checked (by decide +kernel)
private theorem s103_104 : Sum (candidate 8) 118081 192 66998 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 8) 118273 192 69702 := checked (by decide +kernel)
private theorem s103_105 : Sum (candidate 8) 118081 384 136700 := join (a:=118081) (n:=192) (m:=192) (z:=66998) (w:=69702) s103_104 s104_105
private theorem s102_105 : Sum (candidate 8) 117889 576 202482 := join (a:=117889) (n:=192) (m:=384) (z:=65782) (w:=136700) s102_103 s103_105
private theorem s100_105 : Sum (candidate 8) 117505 960 347934 := join (a:=117505) (n:=384) (m:=576) (z:=145452) (w:=202482) s100_102 s102_105
private theorem s96_105 : Sum (candidate 8) 116737 1728 646019 := join (a:=116737) (n:=768) (m:=960) (z:=298085) (w:=347934) s96_100 s100_105
private theorem s87_105 : Sum (candidate 8) 115009 3456 1182155 := join (a:=115009) (n:=1728) (m:=1728) (z:=536136) (w:=646019) s87_96 s96_105
private theorem s70_105 : Sum (candidate 8) 111745 6720 1658135 := join (a:=111745) (n:=3264) (m:=3456) (z:=475980) (w:=1182155) s70_87 s87_105
private theorem s105_106 : Sum (candidate 8) 118465 192 71084 := checked (by decide +kernel)
private theorem s106_107 : Sum (candidate 8) 118657 192 66108 := checked (by decide +kernel)
private theorem s105_107 : Sum (candidate 8) 118465 384 137192 := join (a:=118465) (n:=192) (m:=192) (z:=71084) (w:=66108) s105_106 s106_107
private theorem s107_108 : Sum (candidate 8) 118849 192 59078 := checked (by decide +kernel)
private theorem s108_109 : Sum (candidate 8) 119041 192 50736 := checked (by decide +kernel)
private theorem s107_109 : Sum (candidate 8) 118849 384 109814 := join (a:=118849) (n:=192) (m:=192) (z:=59078) (w:=50736) s107_108 s108_109
private theorem s105_109 : Sum (candidate 8) 118465 768 247006 := join (a:=118465) (n:=384) (m:=384) (z:=137192) (w:=109814) s105_107 s107_109
private theorem s109_110 : Sum (candidate 8) 119233 192 51879 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 8) 119425 192 49487 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 8) 119233 384 101366 := join (a:=119233) (n:=192) (m:=192) (z:=51879) (w:=49487) s109_110 s110_111
private theorem s111_112 : Sum (candidate 8) 119617 192 48685 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 8) 119809 192 43991 := checked (by decide +kernel)
private theorem s111_113 : Sum (candidate 8) 119617 384 92676 := join (a:=119617) (n:=192) (m:=192) (z:=48685) (w:=43991) s111_112 s112_113
private theorem s109_113 : Sum (candidate 8) 119233 768 194042 := join (a:=119233) (n:=384) (m:=384) (z:=101366) (w:=92676) s109_111 s111_113
private theorem s105_113 : Sum (candidate 8) 118465 1536 441048 := join (a:=118465) (n:=768) (m:=768) (z:=247006) (w:=194042) s105_109 s109_113
private theorem s113_114 : Sum (candidate 8) 120001 192 47133 := checked (by decide +kernel)
private theorem s114_115 : Sum (candidate 8) 120193 192 44603 := checked (by decide +kernel)
private theorem s113_115 : Sum (candidate 8) 120001 384 91736 := join (a:=120001) (n:=192) (m:=192) (z:=47133) (w:=44603) s113_114 s114_115
private theorem s115_116 : Sum (candidate 8) 120385 192 36505 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 8) 120577 192 33686 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 8) 120385 384 70191 := join (a:=120385) (n:=192) (m:=192) (z:=36505) (w:=33686) s115_116 s116_117
private theorem s113_117 : Sum (candidate 8) 120001 768 161927 := join (a:=120001) (n:=384) (m:=384) (z:=91736) (w:=70191) s113_115 s115_117
private theorem s117_118 : Sum (candidate 8) 120769 192 27700 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 8) 120961 192 21569 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 8) 120769 384 49269 := join (a:=120769) (n:=192) (m:=192) (z:=27700) (w:=21569) s117_118 s118_119
private theorem s119_120 : Sum (candidate 8) 121153 192 10377 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 8) 121345 192 13557 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 8) 121537 192 17801 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 8) 121345 384 31358 := join (a:=121345) (n:=192) (m:=192) (z:=13557) (w:=17801) s120_121 s121_122
private theorem s119_122 : Sum (candidate 8) 121153 576 41735 := join (a:=121153) (n:=192) (m:=384) (z:=10377) (w:=31358) s119_120 s120_122
private theorem s117_122 : Sum (candidate 8) 120769 960 91004 := join (a:=120769) (n:=384) (m:=576) (z:=49269) (w:=41735) s117_119 s119_122
private theorem s113_122 : Sum (candidate 8) 120001 1728 252931 := join (a:=120001) (n:=768) (m:=960) (z:=161927) (w:=91004) s113_117 s117_122
private theorem s105_122 : Sum (candidate 8) 118465 3264 693979 := join (a:=118465) (n:=1536) (m:=1728) (z:=441048) (w:=252931) s105_113 s113_122
private theorem s122_123 : Sum (candidate 8) 121729 192 12371 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 8) 121921 192 11549 := checked (by decide +kernel)
private theorem s122_124 : Sum (candidate 8) 121729 384 23920 := join (a:=121729) (n:=192) (m:=192) (z:=12371) (w:=11549) s122_123 s123_124
private theorem s124_125 : Sum (candidate 8) 122113 192 11721 := checked (by decide +kernel)
private theorem s125_126 : Sum (candidate 8) 122305 192 14816 := checked (by decide +kernel)
private theorem s124_126 : Sum (candidate 8) 122113 384 26537 := join (a:=122113) (n:=192) (m:=192) (z:=11721) (w:=14816) s124_125 s125_126
private theorem s122_126 : Sum (candidate 8) 121729 768 50457 := join (a:=121729) (n:=384) (m:=384) (z:=23920) (w:=26537) s122_124 s124_126
private theorem s126_127 : Sum (candidate 8) 122497 192 20232 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 8) 122689 192 26342 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 8) 122497 384 46574 := join (a:=122497) (n:=192) (m:=192) (z:=20232) (w:=26342) s126_127 s127_128
private theorem s128_129 : Sum (candidate 8) 122881 192 29102 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 8) 123073 192 35129 := checked (by decide +kernel)
private theorem s130_131 : Sum (candidate 8) 123265 192 32462 := checked (by decide +kernel)
private theorem s129_131 : Sum (candidate 8) 123073 384 67591 := join (a:=123073) (n:=192) (m:=192) (z:=35129) (w:=32462) s129_130 s130_131
private theorem s128_131 : Sum (candidate 8) 122881 576 96693 := join (a:=122881) (n:=192) (m:=384) (z:=29102) (w:=67591) s128_129 s129_131
private theorem s126_131 : Sum (candidate 8) 122497 960 143267 := join (a:=122497) (n:=384) (m:=576) (z:=46574) (w:=96693) s126_128 s128_131
private theorem s122_131 : Sum (candidate 8) 121729 1728 193724 := join (a:=121729) (n:=768) (m:=960) (z:=50457) (w:=143267) s122_126 s126_131
private theorem s131_132 : Sum (candidate 8) 123457 192 35164 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 8) 123649 192 30176 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 8) 123457 384 65340 := join (a:=123457) (n:=192) (m:=192) (z:=35164) (w:=30176) s131_132 s132_133
private theorem s133_134 : Sum (candidate 8) 123841 192 25742 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 8) 124033 192 27620 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 8) 123841 384 53362 := join (a:=123841) (n:=192) (m:=192) (z:=25742) (w:=27620) s133_134 s134_135
private theorem s131_135 : Sum (candidate 8) 123457 768 118702 := join (a:=123457) (n:=384) (m:=384) (z:=65340) (w:=53362) s131_133 s133_135
private theorem s135_136 : Sum (candidate 8) 124225 192 32902 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 8) 124417 192 36612 := checked (by decide +kernel)
private theorem s135_137 : Sum (candidate 8) 124225 384 69514 := join (a:=124225) (n:=192) (m:=192) (z:=32902) (w:=36612) s135_136 s136_137
private theorem s137_138 : Sum (candidate 8) 124609 192 42212 := checked (by decide +kernel)
private theorem s138_139 : Sum (candidate 8) 124801 192 40745 := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 8) 124993 80 17773 := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 8) 124801 272 58518 := join (a:=124801) (n:=192) (m:=80) (z:=40745) (w:=17773) s138_139 s139_140
private theorem s137_140 : Sum (candidate 8) 124609 464 100730 := join (a:=124609) (n:=192) (m:=272) (z:=42212) (w:=58518) s137_138 s138_140
private theorem s135_140 : Sum (candidate 8) 124225 848 170244 := join (a:=124225) (n:=384) (m:=464) (z:=69514) (w:=100730) s135_137 s137_140
private theorem s131_140 : Sum (candidate 8) 123457 1616 288946 := join (a:=123457) (n:=768) (m:=848) (z:=118702) (w:=170244) s131_135 s135_140
private theorem s122_140 : Sum (candidate 8) 121729 3344 482670 := join (a:=121729) (n:=1728) (m:=1616) (z:=193724) (w:=288946) s122_131 s131_140
private theorem s105_140 : Sum (candidate 8) 118465 6608 1176649 := join (a:=118465) (n:=3264) (m:=3344) (z:=693979) (w:=482670) s105_122 s122_140
private theorem s70_140 : Sum (candidate 8) 111745 13328 2834784 := join (a:=111745) (n:=6720) (m:=6608) (z:=1658135) (w:=1176649) s70_105 s105_140
private theorem s0_140 : Sum (candidate 8) 98305 26768 2298709 := join (a:=98305) (n:=13440) (m:=13328) (z:=(-536075)) (w:=2834784) s0_70 s70_140
public theorem bound : Sum (candidate 8) 98305 26768 2298709 := s0_140
end ButheNumeric.Rect.RectHead8Part03
