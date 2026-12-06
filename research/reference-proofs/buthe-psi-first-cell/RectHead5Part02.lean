module
public import RectOps
namespace ButheNumeric.Rect.RectHead5Part02
private theorem s0_1 : Sum (candidate 5) 65537 192 63827 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 5) 65729 192 61797 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 5) 65537 384 125624 := join (a:=65537) (n:=192) (m:=192) (z:=63827) (w:=61797) s0_1 s1_2
private theorem s2_3 : Sum (candidate 5) 65921 192 54412 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 5) 66113 192 48719 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 5) 66305 192 31659 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 5) 66113 384 80378 := join (a:=66113) (n:=192) (m:=192) (z:=48719) (w:=31659) s3_4 s4_5
private theorem s2_5 : Sum (candidate 5) 65921 576 134790 := join (a:=65921) (n:=192) (m:=384) (z:=54412) (w:=80378) s2_3 s3_5
private theorem s0_5 : Sum (candidate 5) 65537 960 260414 := join (a:=65537) (n:=384) (m:=576) (z:=125624) (w:=134790) s0_2 s2_5
private theorem s5_6 : Sum (candidate 5) 66497 192 26348 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 5) 66689 192 30351 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 5) 66497 384 56699 := join (a:=66497) (n:=192) (m:=192) (z:=26348) (w:=30351) s5_6 s6_7
private theorem s7_8 : Sum (candidate 5) 66881 192 11603 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 5) 67073 192 11683 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 5) 67265 192 4831 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 5) 67073 384 16514 := join (a:=67073) (n:=192) (m:=192) (z:=11683) (w:=4831) s8_9 s9_10
private theorem s7_10 : Sum (candidate 5) 66881 576 28117 := join (a:=66881) (n:=192) (m:=384) (z:=11603) (w:=16514) s7_8 s8_10
private theorem s5_10 : Sum (candidate 5) 66497 960 84816 := join (a:=66497) (n:=384) (m:=576) (z:=56699) (w:=28117) s5_7 s7_10
private theorem s0_10 : Sum (candidate 5) 65537 1920 345230 := join (a:=65537) (n:=960) (m:=960) (z:=260414) (w:=84816) s0_5 s5_10
private theorem s10_11 : Sum (candidate 5) 67457 192 6722 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 5) 67649 192 (-2763) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 5) 67457 384 3959 := join (a:=67457) (n:=192) (m:=192) (z:=6722) (w:=(-2763)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 5) 67841 192 1943 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 5) 68033 192 6834 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 5) 68225 192 2386 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 5) 68033 384 9220 := join (a:=68033) (n:=192) (m:=192) (z:=6834) (w:=2386) s13_14 s14_15
private theorem s12_15 : Sum (candidate 5) 67841 576 11163 := join (a:=67841) (n:=192) (m:=384) (z:=1943) (w:=9220) s12_13 s13_15
private theorem s10_15 : Sum (candidate 5) 67457 960 15122 := join (a:=67457) (n:=384) (m:=576) (z:=3959) (w:=11163) s10_12 s12_15
private theorem s15_16 : Sum (candidate 5) 68417 192 4617 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 5) 68609 192 (-7009) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 5) 68801 192 (-14804) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 5) 68609 384 (-21813) := join (a:=68609) (n:=192) (m:=192) (z:=(-7009)) (w:=(-14804)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 5) 68417 576 (-17196) := join (a:=68417) (n:=192) (m:=384) (z:=4617) (w:=(-21813)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 5) 68993 192 (-11767) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 5) 69185 192 (-18331) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 5) 69377 192 (-27076) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 5) 69185 384 (-45407) := join (a:=69185) (n:=192) (m:=192) (z:=(-18331)) (w:=(-27076)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 5) 68993 576 (-57174) := join (a:=68993) (n:=192) (m:=384) (z:=(-11767)) (w:=(-45407)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 5) 68417 1152 (-74370) := join (a:=68417) (n:=576) (m:=576) (z:=(-17196)) (w:=(-57174)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 5) 67457 2112 (-59248) := join (a:=67457) (n:=960) (m:=1152) (z:=15122) (w:=(-74370)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 5) 65537 4032 285982 := join (a:=65537) (n:=1920) (m:=2112) (z:=345230) (w:=(-59248)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 5) 69569 192 (-36461) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 5) 69761 192 (-35867) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 5) 69569 384 (-72328) := join (a:=69569) (n:=192) (m:=192) (z:=(-36461)) (w:=(-35867)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 5) 69953 192 (-47129) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 5) 70145 192 (-52377) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 5) 70337 192 (-33489) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 5) 70145 384 (-85866) := join (a:=70145) (n:=192) (m:=192) (z:=(-52377)) (w:=(-33489)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 5) 69953 576 (-132995) := join (a:=69953) (n:=192) (m:=384) (z:=(-47129)) (w:=(-85866)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 5) 69569 960 (-205323) := join (a:=69569) (n:=384) (m:=576) (z:=(-72328)) (w:=(-132995)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 5) 70529 192 (-11781) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 5) 70721 192 (-2475) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 5) 70529 384 (-14256) := join (a:=70529) (n:=192) (m:=192) (z:=(-11781)) (w:=(-2475)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 5) 70913 192 8285 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 5) 71105 192 30900 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 5) 71297 192 53544 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 5) 71105 384 84444 := join (a:=71105) (n:=192) (m:=192) (z:=30900) (w:=53544) s29_30 s30_31
private theorem s28_31 : Sum (candidate 5) 70913 576 92729 := join (a:=70913) (n:=192) (m:=384) (z:=8285) (w:=84444) s28_29 s29_31
private theorem s26_31 : Sum (candidate 5) 70529 960 78473 := join (a:=70529) (n:=384) (m:=576) (z:=(-14256)) (w:=92729) s26_28 s28_31
private theorem s21_31 : Sum (candidate 5) 69569 1920 (-126850) := join (a:=69569) (n:=960) (m:=960) (z:=(-205323)) (w:=78473) s21_26 s26_31
private theorem s31_32 : Sum (candidate 5) 71489 192 35012 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 5) 71681 192 23802 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 5) 71489 384 58814 := join (a:=71489) (n:=192) (m:=192) (z:=35012) (w:=23802) s31_32 s32_33
private theorem s33_34 : Sum (candidate 5) 71873 192 32767 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 5) 72065 192 30512 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 5) 72257 192 28183 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 5) 72065 384 58695 := join (a:=72065) (n:=192) (m:=192) (z:=30512) (w:=28183) s34_35 s35_36
private theorem s33_36 : Sum (candidate 5) 71873 576 91462 := join (a:=71873) (n:=192) (m:=384) (z:=32767) (w:=58695) s33_34 s34_36
private theorem s31_36 : Sum (candidate 5) 71489 960 150276 := join (a:=71489) (n:=384) (m:=576) (z:=58814) (w:=91462) s31_33 s33_36
private theorem s36_37 : Sum (candidate 5) 72449 192 28672 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 5) 72641 192 17979 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 5) 72833 192 9327 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 5) 72641 384 27306 := join (a:=72641) (n:=192) (m:=192) (z:=17979) (w:=9327) s37_38 s38_39
private theorem s36_39 : Sum (candidate 5) 72449 576 55978 := join (a:=72449) (n:=192) (m:=384) (z:=28672) (w:=27306) s36_37 s37_39
private theorem s39_40 : Sum (candidate 5) 73025 192 10538 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 5) 73217 192 3780 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 5) 73409 192 (-12247) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 5) 73217 384 (-8467) := join (a:=73217) (n:=192) (m:=192) (z:=3780) (w:=(-12247)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 5) 73025 576 2071 := join (a:=73025) (n:=192) (m:=384) (z:=10538) (w:=(-8467)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 5) 72449 1152 58049 := join (a:=72449) (n:=576) (m:=576) (z:=55978) (w:=2071) s36_39 s39_42
private theorem s31_42 : Sum (candidate 5) 71489 2112 208325 := join (a:=71489) (n:=960) (m:=1152) (z:=150276) (w:=58049) s31_36 s36_42
private theorem s21_42 : Sum (candidate 5) 69569 4032 81475 := join (a:=69569) (n:=1920) (m:=2112) (z:=(-126850)) (w:=208325) s21_31 s31_42
private theorem s0_42 : Sum (candidate 5) 65537 8064 367457 := join (a:=65537) (n:=4032) (m:=4032) (z:=285982) (w:=81475) s0_21 s21_42
private theorem s42_43 : Sum (candidate 5) 73601 192 (-11320) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 5) 73793 192 (-621) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 5) 73601 384 (-11941) := join (a:=73601) (n:=192) (m:=192) (z:=(-11320)) (w:=(-621)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 5) 73985 192 11977 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 5) 74177 192 25266 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 5) 74369 192 25536 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 5) 74177 384 50802 := join (a:=74177) (n:=192) (m:=192) (z:=25266) (w:=25536) s45_46 s46_47
private theorem s44_47 : Sum (candidate 5) 73985 576 62779 := join (a:=73985) (n:=192) (m:=384) (z:=11977) (w:=50802) s44_45 s45_47
private theorem s42_47 : Sum (candidate 5) 73601 960 50838 := join (a:=73601) (n:=384) (m:=576) (z:=(-11941)) (w:=62779) s42_44 s44_47
private theorem s47_48 : Sum (candidate 5) 74561 192 14527 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 5) 74753 192 14431 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 5) 74561 384 28958 := join (a:=74561) (n:=192) (m:=192) (z:=14527) (w:=14431) s47_48 s48_49
private theorem s49_50 : Sum (candidate 5) 74945 192 611 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 5) 75137 192 5945 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 5) 75329 192 26585 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 5) 75137 384 32530 := join (a:=75137) (n:=192) (m:=192) (z:=5945) (w:=26585) s50_51 s51_52
private theorem s49_52 : Sum (candidate 5) 74945 576 33141 := join (a:=74945) (n:=192) (m:=384) (z:=611) (w:=32530) s49_50 s50_52
private theorem s47_52 : Sum (candidate 5) 74561 960 62099 := join (a:=74561) (n:=384) (m:=576) (z:=28958) (w:=33141) s47_49 s49_52
private theorem s42_52 : Sum (candidate 5) 73601 1920 112937 := join (a:=73601) (n:=960) (m:=960) (z:=50838) (w:=62099) s42_47 s47_52
private theorem s52_53 : Sum (candidate 5) 75521 192 34839 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 5) 75713 192 40975 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 5) 75521 384 75814 := join (a:=75521) (n:=192) (m:=192) (z:=34839) (w:=40975) s52_53 s53_54
private theorem s54_55 : Sum (candidate 5) 75905 192 42119 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 5) 76097 192 36279 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 5) 76289 192 28523 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 5) 76097 384 64802 := join (a:=76097) (n:=192) (m:=192) (z:=36279) (w:=28523) s55_56 s56_57
private theorem s54_57 : Sum (candidate 5) 75905 576 106921 := join (a:=75905) (n:=192) (m:=384) (z:=42119) (w:=64802) s54_55 s55_57
private theorem s52_57 : Sum (candidate 5) 75521 960 182735 := join (a:=75521) (n:=384) (m:=576) (z:=75814) (w:=106921) s52_54 s54_57
private theorem s57_58 : Sum (candidate 5) 76481 192 41963 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 5) 76673 192 36709 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 5) 76865 192 34117 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 5) 76673 384 70826 := join (a:=76673) (n:=192) (m:=192) (z:=36709) (w:=34117) s58_59 s59_60
private theorem s57_60 : Sum (candidate 5) 76481 576 112789 := join (a:=76481) (n:=192) (m:=384) (z:=41963) (w:=70826) s57_58 s58_60
private theorem s60_61 : Sum (candidate 5) 77057 192 36687 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 5) 77249 192 44587 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 5) 77441 192 41579 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 5) 77249 384 86166 := join (a:=77249) (n:=192) (m:=192) (z:=44587) (w:=41579) s61_62 s62_63
private theorem s60_63 : Sum (candidate 5) 77057 576 122853 := join (a:=77057) (n:=192) (m:=384) (z:=36687) (w:=86166) s60_61 s61_63
private theorem s57_63 : Sum (candidate 5) 76481 1152 235642 := join (a:=76481) (n:=576) (m:=576) (z:=112789) (w:=122853) s57_60 s60_63
private theorem s52_63 : Sum (candidate 5) 75521 2112 418377 := join (a:=75521) (n:=960) (m:=1152) (z:=182735) (w:=235642) s52_57 s57_63
private theorem s42_63 : Sum (candidate 5) 73601 4032 531314 := join (a:=73601) (n:=1920) (m:=2112) (z:=112937) (w:=418377) s42_52 s52_63
private theorem s63_64 : Sum (candidate 5) 77633 192 53657 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 5) 77825 192 53514 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 5) 77633 384 107171 := join (a:=77633) (n:=192) (m:=192) (z:=53657) (w:=53514) s63_64 s64_65
private theorem s65_66 : Sum (candidate 5) 78017 192 60457 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 5) 78209 192 64934 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 5) 78401 192 75452 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 5) 78209 384 140386 := join (a:=78209) (n:=192) (m:=192) (z:=64934) (w:=75452) s66_67 s67_68
private theorem s65_68 : Sum (candidate 5) 78017 576 200843 := join (a:=78017) (n:=192) (m:=384) (z:=60457) (w:=140386) s65_66 s66_68
private theorem s63_68 : Sum (candidate 5) 77633 960 308014 := join (a:=77633) (n:=384) (m:=576) (z:=107171) (w:=200843) s63_65 s65_68
private theorem s68_69 : Sum (candidate 5) 78593 192 78338 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 5) 78785 192 84662 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 5) 78977 192 66136 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 5) 78785 384 150798 := join (a:=78785) (n:=192) (m:=192) (z:=84662) (w:=66136) s69_70 s70_71
private theorem s68_71 : Sum (candidate 5) 78593 576 229136 := join (a:=78593) (n:=192) (m:=384) (z:=78338) (w:=150798) s68_69 s69_71
private theorem s71_72 : Sum (candidate 5) 79169 192 65270 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 5) 79361 192 60397 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 5) 79553 192 64456 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 5) 79361 384 124853 := join (a:=79361) (n:=192) (m:=192) (z:=60397) (w:=64456) s72_73 s73_74
private theorem s71_74 : Sum (candidate 5) 79169 576 190123 := join (a:=79169) (n:=192) (m:=384) (z:=65270) (w:=124853) s71_72 s72_74
private theorem s68_74 : Sum (candidate 5) 78593 1152 419259 := join (a:=78593) (n:=576) (m:=576) (z:=229136) (w:=190123) s68_71 s71_74
private theorem s63_74 : Sum (candidate 5) 77633 2112 727273 := join (a:=77633) (n:=960) (m:=1152) (z:=308014) (w:=419259) s63_68 s68_74
private theorem s74_75 : Sum (candidate 5) 79745 192 64967 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 5) 79937 192 68289 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 5) 79745 384 133256 := join (a:=79745) (n:=192) (m:=192) (z:=64967) (w:=68289) s74_75 s75_76
private theorem s76_77 : Sum (candidate 5) 80129 192 55387 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 5) 80321 192 60788 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 5) 80513 192 74197 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 5) 80321 384 134985 := join (a:=80321) (n:=192) (m:=192) (z:=60788) (w:=74197) s77_78 s78_79
private theorem s76_79 : Sum (candidate 5) 80129 576 190372 := join (a:=80129) (n:=192) (m:=384) (z:=55387) (w:=134985) s76_77 s77_79
private theorem s74_79 : Sum (candidate 5) 79745 960 323628 := join (a:=79745) (n:=384) (m:=576) (z:=133256) (w:=190372) s74_76 s76_79
private theorem s79_80 : Sum (candidate 5) 80705 192 55873 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 5) 80897 192 57259 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 5) 81089 192 60503 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 5) 80897 384 117762 := join (a:=80897) (n:=192) (m:=192) (z:=57259) (w:=60503) s80_81 s81_82
private theorem s79_82 : Sum (candidate 5) 80705 576 173635 := join (a:=80705) (n:=192) (m:=384) (z:=55873) (w:=117762) s79_80 s80_82
private theorem s82_83 : Sum (candidate 5) 81281 192 63004 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 5) 81473 192 65130 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 5) 81665 192 64768 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 5) 81473 384 129898 := join (a:=81473) (n:=192) (m:=192) (z:=65130) (w:=64768) s83_84 s84_85
private theorem s82_85 : Sum (candidate 5) 81281 576 192902 := join (a:=81281) (n:=192) (m:=384) (z:=63004) (w:=129898) s82_83 s83_85
private theorem s79_85 : Sum (candidate 5) 80705 1152 366537 := join (a:=80705) (n:=576) (m:=576) (z:=173635) (w:=192902) s79_82 s82_85
private theorem s74_85 : Sum (candidate 5) 79745 2112 690165 := join (a:=79745) (n:=960) (m:=1152) (z:=323628) (w:=366537) s74_79 s79_85
private theorem s63_85 : Sum (candidate 5) 77633 4224 1417438 := join (a:=77633) (n:=2112) (m:=2112) (z:=727273) (w:=690165) s63_74 s74_85
private theorem s42_85 : Sum (candidate 5) 73601 8256 1948752 := join (a:=73601) (n:=4032) (m:=4224) (z:=531314) (w:=1417438) s42_63 s63_85
private theorem s0_85 : Sum (candidate 5) 65537 16320 2316209 := join (a:=65537) (n:=8064) (m:=8256) (z:=367457) (w:=1948752) s0_42 s42_85
private theorem s85_86 : Sum (candidate 5) 81857 192 74642 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 5) 82049 192 63691 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 5) 81857 384 138333 := join (a:=81857) (n:=192) (m:=192) (z:=74642) (w:=63691) s85_86 s86_87
private theorem s87_88 : Sum (candidate 5) 82241 192 51097 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 5) 82433 192 49576 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 5) 82625 192 55718 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 5) 82433 384 105294 := join (a:=82433) (n:=192) (m:=192) (z:=49576) (w:=55718) s88_89 s89_90
private theorem s87_90 : Sum (candidate 5) 82241 576 156391 := join (a:=82241) (n:=192) (m:=384) (z:=51097) (w:=105294) s87_88 s88_90
private theorem s85_90 : Sum (candidate 5) 81857 960 294724 := join (a:=81857) (n:=384) (m:=576) (z:=138333) (w:=156391) s85_87 s87_90
private theorem s90_91 : Sum (candidate 5) 82817 192 61420 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 5) 83009 192 58042 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 5) 82817 384 119462 := join (a:=82817) (n:=192) (m:=192) (z:=61420) (w:=58042) s90_91 s91_92
private theorem s92_93 : Sum (candidate 5) 83201 192 51796 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 5) 83393 192 67515 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 5) 83585 192 59719 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 5) 83393 384 127234 := join (a:=83393) (n:=192) (m:=192) (z:=67515) (w:=59719) s93_94 s94_95
private theorem s92_95 : Sum (candidate 5) 83201 576 179030 := join (a:=83201) (n:=192) (m:=384) (z:=51796) (w:=127234) s92_93 s93_95
private theorem s90_95 : Sum (candidate 5) 82817 960 298492 := join (a:=82817) (n:=384) (m:=576) (z:=119462) (w:=179030) s90_92 s92_95
private theorem s85_95 : Sum (candidate 5) 81857 1920 593216 := join (a:=81857) (n:=960) (m:=960) (z:=294724) (w:=298492) s85_90 s90_95
private theorem s95_96 : Sum (candidate 5) 83777 192 59923 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 5) 83969 192 59279 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 5) 83777 384 119202 := join (a:=83777) (n:=192) (m:=192) (z:=59923) (w:=59279) s95_96 s96_97
private theorem s97_98 : Sum (candidate 5) 84161 192 51674 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 5) 84353 192 50255 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 5) 84545 192 38036 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 5) 84353 384 88291 := join (a:=84353) (n:=192) (m:=192) (z:=50255) (w:=38036) s98_99 s99_100
private theorem s97_100 : Sum (candidate 5) 84161 576 139965 := join (a:=84161) (n:=192) (m:=384) (z:=51674) (w:=88291) s97_98 s98_100
private theorem s95_100 : Sum (candidate 5) 83777 960 259167 := join (a:=83777) (n:=384) (m:=576) (z:=119202) (w:=139965) s95_97 s97_100
private theorem s100_101 : Sum (candidate 5) 84737 192 35372 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 5) 84929 192 28448 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 5) 85121 192 20047 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 5) 84929 384 48495 := join (a:=84929) (n:=192) (m:=192) (z:=28448) (w:=20047) s101_102 s102_103
private theorem s100_103 : Sum (candidate 5) 84737 576 83867 := join (a:=84737) (n:=192) (m:=384) (z:=35372) (w:=48495) s100_101 s101_103
private theorem s103_104 : Sum (candidate 5) 85313 192 16053 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 5) 85505 192 10566 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 5) 85697 192 5429 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 5) 85505 384 15995 := join (a:=85505) (n:=192) (m:=192) (z:=10566) (w:=5429) s104_105 s105_106
private theorem s103_106 : Sum (candidate 5) 85313 576 32048 := join (a:=85313) (n:=192) (m:=384) (z:=16053) (w:=15995) s103_104 s104_106
private theorem s100_106 : Sum (candidate 5) 84737 1152 115915 := join (a:=84737) (n:=576) (m:=576) (z:=83867) (w:=32048) s100_103 s103_106
private theorem s95_106 : Sum (candidate 5) 83777 2112 375082 := join (a:=83777) (n:=960) (m:=1152) (z:=259167) (w:=115915) s95_100 s100_106
private theorem s85_106 : Sum (candidate 5) 81857 4032 968298 := join (a:=81857) (n:=1920) (m:=2112) (z:=593216) (w:=375082) s85_95 s95_106
private theorem s106_107 : Sum (candidate 5) 85889 192 (-170) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 5) 86081 192 (-20372) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 5) 85889 384 (-20542) := join (a:=85889) (n:=192) (m:=192) (z:=(-170)) (w:=(-20372)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 5) 86273 192 (-29795) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 5) 86465 192 (-42276) := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 5) 86657 192 (-41753) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 5) 86465 384 (-84029) := join (a:=86465) (n:=192) (m:=192) (z:=(-42276)) (w:=(-41753)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 5) 86273 576 (-113824) := join (a:=86273) (n:=192) (m:=384) (z:=(-29795)) (w:=(-84029)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 5) 85889 960 (-134366) := join (a:=85889) (n:=384) (m:=576) (z:=(-20542)) (w:=(-113824)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 5) 86849 192 (-39736) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 5) 87041 192 (-33844) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 5) 87233 192 (-44636) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 5) 87041 384 (-78480) := join (a:=87041) (n:=192) (m:=192) (z:=(-33844)) (w:=(-44636)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 5) 86849 576 (-118216) := join (a:=86849) (n:=192) (m:=384) (z:=(-39736)) (w:=(-78480)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 5) 87425 192 (-34475) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 5) 87617 192 (-49798) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 5) 87809 192 (-50465) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 5) 87617 384 (-100263) := join (a:=87617) (n:=192) (m:=192) (z:=(-49798)) (w:=(-50465)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 5) 87425 576 (-134738) := join (a:=87425) (n:=192) (m:=384) (z:=(-34475)) (w:=(-100263)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 5) 86849 1152 (-252954) := join (a:=86849) (n:=576) (m:=576) (z:=(-118216)) (w:=(-134738)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 5) 85889 2112 (-387320) := join (a:=85889) (n:=960) (m:=1152) (z:=(-134366)) (w:=(-252954)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 5) 88001 192 (-40939) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 5) 88193 192 (-31856) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 5) 88001 384 (-72795) := join (a:=88001) (n:=192) (m:=192) (z:=(-40939)) (w:=(-31856)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 5) 88385 192 (-32201) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 5) 88577 192 (-35316) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 5) 88769 192 (-41988) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 5) 88577 384 (-77304) := join (a:=88577) (n:=192) (m:=192) (z:=(-35316)) (w:=(-41988)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 5) 88385 576 (-109505) := join (a:=88385) (n:=192) (m:=384) (z:=(-32201)) (w:=(-77304)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 5) 88001 960 (-182300) := join (a:=88001) (n:=384) (m:=576) (z:=(-72795)) (w:=(-109505)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 5) 88961 192 (-40771) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 5) 89153 192 (-36557) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 5) 89345 192 (-29614) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 5) 89153 384 (-66171) := join (a:=89153) (n:=192) (m:=192) (z:=(-36557)) (w:=(-29614)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 5) 88961 576 (-106942) := join (a:=88961) (n:=192) (m:=384) (z:=(-40771)) (w:=(-66171)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 5) 89537 192 (-12360) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 5) 89729 192 (-5837) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 5) 89921 192 (-11038) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 5) 89729 384 (-16875) := join (a:=89729) (n:=192) (m:=192) (z:=(-5837)) (w:=(-11038)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 5) 89537 576 (-29235) := join (a:=89537) (n:=192) (m:=384) (z:=(-12360)) (w:=(-16875)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 5) 88961 1152 (-136177) := join (a:=88961) (n:=576) (m:=576) (z:=(-106942)) (w:=(-29235)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 5) 88001 2112 (-318477) := join (a:=88001) (n:=960) (m:=1152) (z:=(-182300)) (w:=(-136177)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 5) 85889 4224 (-705797) := join (a:=85889) (n:=2112) (m:=2112) (z:=(-387320)) (w:=(-318477)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 5) 81857 8256 262501 := join (a:=81857) (n:=4032) (m:=4224) (z:=968298) (w:=(-705797)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 5) 90113 192 (-24341) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 5) 90305 192 (-46941) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 5) 90113 384 (-71282) := join (a:=90113) (n:=192) (m:=192) (z:=(-24341)) (w:=(-46941)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 5) 90497 192 (-42461) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 5) 90689 192 (-46174) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 5) 90881 192 (-54312) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 5) 90689 384 (-100486) := join (a:=90689) (n:=192) (m:=192) (z:=(-46174)) (w:=(-54312)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 5) 90497 576 (-142947) := join (a:=90497) (n:=192) (m:=384) (z:=(-42461)) (w:=(-100486)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 5) 90113 960 (-214229) := join (a:=90113) (n:=384) (m:=576) (z:=(-71282)) (w:=(-142947)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 5) 91073 192 (-58854) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 5) 91265 192 (-50695) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 5) 91073 384 (-109549) := join (a:=91073) (n:=192) (m:=192) (z:=(-58854)) (w:=(-50695)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 5) 91457 192 (-57790) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 5) 91649 192 (-65108) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 5) 91841 192 (-62599) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 5) 91649 384 (-127707) := join (a:=91649) (n:=192) (m:=192) (z:=(-65108)) (w:=(-62599)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 5) 91457 576 (-185497) := join (a:=91457) (n:=192) (m:=384) (z:=(-57790)) (w:=(-127707)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 5) 91073 960 (-295046) := join (a:=91073) (n:=384) (m:=576) (z:=(-109549)) (w:=(-185497)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 5) 90113 1920 (-509275) := join (a:=90113) (n:=960) (m:=960) (z:=(-214229)) (w:=(-295046)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 5) 92033 192 (-67112) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 5) 92225 192 (-68916) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 5) 92033 384 (-136028) := join (a:=92033) (n:=192) (m:=192) (z:=(-67112)) (w:=(-68916)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 5) 92417 192 (-84364) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 5) 92609 192 (-90989) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 5) 92801 192 (-76523) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 5) 92609 384 (-167512) := join (a:=92609) (n:=192) (m:=192) (z:=(-90989)) (w:=(-76523)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 5) 92417 576 (-251876) := join (a:=92417) (n:=192) (m:=384) (z:=(-84364)) (w:=(-167512)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 5) 92033 960 (-387904) := join (a:=92033) (n:=384) (m:=576) (z:=(-136028)) (w:=(-251876)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 5) 92993 192 (-79383) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 5) 93185 192 (-78024) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 5) 93377 192 (-70380) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 5) 93185 384 (-148404) := join (a:=93185) (n:=192) (m:=192) (z:=(-78024)) (w:=(-70380)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 5) 92993 576 (-227787) := join (a:=92993) (n:=192) (m:=384) (z:=(-79383)) (w:=(-148404)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 5) 93569 192 (-82210) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 5) 93761 192 (-84025) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 5) 93953 192 (-80949) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 5) 93761 384 (-164974) := join (a:=93761) (n:=192) (m:=192) (z:=(-84025)) (w:=(-80949)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 5) 93569 576 (-247184) := join (a:=93569) (n:=192) (m:=384) (z:=(-82210)) (w:=(-164974)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 5) 92993 1152 (-474971) := join (a:=92993) (n:=576) (m:=576) (z:=(-227787)) (w:=(-247184)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 5) 92033 2112 (-862875) := join (a:=92033) (n:=960) (m:=1152) (z:=(-387904)) (w:=(-474971)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 5) 90113 4032 (-1372150) := join (a:=90113) (n:=1920) (m:=2112) (z:=(-509275)) (w:=(-862875)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 5) 94145 192 (-75829) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 5) 94337 192 (-77982) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 5) 94145 384 (-153811) := join (a:=94145) (n:=192) (m:=192) (z:=(-75829)) (w:=(-77982)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 5) 94529 192 (-84539) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 5) 94721 192 (-89488) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 5) 94913 192 (-84443) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 5) 94721 384 (-173931) := join (a:=94721) (n:=192) (m:=192) (z:=(-89488)) (w:=(-84443)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 5) 94529 576 (-258470) := join (a:=94529) (n:=192) (m:=384) (z:=(-84539)) (w:=(-173931)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 5) 94145 960 (-412281) := join (a:=94145) (n:=384) (m:=576) (z:=(-153811)) (w:=(-258470)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 5) 95105 192 (-72562) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 5) 95297 192 (-69113) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 5) 95489 192 (-66181) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 5) 95297 384 (-135294) := join (a:=95297) (n:=192) (m:=192) (z:=(-69113)) (w:=(-66181)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 5) 95105 576 (-207856) := join (a:=95105) (n:=192) (m:=384) (z:=(-72562)) (w:=(-135294)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 5) 95681 192 (-65098) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 5) 95873 192 (-64968) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 5) 96065 192 (-61217) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 5) 95873 384 (-126185) := join (a:=95873) (n:=192) (m:=192) (z:=(-64968)) (w:=(-61217)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 5) 95681 576 (-191283) := join (a:=95681) (n:=192) (m:=384) (z:=(-65098)) (w:=(-126185)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 5) 95105 1152 (-399139) := join (a:=95105) (n:=576) (m:=576) (z:=(-207856)) (w:=(-191283)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 5) 94145 2112 (-811420) := join (a:=94145) (n:=960) (m:=1152) (z:=(-412281)) (w:=(-399139)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 5) 96257 192 (-55357) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 5) 96449 192 (-64294) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 5) 96257 384 (-119651) := join (a:=96257) (n:=192) (m:=192) (z:=(-55357)) (w:=(-64294)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 5) 96641 192 (-61672) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 5) 96833 192 (-52374) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 5) 97025 192 (-50164) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 5) 96833 384 (-102538) := join (a:=96833) (n:=192) (m:=192) (z:=(-52374)) (w:=(-50164)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 5) 96641 576 (-164210) := join (a:=96641) (n:=192) (m:=384) (z:=(-61672)) (w:=(-102538)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 5) 96257 960 (-283861) := join (a:=96257) (n:=384) (m:=576) (z:=(-119651)) (w:=(-164210)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 5) 97217 192 (-56629) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 5) 97409 192 (-52717) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 5) 97601 192 (-52926) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 5) 97409 384 (-105643) := join (a:=97409) (n:=192) (m:=192) (z:=(-52717)) (w:=(-52926)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 5) 97217 576 (-162272) := join (a:=97217) (n:=192) (m:=384) (z:=(-56629)) (w:=(-105643)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 5) 97793 192 (-55852) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 5) 97985 192 (-67097) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 5) 98177 128 (-52449) := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 5) 97985 320 (-119546) := join (a:=97985) (n:=192) (m:=128) (z:=(-67097)) (w:=(-52449)) s169_170 s170_171
private theorem s168_171 : Sum (candidate 5) 97793 512 (-175398) := join (a:=97793) (n:=192) (m:=320) (z:=(-55852)) (w:=(-119546)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 5) 97217 1088 (-337670) := join (a:=97217) (n:=576) (m:=512) (z:=(-162272)) (w:=(-175398)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 5) 96257 2048 (-621531) := join (a:=96257) (n:=960) (m:=1088) (z:=(-283861)) (w:=(-337670)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 5) 94145 4160 (-1432951) := join (a:=94145) (n:=2112) (m:=2048) (z:=(-811420)) (w:=(-621531)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 5) 90113 8192 (-2805101) := join (a:=90113) (n:=4032) (m:=4160) (z:=(-1372150)) (w:=(-1432951)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 5) 81857 16448 (-2542600) := join (a:=81857) (n:=8256) (m:=8192) (z:=262501) (w:=(-2805101)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 5) 65537 32768 (-226391) := join (a:=65537) (n:=16320) (m:=16448) (z:=2316209) (w:=(-2542600)) s0_85 s85_171
public theorem bound : Sum (candidate 5) 65537 32768 (-226391) := s0_171
end ButheNumeric.Rect.RectHead5Part02
