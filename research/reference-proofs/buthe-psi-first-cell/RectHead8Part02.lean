module
public import RectOps
namespace ButheNumeric.Rect.RectHead8Part02
private theorem s0_1 : Sum (candidate 8) 65537 192 5974 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 8) 65729 192 3467 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 8) 65537 384 9441 := join (a:=65537) (n:=192) (m:=192) (z:=5974) (w:=3467) s0_1 s1_2
private theorem s2_3 : Sum (candidate 8) 65921 192 9784 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 8) 66113 192 15215 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 8) 66305 192 19713 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 8) 66113 384 34928 := join (a:=66113) (n:=192) (m:=192) (z:=15215) (w:=19713) s3_4 s4_5
private theorem s2_5 : Sum (candidate 8) 65921 576 44712 := join (a:=65921) (n:=192) (m:=384) (z:=9784) (w:=34928) s2_3 s3_5
private theorem s0_5 : Sum (candidate 8) 65537 960 54153 := join (a:=65537) (n:=384) (m:=576) (z:=9441) (w:=44712) s0_2 s2_5
private theorem s5_6 : Sum (candidate 8) 66497 192 28001 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 8) 66689 192 26721 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 8) 66497 384 54722 := join (a:=66497) (n:=192) (m:=192) (z:=28001) (w:=26721) s5_6 s6_7
private theorem s7_8 : Sum (candidate 8) 66881 192 29395 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 8) 67073 192 35027 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 8) 67265 192 54805 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 8) 67073 384 89832 := join (a:=67073) (n:=192) (m:=192) (z:=35027) (w:=54805) s8_9 s9_10
private theorem s7_10 : Sum (candidate 8) 66881 576 119227 := join (a:=66881) (n:=192) (m:=384) (z:=29395) (w:=89832) s7_8 s8_10
private theorem s5_10 : Sum (candidate 8) 66497 960 173949 := join (a:=66497) (n:=384) (m:=576) (z:=54722) (w:=119227) s5_7 s7_10
private theorem s0_10 : Sum (candidate 8) 65537 1920 228102 := join (a:=65537) (n:=960) (m:=960) (z:=54153) (w:=173949) s0_5 s5_10
private theorem s10_11 : Sum (candidate 8) 67457 192 67842 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 8) 67649 192 65721 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 8) 67457 384 133563 := join (a:=67457) (n:=192) (m:=192) (z:=67842) (w:=65721) s10_11 s11_12
private theorem s12_13 : Sum (candidate 8) 67841 192 64563 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 8) 68033 192 50348 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 8) 68225 192 55900 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 8) 68033 384 106248 := join (a:=68033) (n:=192) (m:=192) (z:=50348) (w:=55900) s13_14 s14_15
private theorem s12_15 : Sum (candidate 8) 67841 576 170811 := join (a:=67841) (n:=192) (m:=384) (z:=64563) (w:=106248) s12_13 s13_15
private theorem s10_15 : Sum (candidate 8) 67457 960 304374 := join (a:=67457) (n:=384) (m:=576) (z:=133563) (w:=170811) s10_12 s12_15
private theorem s15_16 : Sum (candidate 8) 68417 192 66923 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 8) 68609 192 74663 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 8) 68801 192 70523 := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 8) 68609 384 145186 := join (a:=68609) (n:=192) (m:=192) (z:=74663) (w:=70523) s16_17 s17_18
private theorem s15_18 : Sum (candidate 8) 68417 576 212109 := join (a:=68417) (n:=192) (m:=384) (z:=66923) (w:=145186) s15_16 s16_18
private theorem s18_19 : Sum (candidate 8) 68993 192 72183 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 8) 69185 192 78915 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 8) 69377 192 86829 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 8) 69185 384 165744 := join (a:=69185) (n:=192) (m:=192) (z:=78915) (w:=86829) s19_20 s20_21
private theorem s18_21 : Sum (candidate 8) 68993 576 237927 := join (a:=68993) (n:=192) (m:=384) (z:=72183) (w:=165744) s18_19 s19_21
private theorem s15_21 : Sum (candidate 8) 68417 1152 450036 := join (a:=68417) (n:=576) (m:=576) (z:=212109) (w:=237927) s15_18 s18_21
private theorem s10_21 : Sum (candidate 8) 67457 2112 754410 := join (a:=67457) (n:=960) (m:=1152) (z:=304374) (w:=450036) s10_15 s15_21
private theorem s0_21 : Sum (candidate 8) 65537 4032 982512 := join (a:=65537) (n:=1920) (m:=2112) (z:=228102) (w:=754410) s0_10 s10_21
private theorem s21_22 : Sum (candidate 8) 69569 192 100119 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 8) 69761 192 96331 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 8) 69569 384 196450 := join (a:=69569) (n:=192) (m:=192) (z:=100119) (w:=96331) s21_22 s22_23
private theorem s23_24 : Sum (candidate 8) 69953 192 86589 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 8) 70145 192 87517 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 8) 70337 192 87327 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 8) 70145 384 174844 := join (a:=70145) (n:=192) (m:=192) (z:=87517) (w:=87327) s24_25 s25_26
private theorem s23_26 : Sum (candidate 8) 69953 576 261433 := join (a:=69953) (n:=192) (m:=384) (z:=86589) (w:=174844) s23_24 s24_26
private theorem s21_26 : Sum (candidate 8) 69569 960 457883 := join (a:=69569) (n:=384) (m:=576) (z:=196450) (w:=261433) s21_23 s23_26
private theorem s26_27 : Sum (candidate 8) 70529 192 85806 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 8) 70721 192 84646 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 8) 70529 384 170452 := join (a:=70529) (n:=192) (m:=192) (z:=85806) (w:=84646) s26_27 s27_28
private theorem s28_29 : Sum (candidate 8) 70913 192 73663 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 8) 71105 192 54146 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 8) 71297 192 54252 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 8) 71105 384 108398 := join (a:=71105) (n:=192) (m:=192) (z:=54146) (w:=54252) s29_30 s30_31
private theorem s28_31 : Sum (candidate 8) 70913 576 182061 := join (a:=70913) (n:=192) (m:=384) (z:=73663) (w:=108398) s28_29 s29_31
private theorem s26_31 : Sum (candidate 8) 70529 960 352513 := join (a:=70529) (n:=384) (m:=576) (z:=170452) (w:=182061) s26_28 s28_31
private theorem s21_31 : Sum (candidate 8) 69569 1920 810396 := join (a:=69569) (n:=960) (m:=960) (z:=457883) (w:=352513) s21_26 s26_31
private theorem s31_32 : Sum (candidate 8) 71489 192 64020 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 8) 71681 192 63074 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 8) 71489 384 127094 := join (a:=71489) (n:=192) (m:=192) (z:=64020) (w:=63074) s31_32 s32_33
private theorem s33_34 : Sum (candidate 8) 71873 192 65384 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 8) 72065 192 54243 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 8) 72257 192 42822 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 8) 72065 384 97065 := join (a:=72065) (n:=192) (m:=192) (z:=54243) (w:=42822) s34_35 s35_36
private theorem s33_36 : Sum (candidate 8) 71873 576 162449 := join (a:=71873) (n:=192) (m:=384) (z:=65384) (w:=97065) s33_34 s34_36
private theorem s31_36 : Sum (candidate 8) 71489 960 289543 := join (a:=71489) (n:=384) (m:=576) (z:=127094) (w:=162449) s31_33 s33_36
private theorem s36_37 : Sum (candidate 8) 72449 192 31119 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 8) 72641 192 22980 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 8) 72833 192 22284 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 8) 72641 384 45264 := join (a:=72641) (n:=192) (m:=192) (z:=22980) (w:=22284) s37_38 s38_39
private theorem s36_39 : Sum (candidate 8) 72449 576 76383 := join (a:=72449) (n:=192) (m:=384) (z:=31119) (w:=45264) s36_37 s37_39
private theorem s39_40 : Sum (candidate 8) 73025 192 8644 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 8) 73217 192 15779 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 8) 73409 192 18937 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 8) 73217 384 34716 := join (a:=73217) (n:=192) (m:=192) (z:=15779) (w:=18937) s40_41 s41_42
private theorem s39_42 : Sum (candidate 8) 73025 576 43360 := join (a:=73025) (n:=192) (m:=384) (z:=8644) (w:=34716) s39_40 s40_42
private theorem s36_42 : Sum (candidate 8) 72449 1152 119743 := join (a:=72449) (n:=576) (m:=576) (z:=76383) (w:=43360) s36_39 s39_42
private theorem s31_42 : Sum (candidate 8) 71489 2112 409286 := join (a:=71489) (n:=960) (m:=1152) (z:=289543) (w:=119743) s31_36 s36_42
private theorem s21_42 : Sum (candidate 8) 69569 4032 1219682 := join (a:=69569) (n:=1920) (m:=2112) (z:=810396) (w:=409286) s21_31 s31_42
private theorem s0_42 : Sum (candidate 8) 65537 8064 2202194 := join (a:=65537) (n:=4032) (m:=4032) (z:=982512) (w:=1219682) s0_21 s21_42
private theorem s42_43 : Sum (candidate 8) 73601 192 35826 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 8) 73793 192 41539 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 8) 73601 384 77365 := join (a:=73601) (n:=192) (m:=192) (z:=35826) (w:=41539) s42_43 s43_44
private theorem s44_45 : Sum (candidate 8) 73985 192 33337 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 8) 74177 192 28452 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 8) 74369 192 19295 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 8) 74177 384 47747 := join (a:=74177) (n:=192) (m:=192) (z:=28452) (w:=19295) s45_46 s46_47
private theorem s44_47 : Sum (candidate 8) 73985 576 81084 := join (a:=73985) (n:=192) (m:=384) (z:=33337) (w:=47747) s44_45 s45_47
private theorem s42_47 : Sum (candidate 8) 73601 960 158449 := join (a:=73601) (n:=384) (m:=576) (z:=77365) (w:=81084) s42_44 s44_47
private theorem s47_48 : Sum (candidate 8) 74561 192 24050 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 8) 74753 192 24600 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 8) 74561 384 48650 := join (a:=74561) (n:=192) (m:=192) (z:=24050) (w:=24600) s47_48 s48_49
private theorem s49_50 : Sum (candidate 8) 74945 192 32909 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 8) 75137 192 30387 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 8) 75329 192 30633 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 8) 75137 384 61020 := join (a:=75137) (n:=192) (m:=192) (z:=30387) (w:=30633) s50_51 s51_52
private theorem s49_52 : Sum (candidate 8) 74945 576 93929 := join (a:=74945) (n:=192) (m:=384) (z:=32909) (w:=61020) s49_50 s50_52
private theorem s47_52 : Sum (candidate 8) 74561 960 142579 := join (a:=74561) (n:=384) (m:=576) (z:=48650) (w:=93929) s47_49 s49_52
private theorem s42_52 : Sum (candidate 8) 73601 1920 301028 := join (a:=73601) (n:=960) (m:=960) (z:=158449) (w:=142579) s42_47 s47_52
private theorem s52_53 : Sum (candidate 8) 75521 192 43320 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 8) 75713 192 39207 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 8) 75521 384 82527 := join (a:=75521) (n:=192) (m:=192) (z:=43320) (w:=39207) s52_53 s53_54
private theorem s54_55 : Sum (candidate 8) 75905 192 34310 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 8) 76097 192 26737 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 8) 76289 192 10734 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 8) 76097 384 37471 := join (a:=76097) (n:=192) (m:=192) (z:=26737) (w:=10734) s55_56 s56_57
private theorem s54_57 : Sum (candidate 8) 75905 576 71781 := join (a:=75905) (n:=192) (m:=384) (z:=34310) (w:=37471) s54_55 s55_57
private theorem s52_57 : Sum (candidate 8) 75521 960 154308 := join (a:=75521) (n:=384) (m:=576) (z:=82527) (w:=71781) s52_54 s54_57
private theorem s57_58 : Sum (candidate 8) 76481 192 22024 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 8) 76673 192 28918 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 8) 76865 192 39534 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 8) 76673 384 68452 := join (a:=76673) (n:=192) (m:=192) (z:=28918) (w:=39534) s58_59 s59_60
private theorem s57_60 : Sum (candidate 8) 76481 576 90476 := join (a:=76481) (n:=192) (m:=384) (z:=22024) (w:=68452) s57_58 s58_60
private theorem s60_61 : Sum (candidate 8) 77057 192 35072 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 8) 77249 192 37922 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 8) 77441 192 37065 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 8) 77249 384 74987 := join (a:=77249) (n:=192) (m:=192) (z:=37922) (w:=37065) s61_62 s62_63
private theorem s60_63 : Sum (candidate 8) 77057 576 110059 := join (a:=77057) (n:=192) (m:=384) (z:=35072) (w:=74987) s60_61 s61_63
private theorem s57_63 : Sum (candidate 8) 76481 1152 200535 := join (a:=76481) (n:=576) (m:=576) (z:=90476) (w:=110059) s57_60 s60_63
private theorem s52_63 : Sum (candidate 8) 75521 2112 354843 := join (a:=75521) (n:=960) (m:=1152) (z:=154308) (w:=200535) s52_57 s57_63
private theorem s42_63 : Sum (candidate 8) 73601 4032 655871 := join (a:=73601) (n:=1920) (m:=2112) (z:=301028) (w:=354843) s42_52 s52_63
private theorem s63_64 : Sum (candidate 8) 77633 192 22584 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 8) 77825 192 29377 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 8) 77633 384 51961 := join (a:=77633) (n:=192) (m:=192) (z:=22584) (w:=29377) s63_64 s64_65
private theorem s65_66 : Sum (candidate 8) 78017 192 31837 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 8) 78209 192 31353 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 8) 78401 192 33082 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 8) 78209 384 64435 := join (a:=78209) (n:=192) (m:=192) (z:=31353) (w:=33082) s66_67 s67_68
private theorem s65_68 : Sum (candidate 8) 78017 576 96272 := join (a:=78017) (n:=192) (m:=384) (z:=31837) (w:=64435) s65_66 s66_68
private theorem s63_68 : Sum (candidate 8) 77633 960 148233 := join (a:=77633) (n:=384) (m:=576) (z:=51961) (w:=96272) s63_65 s65_68
private theorem s68_69 : Sum (candidate 8) 78593 192 24656 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 8) 78785 192 15006 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 8) 78977 192 15451 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 8) 78785 384 30457 := join (a:=78785) (n:=192) (m:=192) (z:=15006) (w:=15451) s69_70 s70_71
private theorem s68_71 : Sum (candidate 8) 78593 576 55113 := join (a:=78593) (n:=192) (m:=384) (z:=24656) (w:=30457) s68_69 s69_71
private theorem s71_72 : Sum (candidate 8) 79169 192 3446 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 8) 79361 192 (-990) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 8) 79553 192 4749 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 8) 79361 384 3759 := join (a:=79361) (n:=192) (m:=192) (z:=(-990)) (w:=4749) s72_73 s73_74
private theorem s71_74 : Sum (candidate 8) 79169 576 7205 := join (a:=79169) (n:=192) (m:=384) (z:=3446) (w:=3759) s71_72 s72_74
private theorem s68_74 : Sum (candidate 8) 78593 1152 62318 := join (a:=78593) (n:=576) (m:=576) (z:=55113) (w:=7205) s68_71 s71_74
private theorem s63_74 : Sum (candidate 8) 77633 2112 210551 := join (a:=77633) (n:=960) (m:=1152) (z:=148233) (w:=62318) s63_68 s68_74
private theorem s74_75 : Sum (candidate 8) 79745 192 (-2018) := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 8) 79937 192 (-5783) := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 8) 79745 384 (-7801) := join (a:=79745) (n:=192) (m:=192) (z:=(-2018)) (w:=(-5783)) s74_75 s75_76
private theorem s76_77 : Sum (candidate 8) 80129 192 (-10550) := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 8) 80321 192 (-15001) := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 8) 80513 192 (-18548) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 8) 80321 384 (-33549) := join (a:=80321) (n:=192) (m:=192) (z:=(-15001)) (w:=(-18548)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 8) 80129 576 (-44099) := join (a:=80129) (n:=192) (m:=384) (z:=(-10550)) (w:=(-33549)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 8) 79745 960 (-51900) := join (a:=79745) (n:=384) (m:=576) (z:=(-7801)) (w:=(-44099)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 8) 80705 192 (-23095) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 8) 80897 192 (-24326) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 8) 81089 192 (-31671) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 8) 80897 384 (-55997) := join (a:=80897) (n:=192) (m:=192) (z:=(-24326)) (w:=(-31671)) s80_81 s81_82
private theorem s79_82 : Sum (candidate 8) 80705 576 (-79092) := join (a:=80705) (n:=192) (m:=384) (z:=(-23095)) (w:=(-55997)) s79_80 s80_82
private theorem s82_83 : Sum (candidate 8) 81281 192 (-34122) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 8) 81473 192 (-35322) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 8) 81665 192 (-45061) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 8) 81473 384 (-80383) := join (a:=81473) (n:=192) (m:=192) (z:=(-35322)) (w:=(-45061)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 8) 81281 576 (-114505) := join (a:=81281) (n:=192) (m:=384) (z:=(-34122)) (w:=(-80383)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 8) 80705 1152 (-193597) := join (a:=80705) (n:=576) (m:=576) (z:=(-79092)) (w:=(-114505)) s79_82 s82_85
private theorem s74_85 : Sum (candidate 8) 79745 2112 (-245497) := join (a:=79745) (n:=960) (m:=1152) (z:=(-51900)) (w:=(-193597)) s74_79 s79_85
private theorem s63_85 : Sum (candidate 8) 77633 4224 (-34946) := join (a:=77633) (n:=2112) (m:=2112) (z:=210551) (w:=(-245497)) s63_74 s74_85
private theorem s42_85 : Sum (candidate 8) 73601 8256 620925 := join (a:=73601) (n:=4032) (m:=4224) (z:=655871) (w:=(-34946)) s42_63 s63_85
private theorem s0_85 : Sum (candidate 8) 65537 16320 2823119 := join (a:=65537) (n:=8064) (m:=8256) (z:=2202194) (w:=620925) s0_42 s42_85
private theorem s85_86 : Sum (candidate 8) 81857 192 (-51607) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 8) 82049 192 (-50275) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 8) 81857 384 (-101882) := join (a:=81857) (n:=192) (m:=192) (z:=(-51607)) (w:=(-50275)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 8) 82241 192 (-61283) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 8) 82433 192 (-61398) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 8) 82625 192 (-63655) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 8) 82433 384 (-125053) := join (a:=82433) (n:=192) (m:=192) (z:=(-61398)) (w:=(-63655)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 8) 82241 576 (-186336) := join (a:=82241) (n:=192) (m:=384) (z:=(-61283)) (w:=(-125053)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 8) 81857 960 (-288218) := join (a:=81857) (n:=384) (m:=576) (z:=(-101882)) (w:=(-186336)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 8) 82817 192 (-59595) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 8) 83009 192 (-56266) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 8) 82817 384 (-115861) := join (a:=82817) (n:=192) (m:=192) (z:=(-59595)) (w:=(-56266)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 8) 83201 192 (-62559) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 8) 83393 192 (-67910) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 8) 83585 192 (-56836) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 8) 83393 384 (-124746) := join (a:=83393) (n:=192) (m:=192) (z:=(-67910)) (w:=(-56836)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 8) 83201 576 (-187305) := join (a:=83201) (n:=192) (m:=384) (z:=(-62559)) (w:=(-124746)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 8) 82817 960 (-303166) := join (a:=82817) (n:=384) (m:=576) (z:=(-115861)) (w:=(-187305)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 8) 81857 1920 (-591384) := join (a:=81857) (n:=960) (m:=960) (z:=(-288218)) (w:=(-303166)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 8) 83777 192 (-47605) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 8) 83969 192 (-24982) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 8) 83777 384 (-72587) := join (a:=83777) (n:=192) (m:=192) (z:=(-47605)) (w:=(-24982)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 8) 84161 192 (-24156) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 8) 84353 192 (-17483) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 8) 84545 192 (-9127) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 8) 84353 384 (-26610) := join (a:=84353) (n:=192) (m:=192) (z:=(-17483)) (w:=(-9127)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 8) 84161 576 (-50766) := join (a:=84161) (n:=192) (m:=384) (z:=(-24156)) (w:=(-26610)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 8) 83777 960 (-123353) := join (a:=83777) (n:=384) (m:=576) (z:=(-72587)) (w:=(-50766)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 8) 84737 192 (-8961) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 8) 84929 192 (-8209) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 8) 85121 192 (-15412) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 8) 84929 384 (-23621) := join (a:=84929) (n:=192) (m:=192) (z:=(-8209)) (w:=(-15412)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 8) 84737 576 (-32582) := join (a:=84737) (n:=192) (m:=384) (z:=(-8961)) (w:=(-23621)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 8) 85313 192 (-14838) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 8) 85505 192 (-13461) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 8) 85697 192 (-20625) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 8) 85505 384 (-34086) := join (a:=85505) (n:=192) (m:=192) (z:=(-13461)) (w:=(-20625)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 8) 85313 576 (-48924) := join (a:=85313) (n:=192) (m:=384) (z:=(-14838)) (w:=(-34086)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 8) 84737 1152 (-81506) := join (a:=84737) (n:=576) (m:=576) (z:=(-32582)) (w:=(-48924)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 8) 83777 2112 (-204859) := join (a:=83777) (n:=960) (m:=1152) (z:=(-123353)) (w:=(-81506)) s95_100 s100_106
private theorem s85_106 : Sum (candidate 8) 81857 4032 (-796243) := join (a:=81857) (n:=1920) (m:=2112) (z:=(-591384)) (w:=(-204859)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 8) 85889 192 (-6193) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 8) 86081 192 (-2719) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 8) 85889 384 (-8912) := join (a:=85889) (n:=192) (m:=192) (z:=(-6193)) (w:=(-2719)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 8) 86273 192 (-8495) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 8) 86465 192 (-12037) := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 8) 86657 192 (-18143) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 8) 86465 384 (-30180) := join (a:=86465) (n:=192) (m:=192) (z:=(-12037)) (w:=(-18143)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 8) 86273 576 (-38675) := join (a:=86273) (n:=192) (m:=384) (z:=(-8495)) (w:=(-30180)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 8) 85889 960 (-47587) := join (a:=85889) (n:=384) (m:=576) (z:=(-8912)) (w:=(-38675)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 8) 86849 192 (-13583) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 8) 87041 192 (-8828) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 8) 87233 192 (-980) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 8) 87041 384 (-9808) := join (a:=87041) (n:=192) (m:=192) (z:=(-8828)) (w:=(-980)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 8) 86849 576 (-23391) := join (a:=86849) (n:=192) (m:=384) (z:=(-13583)) (w:=(-9808)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 8) 87425 192 8583 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 8) 87617 192 11102 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 8) 87809 192 5880 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 8) 87617 384 16982 := join (a:=87617) (n:=192) (m:=192) (z:=11102) (w:=5880) s115_116 s116_117
private theorem s114_117 : Sum (candidate 8) 87425 576 25565 := join (a:=87425) (n:=192) (m:=384) (z:=8583) (w:=16982) s114_115 s115_117
private theorem s111_117 : Sum (candidate 8) 86849 1152 2174 := join (a:=86849) (n:=576) (m:=576) (z:=(-23391)) (w:=25565) s111_114 s114_117
private theorem s106_117 : Sum (candidate 8) 85889 2112 (-45413) := join (a:=85889) (n:=960) (m:=1152) (z:=(-47587)) (w:=2174) s106_111 s111_117
private theorem s117_118 : Sum (candidate 8) 88001 192 (-4895) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 8) 88193 192 (-6226) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 8) 88001 384 (-11121) := join (a:=88001) (n:=192) (m:=192) (z:=(-4895)) (w:=(-6226)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 8) 88385 192 (-21933) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 8) 88577 192 (-28078) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 8) 88769 192 (-33482) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 8) 88577 384 (-61560) := join (a:=88577) (n:=192) (m:=192) (z:=(-28078)) (w:=(-33482)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 8) 88385 576 (-83493) := join (a:=88385) (n:=192) (m:=384) (z:=(-21933)) (w:=(-61560)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 8) 88001 960 (-94614) := join (a:=88001) (n:=384) (m:=576) (z:=(-11121)) (w:=(-83493)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 8) 88961 192 (-36503) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 8) 89153 192 (-42193) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 8) 89345 192 (-30734) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 8) 89153 384 (-72927) := join (a:=89153) (n:=192) (m:=192) (z:=(-42193)) (w:=(-30734)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 8) 88961 576 (-109430) := join (a:=88961) (n:=192) (m:=384) (z:=(-36503)) (w:=(-72927)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 8) 89537 192 (-17080) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 8) 89729 192 (-18435) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 8) 89921 192 (-21904) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 8) 89729 384 (-40339) := join (a:=89729) (n:=192) (m:=192) (z:=(-18435)) (w:=(-21904)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 8) 89537 576 (-57419) := join (a:=89537) (n:=192) (m:=384) (z:=(-17080)) (w:=(-40339)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 8) 88961 1152 (-166849) := join (a:=88961) (n:=576) (m:=576) (z:=(-109430)) (w:=(-57419)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 8) 88001 2112 (-261463) := join (a:=88001) (n:=960) (m:=1152) (z:=(-94614)) (w:=(-166849)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 8) 85889 4224 (-306876) := join (a:=85889) (n:=2112) (m:=2112) (z:=(-45413)) (w:=(-261463)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 8) 81857 8256 (-1103119) := join (a:=81857) (n:=4032) (m:=4224) (z:=(-796243)) (w:=(-306876)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 8) 90113 192 (-20214) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 8) 90305 192 (-21390) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 8) 90113 384 (-41604) := join (a:=90113) (n:=192) (m:=192) (z:=(-20214)) (w:=(-21390)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 8) 90497 192 (-18500) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 8) 90689 192 (-6154) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 8) 90881 192 (-6453) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 8) 90689 384 (-12607) := join (a:=90689) (n:=192) (m:=192) (z:=(-6154)) (w:=(-6453)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 8) 90497 576 (-31107) := join (a:=90497) (n:=192) (m:=384) (z:=(-18500)) (w:=(-12607)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 8) 90113 960 (-72711) := join (a:=90113) (n:=384) (m:=576) (z:=(-41604)) (w:=(-31107)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 8) 91073 192 (-3477) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 8) 91265 192 676 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 8) 91073 384 (-2801) := join (a:=91073) (n:=192) (m:=192) (z:=(-3477)) (w:=676) s133_134 s134_135
private theorem s135_136 : Sum (candidate 8) 91457 192 1784 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 8) 91649 192 823 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 8) 91841 192 113 := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 8) 91649 384 936 := join (a:=91649) (n:=192) (m:=192) (z:=823) (w:=113) s136_137 s137_138
private theorem s135_138 : Sum (candidate 8) 91457 576 2720 := join (a:=91457) (n:=192) (m:=384) (z:=1784) (w:=936) s135_136 s136_138
private theorem s133_138 : Sum (candidate 8) 91073 960 (-81) := join (a:=91073) (n:=384) (m:=576) (z:=(-2801)) (w:=2720) s133_135 s135_138
private theorem s128_138 : Sum (candidate 8) 90113 1920 (-72792) := join (a:=90113) (n:=960) (m:=960) (z:=(-72711)) (w:=(-81)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 8) 92033 192 (-4239) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 8) 92225 192 (-562) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 8) 92033 384 (-4801) := join (a:=92033) (n:=192) (m:=192) (z:=(-4239)) (w:=(-562)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 8) 92417 192 (-5426) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 8) 92609 192 (-13737) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 8) 92801 192 (-19086) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 8) 92609 384 (-32823) := join (a:=92609) (n:=192) (m:=192) (z:=(-13737)) (w:=(-19086)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 8) 92417 576 (-38249) := join (a:=92417) (n:=192) (m:=384) (z:=(-5426)) (w:=(-32823)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 8) 92033 960 (-43050) := join (a:=92033) (n:=384) (m:=576) (z:=(-4801)) (w:=(-38249)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 8) 92993 192 (-20963) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 8) 93185 192 (-10818) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 8) 93377 192 (-6133) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 8) 93185 384 (-16951) := join (a:=93185) (n:=192) (m:=192) (z:=(-10818)) (w:=(-6133)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 8) 92993 576 (-37914) := join (a:=92993) (n:=192) (m:=384) (z:=(-20963)) (w:=(-16951)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 8) 93569 192 (-5111) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 8) 93761 192 (-406) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 8) 93953 192 (-11885) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 8) 93761 384 (-12291) := join (a:=93761) (n:=192) (m:=192) (z:=(-406)) (w:=(-11885)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 8) 93569 576 (-17402) := join (a:=93569) (n:=192) (m:=384) (z:=(-5111)) (w:=(-12291)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 8) 92993 1152 (-55316) := join (a:=92993) (n:=576) (m:=576) (z:=(-37914)) (w:=(-17402)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 8) 92033 2112 (-98366) := join (a:=92033) (n:=960) (m:=1152) (z:=(-43050)) (w:=(-55316)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 8) 90113 4032 (-171158) := join (a:=90113) (n:=1920) (m:=2112) (z:=(-72792)) (w:=(-98366)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 8) 94145 192 (-25161) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 8) 94337 192 (-25422) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 8) 94145 384 (-50583) := join (a:=94145) (n:=192) (m:=192) (z:=(-25161)) (w:=(-25422)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 8) 94529 192 (-16904) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 8) 94721 192 (-26238) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 8) 94913 192 (-22663) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 8) 94721 384 (-48901) := join (a:=94721) (n:=192) (m:=192) (z:=(-26238)) (w:=(-22663)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 8) 94529 576 (-65805) := join (a:=94529) (n:=192) (m:=384) (z:=(-16904)) (w:=(-48901)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 8) 94145 960 (-116388) := join (a:=94145) (n:=384) (m:=576) (z:=(-50583)) (w:=(-65805)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 8) 95105 192 (-14927) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 8) 95297 192 (-17201) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 8) 95489 192 (-17418) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 8) 95297 384 (-34619) := join (a:=95297) (n:=192) (m:=192) (z:=(-17201)) (w:=(-17418)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 8) 95105 576 (-49546) := join (a:=95105) (n:=192) (m:=384) (z:=(-14927)) (w:=(-34619)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 8) 95681 192 (-22411) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 8) 95873 192 (-19626) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 8) 96065 192 (-19066) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 8) 95873 384 (-38692) := join (a:=95873) (n:=192) (m:=192) (z:=(-19626)) (w:=(-19066)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 8) 95681 576 (-61103) := join (a:=95681) (n:=192) (m:=384) (z:=(-22411)) (w:=(-38692)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 8) 95105 1152 (-110649) := join (a:=95105) (n:=576) (m:=576) (z:=(-49546)) (w:=(-61103)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 8) 94145 2112 (-227037) := join (a:=94145) (n:=960) (m:=1152) (z:=(-116388)) (w:=(-110649)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 8) 96257 192 (-23239) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 8) 96449 192 (-26226) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 8) 96257 384 (-49465) := join (a:=96257) (n:=192) (m:=192) (z:=(-23239)) (w:=(-26226)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 8) 96641 192 (-33952) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 8) 96833 192 (-33871) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 8) 97025 192 (-39836) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 8) 96833 384 (-73707) := join (a:=96833) (n:=192) (m:=192) (z:=(-33871)) (w:=(-39836)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 8) 96641 576 (-107659) := join (a:=96641) (n:=192) (m:=384) (z:=(-33952)) (w:=(-73707)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 8) 96257 960 (-157124) := join (a:=96257) (n:=384) (m:=576) (z:=(-49465)) (w:=(-107659)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 8) 97217 192 (-34453) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 8) 97409 192 (-31196) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 8) 97601 192 (-29408) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 8) 97409 384 (-60604) := join (a:=97409) (n:=192) (m:=192) (z:=(-31196)) (w:=(-29408)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 8) 97217 576 (-95057) := join (a:=97217) (n:=192) (m:=384) (z:=(-34453)) (w:=(-60604)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 8) 97793 192 (-21686) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 8) 97985 192 (-27380) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 8) 98177 128 (-20963) := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 8) 97985 320 (-48343) := join (a:=97985) (n:=192) (m:=128) (z:=(-27380)) (w:=(-20963)) s169_170 s170_171
private theorem s168_171 : Sum (candidate 8) 97793 512 (-70029) := join (a:=97793) (n:=192) (m:=320) (z:=(-21686)) (w:=(-48343)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 8) 97217 1088 (-165086) := join (a:=97217) (n:=576) (m:=512) (z:=(-95057)) (w:=(-70029)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 8) 96257 2048 (-322210) := join (a:=96257) (n:=960) (m:=1088) (z:=(-157124)) (w:=(-165086)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 8) 94145 4160 (-549247) := join (a:=94145) (n:=2112) (m:=2048) (z:=(-227037)) (w:=(-322210)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 8) 90113 8192 (-720405) := join (a:=90113) (n:=4032) (m:=4160) (z:=(-171158)) (w:=(-549247)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 8) 81857 16448 (-1823524) := join (a:=81857) (n:=8256) (m:=8192) (z:=(-1103119)) (w:=(-720405)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 8) 65537 32768 999595 := join (a:=65537) (n:=16320) (m:=16448) (z:=2823119) (w:=(-1823524)) s0_85 s85_171
public theorem bound : Sum (candidate 8) 65537 32768 999595 := s0_171
end ButheNumeric.Rect.RectHead8Part02
