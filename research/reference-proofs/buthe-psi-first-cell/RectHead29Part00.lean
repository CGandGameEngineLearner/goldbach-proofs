module
public import RectOps
namespace ButheNumeric.Rect.RectHead29Part00
private theorem s0_1 : Sum (candidate 29) 1 192 (-18622) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 29) 193 192 47422 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 29) 1 384 28800 := join (a:=1) (n:=192) (m:=192) (z:=(-18622)) (w:=47422) s0_1 s1_2
private theorem s2_3 : Sum (candidate 29) 385 192 (-6117) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 29) 577 192 (-66263) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 29) 769 192 102853 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 29) 577 384 36590 := join (a:=577) (n:=192) (m:=192) (z:=(-66263)) (w:=102853) s3_4 s4_5
private theorem s2_5 : Sum (candidate 29) 385 576 30473 := join (a:=385) (n:=192) (m:=384) (z:=(-6117)) (w:=36590) s2_3 s3_5
private theorem s0_5 : Sum (candidate 29) 1 960 59273 := join (a:=1) (n:=384) (m:=576) (z:=28800) (w:=30473) s0_2 s2_5
private theorem s5_6 : Sum (candidate 29) 961 192 (-131317) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 29) 1153 192 45647 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 29) 961 384 (-85670) := join (a:=961) (n:=192) (m:=192) (z:=(-131317)) (w:=45647) s5_6 s6_7
private theorem s7_8 : Sum (candidate 29) 1345 192 88819 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 29) 1537 192 (-52622) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 29) 1729 192 (-84909) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 29) 1537 384 (-137531) := join (a:=1537) (n:=192) (m:=192) (z:=(-52622)) (w:=(-84909)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 29) 1345 576 (-48712) := join (a:=1345) (n:=192) (m:=384) (z:=88819) (w:=(-137531)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 29) 961 960 (-134382) := join (a:=961) (n:=384) (m:=576) (z:=(-85670)) (w:=(-48712)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 29) 1 1920 (-75109) := join (a:=1) (n:=960) (m:=960) (z:=59273) (w:=(-134382)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 29) 1921 192 2322 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 29) 2113 192 123067 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 29) 1921 384 125389 := join (a:=1921) (n:=192) (m:=192) (z:=2322) (w:=123067) s10_11 s11_12
private theorem s12_13 : Sum (candidate 29) 2305 192 79509 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 29) 2497 192 (-88130) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 29) 2689 192 (-145151) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 29) 2497 384 (-233281) := join (a:=2497) (n:=192) (m:=192) (z:=(-88130)) (w:=(-145151)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 29) 2305 576 (-153772) := join (a:=2305) (n:=192) (m:=384) (z:=79509) (w:=(-233281)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 29) 1921 960 (-28383) := join (a:=1921) (n:=384) (m:=576) (z:=125389) (w:=(-153772)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 29) 2881 192 (-60717) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 29) 3073 192 58651 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 29) 3265 192 189198 := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 29) 3073 384 247849 := join (a:=3073) (n:=192) (m:=192) (z:=58651) (w:=189198) s16_17 s17_18
private theorem s15_18 : Sum (candidate 29) 2881 576 187132 := join (a:=2881) (n:=192) (m:=384) (z:=(-60717)) (w:=247849) s15_16 s16_18
private theorem s18_19 : Sum (candidate 29) 3457 192 66382 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 29) 3649 192 (-59689) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 29) 3841 192 (-94785) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 29) 3649 384 (-154474) := join (a:=3649) (n:=192) (m:=192) (z:=(-59689)) (w:=(-94785)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 29) 3457 576 (-88092) := join (a:=3457) (n:=192) (m:=384) (z:=66382) (w:=(-154474)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 29) 2881 1152 99040 := join (a:=2881) (n:=576) (m:=576) (z:=187132) (w:=(-88092)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 29) 1921 2112 70657 := join (a:=1921) (n:=960) (m:=1152) (z:=(-28383)) (w:=99040) s10_15 s15_21
private theorem s0_21 : Sum (candidate 29) 1 4032 (-4452) := join (a:=1) (n:=1920) (m:=2112) (z:=(-75109)) (w:=70657) s0_10 s10_21
private theorem s21_22 : Sum (candidate 29) 4033 192 12317 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 29) 4225 192 (-15778) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 29) 4033 384 (-3461) := join (a:=4033) (n:=192) (m:=192) (z:=12317) (w:=(-15778)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 29) 4417 192 (-33484) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 29) 4609 192 (-105069) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 29) 4801 192 (-86366) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 29) 4609 384 (-191435) := join (a:=4609) (n:=192) (m:=192) (z:=(-105069)) (w:=(-86366)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 29) 4417 576 (-224919) := join (a:=4417) (n:=192) (m:=384) (z:=(-33484)) (w:=(-191435)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 29) 4033 960 (-228380) := join (a:=4033) (n:=384) (m:=576) (z:=(-3461)) (w:=(-224919)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 29) 4993 192 88312 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 29) 5185 192 161783 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 29) 4993 384 250095 := join (a:=4993) (n:=192) (m:=192) (z:=88312) (w:=161783) s26_27 s27_28
private theorem s28_29 : Sum (candidate 29) 5377 192 64992 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 29) 5569 192 36916 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 29) 5761 192 71680 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 29) 5569 384 108596 := join (a:=5569) (n:=192) (m:=192) (z:=36916) (w:=71680) s29_30 s30_31
private theorem s28_31 : Sum (candidate 29) 5377 576 173588 := join (a:=5377) (n:=192) (m:=384) (z:=64992) (w:=108596) s28_29 s29_31
private theorem s26_31 : Sum (candidate 29) 4993 960 423683 := join (a:=4993) (n:=384) (m:=576) (z:=250095) (w:=173588) s26_28 s28_31
private theorem s21_31 : Sum (candidate 29) 4033 1920 195303 := join (a:=4033) (n:=960) (m:=960) (z:=(-228380)) (w:=423683) s21_26 s26_31
private theorem s31_32 : Sum (candidate 29) 5953 192 53692 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 29) 6145 192 (-67566) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 29) 5953 384 (-13874) := join (a:=5953) (n:=192) (m:=192) (z:=53692) (w:=(-67566)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 29) 6337 192 (-125882) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 29) 6529 192 (-98560) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 29) 6721 192 (-112262) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 29) 6529 384 (-210822) := join (a:=6529) (n:=192) (m:=192) (z:=(-98560)) (w:=(-112262)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 29) 6337 576 (-336704) := join (a:=6337) (n:=192) (m:=384) (z:=(-125882)) (w:=(-210822)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 29) 5953 960 (-350578) := join (a:=5953) (n:=384) (m:=576) (z:=(-13874)) (w:=(-336704)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 29) 6913 192 (-88462) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 29) 7105 192 (-21330) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 29) 7297 192 23732 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 29) 7105 384 2402 := join (a:=7105) (n:=192) (m:=192) (z:=(-21330)) (w:=23732) s37_38 s38_39
private theorem s36_39 : Sum (candidate 29) 6913 576 (-86060) := join (a:=6913) (n:=192) (m:=384) (z:=(-88462)) (w:=2402) s36_37 s37_39
private theorem s39_40 : Sum (candidate 29) 7489 192 66379 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 29) 7681 192 69284 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 29) 7873 192 87541 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 29) 7681 384 156825 := join (a:=7681) (n:=192) (m:=192) (z:=69284) (w:=87541) s40_41 s41_42
private theorem s39_42 : Sum (candidate 29) 7489 576 223204 := join (a:=7489) (n:=192) (m:=384) (z:=66379) (w:=156825) s39_40 s40_42
private theorem s36_42 : Sum (candidate 29) 6913 1152 137144 := join (a:=6913) (n:=576) (m:=576) (z:=(-86060)) (w:=223204) s36_39 s39_42
private theorem s31_42 : Sum (candidate 29) 5953 2112 (-213434) := join (a:=5953) (n:=960) (m:=1152) (z:=(-350578)) (w:=137144) s31_36 s36_42
private theorem s21_42 : Sum (candidate 29) 4033 4032 (-18131) := join (a:=4033) (n:=1920) (m:=2112) (z:=195303) (w:=(-213434)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 29) 1 8064 (-22583) := join (a:=1) (n:=4032) (m:=4032) (z:=(-4452)) (w:=(-18131)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 29) 8065 192 45210 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 29) 8257 192 36509 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 29) 8065 384 81719 := join (a:=8065) (n:=192) (m:=192) (z:=45210) (w:=36509) s42_43 s43_44
private theorem s44_45 : Sum (candidate 29) 8449 192 36957 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 29) 8641 192 16301 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 29) 8833 192 26334 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 29) 8641 384 42635 := join (a:=8641) (n:=192) (m:=192) (z:=16301) (w:=26334) s45_46 s46_47
private theorem s44_47 : Sum (candidate 29) 8449 576 79592 := join (a:=8449) (n:=192) (m:=384) (z:=36957) (w:=42635) s44_45 s45_47
private theorem s42_47 : Sum (candidate 29) 8065 960 161311 := join (a:=8065) (n:=384) (m:=576) (z:=81719) (w:=79592) s42_44 s44_47
private theorem s47_48 : Sum (candidate 29) 9025 192 14350 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 29) 9217 192 (-846) := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 29) 9025 384 13504 := join (a:=9025) (n:=192) (m:=192) (z:=14350) (w:=(-846)) s47_48 s48_49
private theorem s49_50 : Sum (candidate 29) 9409 192 17827 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 29) 9601 192 24420 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 29) 9793 192 (-55021) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 29) 9601 384 (-30601) := join (a:=9601) (n:=192) (m:=192) (z:=24420) (w:=(-55021)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 29) 9409 576 (-12774) := join (a:=9409) (n:=192) (m:=384) (z:=17827) (w:=(-30601)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 29) 9025 960 730 := join (a:=9025) (n:=384) (m:=576) (z:=13504) (w:=(-12774)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 29) 8065 1920 162041 := join (a:=8065) (n:=960) (m:=960) (z:=161311) (w:=730) s42_47 s47_52
private theorem s52_53 : Sum (candidate 29) 9985 192 (-74807) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 29) 10177 192 (-61914) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 29) 9985 384 (-136721) := join (a:=9985) (n:=192) (m:=192) (z:=(-74807)) (w:=(-61914)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 29) 10369 192 (-105338) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 29) 10561 192 (-116046) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 29) 10753 192 (-48851) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 29) 10561 384 (-164897) := join (a:=10561) (n:=192) (m:=192) (z:=(-116046)) (w:=(-48851)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 29) 10369 576 (-270235) := join (a:=10369) (n:=192) (m:=384) (z:=(-105338)) (w:=(-164897)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 29) 9985 960 (-406956) := join (a:=9985) (n:=384) (m:=576) (z:=(-136721)) (w:=(-270235)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 29) 10945 192 12689 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 29) 11137 192 58878 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 29) 11329 192 43063 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 29) 11137 384 101941 := join (a:=11137) (n:=192) (m:=192) (z:=58878) (w:=43063) s58_59 s59_60
private theorem s57_60 : Sum (candidate 29) 10945 576 114630 := join (a:=10945) (n:=192) (m:=384) (z:=12689) (w:=101941) s57_58 s58_60
private theorem s60_61 : Sum (candidate 29) 11521 192 7922 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 29) 11713 192 (-2345) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 29) 11905 192 (-30469) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 29) 11713 384 (-32814) := join (a:=11713) (n:=192) (m:=192) (z:=(-2345)) (w:=(-30469)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 29) 11521 576 (-24892) := join (a:=11521) (n:=192) (m:=384) (z:=7922) (w:=(-32814)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 29) 10945 1152 89738 := join (a:=10945) (n:=576) (m:=576) (z:=114630) (w:=(-24892)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 29) 9985 2112 (-317218) := join (a:=9985) (n:=960) (m:=1152) (z:=(-406956)) (w:=89738) s52_57 s57_63
private theorem s42_63 : Sum (candidate 29) 8065 4032 (-155177) := join (a:=8065) (n:=1920) (m:=2112) (z:=162041) (w:=(-317218)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 29) 12097 192 (-10629) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 29) 12289 192 34399 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 29) 12097 384 23770 := join (a:=12097) (n:=192) (m:=192) (z:=(-10629)) (w:=34399) s63_64 s64_65
private theorem s65_66 : Sum (candidate 29) 12481 192 12989 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 29) 12673 192 8139 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 29) 12865 192 16296 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 29) 12673 384 24435 := join (a:=12673) (n:=192) (m:=192) (z:=8139) (w:=16296) s66_67 s67_68
private theorem s65_68 : Sum (candidate 29) 12481 576 37424 := join (a:=12481) (n:=192) (m:=384) (z:=12989) (w:=24435) s65_66 s66_68
private theorem s63_68 : Sum (candidate 29) 12097 960 61194 := join (a:=12097) (n:=384) (m:=576) (z:=23770) (w:=37424) s63_65 s65_68
private theorem s68_69 : Sum (candidate 29) 13057 192 37816 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 29) 13249 192 43316 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 29) 13441 192 71147 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 29) 13249 384 114463 := join (a:=13249) (n:=192) (m:=192) (z:=43316) (w:=71147) s69_70 s70_71
private theorem s68_71 : Sum (candidate 29) 13057 576 152279 := join (a:=13057) (n:=192) (m:=384) (z:=37816) (w:=114463) s68_69 s69_71
private theorem s71_72 : Sum (candidate 29) 13633 192 64340 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 29) 13825 192 60952 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 29) 14017 192 64085 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 29) 13825 384 125037 := join (a:=13825) (n:=192) (m:=192) (z:=60952) (w:=64085) s72_73 s73_74
private theorem s71_74 : Sum (candidate 29) 13633 576 189377 := join (a:=13633) (n:=192) (m:=384) (z:=64340) (w:=125037) s71_72 s72_74
private theorem s68_74 : Sum (candidate 29) 13057 1152 341656 := join (a:=13057) (n:=576) (m:=576) (z:=152279) (w:=189377) s68_71 s71_74
private theorem s63_74 : Sum (candidate 29) 12097 2112 402850 := join (a:=12097) (n:=960) (m:=1152) (z:=61194) (w:=341656) s63_68 s68_74
private theorem s74_75 : Sum (candidate 29) 14209 192 56622 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 29) 14401 192 55249 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 29) 14209 384 111871 := join (a:=14209) (n:=192) (m:=192) (z:=56622) (w:=55249) s74_75 s75_76
private theorem s76_77 : Sum (candidate 29) 14593 192 22933 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 29) 14785 192 (-23301) := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 29) 14977 192 (-42017) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 29) 14785 384 (-65318) := join (a:=14785) (n:=192) (m:=192) (z:=(-23301)) (w:=(-42017)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 29) 14593 576 (-42385) := join (a:=14593) (n:=192) (m:=384) (z:=22933) (w:=(-65318)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 29) 14209 960 69486 := join (a:=14209) (n:=384) (m:=576) (z:=111871) (w:=(-42385)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 29) 15169 192 (-37483) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 29) 15361 192 (-19859) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 29) 15553 192 (-48265) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 29) 15361 384 (-68124) := join (a:=15361) (n:=192) (m:=192) (z:=(-19859)) (w:=(-48265)) s80_81 s81_82
private theorem s79_82 : Sum (candidate 29) 15169 576 (-105607) := join (a:=15169) (n:=192) (m:=384) (z:=(-37483)) (w:=(-68124)) s79_80 s80_82
private theorem s82_83 : Sum (candidate 29) 15745 192 (-62527) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 29) 15937 192 (-80240) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 29) 16129 192 (-80139) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 29) 15937 384 (-160379) := join (a:=15937) (n:=192) (m:=192) (z:=(-80240)) (w:=(-80139)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 29) 15745 576 (-222906) := join (a:=15745) (n:=192) (m:=384) (z:=(-62527)) (w:=(-160379)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 29) 15169 1152 (-328513) := join (a:=15169) (n:=576) (m:=576) (z:=(-105607)) (w:=(-222906)) s79_82 s82_85
private theorem s74_85 : Sum (candidate 29) 14209 2112 (-259027) := join (a:=14209) (n:=960) (m:=1152) (z:=69486) (w:=(-328513)) s74_79 s79_85
private theorem s63_85 : Sum (candidate 29) 12097 4224 143823 := join (a:=12097) (n:=2112) (m:=2112) (z:=402850) (w:=(-259027)) s63_74 s74_85
private theorem s42_85 : Sum (candidate 29) 8065 8256 (-11354) := join (a:=8065) (n:=4032) (m:=4224) (z:=(-155177)) (w:=143823) s42_63 s63_85
private theorem s0_85 : Sum (candidate 29) 1 16320 (-33937) := join (a:=1) (n:=8064) (m:=8256) (z:=(-22583)) (w:=(-11354)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 29) 16321 192 (-76358) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 29) 16513 192 (-61589) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 29) 16321 384 (-137947) := join (a:=16321) (n:=192) (m:=192) (z:=(-76358)) (w:=(-61589)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 29) 16705 192 (-53234) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 29) 16897 192 (-67801) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 29) 17089 192 (-56027) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 29) 16897 384 (-123828) := join (a:=16897) (n:=192) (m:=192) (z:=(-67801)) (w:=(-56027)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 29) 16705 576 (-177062) := join (a:=16705) (n:=192) (m:=384) (z:=(-53234)) (w:=(-123828)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 29) 16321 960 (-315009) := join (a:=16321) (n:=384) (m:=576) (z:=(-137947)) (w:=(-177062)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 29) 17281 192 (-43455) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 29) 17473 192 (-51449) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 29) 17281 384 (-94904) := join (a:=17281) (n:=192) (m:=192) (z:=(-43455)) (w:=(-51449)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 29) 17665 192 (-42707) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 29) 17857 192 (-26786) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 29) 18049 192 6251 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 29) 17857 384 (-20535) := join (a:=17857) (n:=192) (m:=192) (z:=(-26786)) (w:=6251) s93_94 s94_95
private theorem s92_95 : Sum (candidate 29) 17665 576 (-63242) := join (a:=17665) (n:=192) (m:=384) (z:=(-42707)) (w:=(-20535)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 29) 17281 960 (-158146) := join (a:=17281) (n:=384) (m:=576) (z:=(-94904)) (w:=(-63242)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 29) 16321 1920 (-473155) := join (a:=16321) (n:=960) (m:=960) (z:=(-315009)) (w:=(-158146)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 29) 18241 192 22298 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 29) 18433 192 40812 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 29) 18241 384 63110 := join (a:=18241) (n:=192) (m:=192) (z:=22298) (w:=40812) s95_96 s96_97
private theorem s97_98 : Sum (candidate 29) 18625 192 61663 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 29) 18817 192 66118 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 29) 19009 192 79230 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 29) 18817 384 145348 := join (a:=18817) (n:=192) (m:=192) (z:=66118) (w:=79230) s98_99 s99_100
private theorem s97_100 : Sum (candidate 29) 18625 576 207011 := join (a:=18625) (n:=192) (m:=384) (z:=61663) (w:=145348) s97_98 s98_100
private theorem s95_100 : Sum (candidate 29) 18241 960 270121 := join (a:=18241) (n:=384) (m:=576) (z:=63110) (w:=207011) s95_97 s97_100
private theorem s100_101 : Sum (candidate 29) 19201 192 92583 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 29) 19393 192 85971 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 29) 19585 192 58886 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 29) 19393 384 144857 := join (a:=19393) (n:=192) (m:=192) (z:=85971) (w:=58886) s101_102 s102_103
private theorem s100_103 : Sum (candidate 29) 19201 576 237440 := join (a:=19201) (n:=192) (m:=384) (z:=92583) (w:=144857) s100_101 s101_103
private theorem s103_104 : Sum (candidate 29) 19777 192 57580 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 29) 19969 192 25572 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 29) 20161 192 20284 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 29) 19969 384 45856 := join (a:=19969) (n:=192) (m:=192) (z:=25572) (w:=20284) s104_105 s105_106
private theorem s103_106 : Sum (candidate 29) 19777 576 103436 := join (a:=19777) (n:=192) (m:=384) (z:=57580) (w:=45856) s103_104 s104_106
private theorem s100_106 : Sum (candidate 29) 19201 1152 340876 := join (a:=19201) (n:=576) (m:=576) (z:=237440) (w:=103436) s100_103 s103_106
private theorem s95_106 : Sum (candidate 29) 18241 2112 610997 := join (a:=18241) (n:=960) (m:=1152) (z:=270121) (w:=340876) s95_100 s100_106
private theorem s85_106 : Sum (candidate 29) 16321 4032 137842 := join (a:=16321) (n:=1920) (m:=2112) (z:=(-473155)) (w:=610997) s85_95 s95_106
private theorem s106_107 : Sum (candidate 29) 20353 192 32212 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 29) 20545 192 26384 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 29) 20353 384 58596 := join (a:=20353) (n:=192) (m:=192) (z:=32212) (w:=26384) s106_107 s107_108
private theorem s108_109 : Sum (candidate 29) 20737 192 36086 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 29) 20929 192 23931 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 29) 21121 192 33031 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 29) 20929 384 56962 := join (a:=20929) (n:=192) (m:=192) (z:=23931) (w:=33031) s109_110 s110_111
private theorem s108_111 : Sum (candidate 29) 20737 576 93048 := join (a:=20737) (n:=192) (m:=384) (z:=36086) (w:=56962) s108_109 s109_111
private theorem s106_111 : Sum (candidate 29) 20353 960 151644 := join (a:=20353) (n:=384) (m:=576) (z:=58596) (w:=93048) s106_108 s108_111
private theorem s111_112 : Sum (candidate 29) 21313 192 31334 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 29) 21505 192 31868 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 29) 21697 192 14079 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 29) 21505 384 45947 := join (a:=21505) (n:=192) (m:=192) (z:=31868) (w:=14079) s112_113 s113_114
private theorem s111_114 : Sum (candidate 29) 21313 576 77281 := join (a:=21313) (n:=192) (m:=384) (z:=31334) (w:=45947) s111_112 s112_114
private theorem s114_115 : Sum (candidate 29) 21889 192 226 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 29) 22081 192 (-14539) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 29) 22273 192 (-28637) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 29) 22081 384 (-43176) := join (a:=22081) (n:=192) (m:=192) (z:=(-14539)) (w:=(-28637)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 29) 21889 576 (-42950) := join (a:=21889) (n:=192) (m:=384) (z:=226) (w:=(-43176)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 29) 21313 1152 34331 := join (a:=21313) (n:=576) (m:=576) (z:=77281) (w:=(-42950)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 29) 20353 2112 185975 := join (a:=20353) (n:=960) (m:=1152) (z:=151644) (w:=34331) s106_111 s111_117
private theorem s117_118 : Sum (candidate 29) 22465 192 (-43528) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 29) 22657 192 (-60626) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 29) 22465 384 (-104154) := join (a:=22465) (n:=192) (m:=192) (z:=(-43528)) (w:=(-60626)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 29) 22849 192 (-60890) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 29) 23041 192 (-43851) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 29) 23233 192 (-14435) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 29) 23041 384 (-58286) := join (a:=23041) (n:=192) (m:=192) (z:=(-43851)) (w:=(-14435)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 29) 22849 576 (-119176) := join (a:=22849) (n:=192) (m:=384) (z:=(-60890)) (w:=(-58286)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 29) 22465 960 (-223330) := join (a:=22465) (n:=384) (m:=576) (z:=(-104154)) (w:=(-119176)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 29) 23425 192 (-12600) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 29) 23617 192 (-10098) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 29) 23809 192 (-13512) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 29) 23617 384 (-23610) := join (a:=23617) (n:=192) (m:=192) (z:=(-10098)) (w:=(-13512)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 29) 23425 576 (-36210) := join (a:=23425) (n:=192) (m:=384) (z:=(-12600)) (w:=(-23610)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 29) 24001 192 224 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 29) 24193 192 91 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 29) 24385 192 (-29248) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 29) 24193 384 (-29157) := join (a:=24193) (n:=192) (m:=192) (z:=91) (w:=(-29248)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 29) 24001 576 (-28933) := join (a:=24001) (n:=192) (m:=384) (z:=224) (w:=(-29157)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 29) 23425 1152 (-65143) := join (a:=23425) (n:=576) (m:=576) (z:=(-36210)) (w:=(-28933)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 29) 22465 2112 (-288473) := join (a:=22465) (n:=960) (m:=1152) (z:=(-223330)) (w:=(-65143)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 29) 20353 4224 (-102498) := join (a:=20353) (n:=2112) (m:=2112) (z:=185975) (w:=(-288473)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 29) 16321 8256 35344 := join (a:=16321) (n:=4032) (m:=4224) (z:=137842) (w:=(-102498)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 29) 24577 192 (-29845) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 29) 24769 192 (-20710) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 29) 24577 384 (-50555) := join (a:=24577) (n:=192) (m:=192) (z:=(-29845)) (w:=(-20710)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 29) 24961 192 (-9662) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 29) 25153 192 359 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 29) 25345 192 (-2314) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 29) 25153 384 (-1955) := join (a:=25153) (n:=192) (m:=192) (z:=359) (w:=(-2314)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 29) 24961 576 (-11617) := join (a:=24961) (n:=192) (m:=384) (z:=(-9662)) (w:=(-1955)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 29) 24577 960 (-62172) := join (a:=24577) (n:=384) (m:=576) (z:=(-50555)) (w:=(-11617)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 29) 25537 192 (-17054) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 29) 25729 192 (-4448) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 29) 25537 384 (-21502) := join (a:=25537) (n:=192) (m:=192) (z:=(-17054)) (w:=(-4448)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 29) 25921 192 (-20024) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 29) 26113 192 (-20937) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 29) 26305 192 (-19232) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 29) 26113 384 (-40169) := join (a:=26113) (n:=192) (m:=192) (z:=(-20937)) (w:=(-19232)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 29) 25921 576 (-60193) := join (a:=25921) (n:=192) (m:=384) (z:=(-20024)) (w:=(-40169)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 29) 25537 960 (-81695) := join (a:=25537) (n:=384) (m:=576) (z:=(-21502)) (w:=(-60193)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 29) 24577 1920 (-143867) := join (a:=24577) (n:=960) (m:=960) (z:=(-62172)) (w:=(-81695)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 29) 26497 192 (-24365) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 29) 26689 192 (-35688) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 29) 26497 384 (-60053) := join (a:=26497) (n:=192) (m:=192) (z:=(-24365)) (w:=(-35688)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 29) 26881 192 (-26948) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 29) 27073 192 (-34966) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 29) 27265 192 (-21959) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 29) 27073 384 (-56925) := join (a:=27073) (n:=192) (m:=192) (z:=(-34966)) (w:=(-21959)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 29) 26881 576 (-83873) := join (a:=26881) (n:=192) (m:=384) (z:=(-26948)) (w:=(-56925)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 29) 26497 960 (-143926) := join (a:=26497) (n:=384) (m:=576) (z:=(-60053)) (w:=(-83873)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 29) 27457 192 (-5566) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 29) 27649 192 8052 := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 29) 27841 192 (-626) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 29) 27649 384 7426 := join (a:=27649) (n:=192) (m:=192) (z:=8052) (w:=(-626)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 29) 27457 576 1860 := join (a:=27457) (n:=192) (m:=384) (z:=(-5566)) (w:=7426) s143_144 s144_146
private theorem s146_147 : Sum (candidate 29) 28033 192 (-12495) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 29) 28225 192 (-18639) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 29) 28417 192 (-6852) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 29) 28225 384 (-25491) := join (a:=28225) (n:=192) (m:=192) (z:=(-18639)) (w:=(-6852)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 29) 28033 576 (-37986) := join (a:=28033) (n:=192) (m:=384) (z:=(-12495)) (w:=(-25491)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 29) 27457 1152 (-36126) := join (a:=27457) (n:=576) (m:=576) (z:=1860) (w:=(-37986)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 29) 26497 2112 (-180052) := join (a:=26497) (n:=960) (m:=1152) (z:=(-143926)) (w:=(-36126)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 29) 24577 4032 (-323919) := join (a:=24577) (n:=1920) (m:=2112) (z:=(-143867)) (w:=(-180052)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 29) 28609 192 (-24286) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 29) 28801 192 (-29903) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 29) 28609 384 (-54189) := join (a:=28609) (n:=192) (m:=192) (z:=(-24286)) (w:=(-29903)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 29) 28993 192 (-28432) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 29) 29185 192 (-2919) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 29) 29377 192 (-8788) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 29) 29185 384 (-11707) := join (a:=29185) (n:=192) (m:=192) (z:=(-2919)) (w:=(-8788)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 29) 28993 576 (-40139) := join (a:=28993) (n:=192) (m:=384) (z:=(-28432)) (w:=(-11707)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 29) 28609 960 (-94328) := join (a:=28609) (n:=384) (m:=576) (z:=(-54189)) (w:=(-40139)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 29) 29569 192 (-1902) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 29) 29761 192 13922 := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 29) 29953 192 8626 := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 29) 29761 384 22548 := join (a:=29761) (n:=192) (m:=192) (z:=13922) (w:=8626) s155_156 s156_157
private theorem s154_157 : Sum (candidate 29) 29569 576 20646 := join (a:=29569) (n:=192) (m:=384) (z:=(-1902)) (w:=22548) s154_155 s155_157
private theorem s157_158 : Sum (candidate 29) 30145 192 (-4569) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 29) 30337 192 1037 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 29) 30529 192 10931 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 29) 30337 384 11968 := join (a:=30337) (n:=192) (m:=192) (z:=1037) (w:=10931) s158_159 s159_160
private theorem s157_160 : Sum (candidate 29) 30145 576 7399 := join (a:=30145) (n:=192) (m:=384) (z:=(-4569)) (w:=11968) s157_158 s158_160
private theorem s154_160 : Sum (candidate 29) 29569 1152 28045 := join (a:=29569) (n:=576) (m:=576) (z:=20646) (w:=7399) s154_157 s157_160
private theorem s149_160 : Sum (candidate 29) 28609 2112 (-66283) := join (a:=28609) (n:=960) (m:=1152) (z:=(-94328)) (w:=28045) s149_154 s154_160
private theorem s160_161 : Sum (candidate 29) 30721 192 2281 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 29) 30913 192 9281 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 29) 30721 384 11562 := join (a:=30721) (n:=192) (m:=192) (z:=2281) (w:=9281) s160_161 s161_162
private theorem s162_163 : Sum (candidate 29) 31105 192 31795 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 29) 31297 192 34696 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 29) 31489 192 43821 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 29) 31297 384 78517 := join (a:=31297) (n:=192) (m:=192) (z:=34696) (w:=43821) s163_164 s164_165
private theorem s162_165 : Sum (candidate 29) 31105 576 110312 := join (a:=31105) (n:=192) (m:=384) (z:=31795) (w:=78517) s162_163 s163_165
private theorem s160_165 : Sum (candidate 29) 30721 960 121874 := join (a:=30721) (n:=384) (m:=576) (z:=11562) (w:=110312) s160_162 s162_165
private theorem s165_166 : Sum (candidate 29) 31681 192 51320 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 29) 31873 192 61464 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 29) 32065 192 67606 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 29) 31873 384 129070 := join (a:=31873) (n:=192) (m:=192) (z:=61464) (w:=67606) s166_167 s167_168
private theorem s165_168 : Sum (candidate 29) 31681 576 180390 := join (a:=31681) (n:=192) (m:=384) (z:=51320) (w:=129070) s165_166 s166_168
private theorem s168_169 : Sum (candidate 29) 32257 192 76404 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 29) 32449 192 68194 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 29) 32641 128 46367 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 29) 32449 320 114561 := join (a:=32449) (n:=192) (m:=128) (z:=68194) (w:=46367) s169_170 s170_171
private theorem s168_171 : Sum (candidate 29) 32257 512 190965 := join (a:=32257) (n:=192) (m:=320) (z:=76404) (w:=114561) s168_169 s169_171
private theorem s165_171 : Sum (candidate 29) 31681 1088 371355 := join (a:=31681) (n:=576) (m:=512) (z:=180390) (w:=190965) s165_168 s168_171
private theorem s160_171 : Sum (candidate 29) 30721 2048 493229 := join (a:=30721) (n:=960) (m:=1088) (z:=121874) (w:=371355) s160_165 s165_171
private theorem s149_171 : Sum (candidate 29) 28609 4160 426946 := join (a:=28609) (n:=2112) (m:=2048) (z:=(-66283)) (w:=493229) s149_160 s160_171
private theorem s128_171 : Sum (candidate 29) 24577 8192 103027 := join (a:=24577) (n:=4032) (m:=4160) (z:=(-323919)) (w:=426946) s128_149 s149_171
private theorem s85_171 : Sum (candidate 29) 16321 16448 138371 := join (a:=16321) (n:=8256) (m:=8192) (z:=35344) (w:=103027) s85_128 s128_171
private theorem s0_171 : Sum (candidate 29) 1 32768 104434 := join (a:=1) (n:=16320) (m:=16448) (z:=(-33937)) (w:=138371) s0_85 s85_171
public theorem bound : Sum (candidate 29) 1 32768 104434 := s0_171
end ButheNumeric.Rect.RectHead29Part00
