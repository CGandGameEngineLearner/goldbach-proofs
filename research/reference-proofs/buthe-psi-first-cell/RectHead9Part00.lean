module
public import RectOps
namespace ButheNumeric.Rect.RectHead9Part00
private theorem s0_1 : Sum (candidate 9) 1 192 (-56676) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 9) 193 192 81285 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 9) 1 384 24609 := join (a:=1) (n:=192) (m:=192) (z:=(-56676)) (w:=81285) s0_1 s1_2
private theorem s2_3 : Sum (candidate 9) 385 192 85555 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 9) 577 192 (-99244) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 9) 769 192 55329 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 9) 577 384 (-43915) := join (a:=577) (n:=192) (m:=192) (z:=(-99244)) (w:=55329) s3_4 s4_5
private theorem s2_5 : Sum (candidate 9) 385 576 41640 := join (a:=385) (n:=192) (m:=384) (z:=85555) (w:=(-43915)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 9) 1 960 66249 := join (a:=1) (n:=384) (m:=576) (z:=24609) (w:=41640) s0_2 s2_5
private theorem s5_6 : Sum (candidate 9) 961 192 (-154951) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 9) 1153 192 222980 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 9) 961 384 68029 := join (a:=961) (n:=192) (m:=192) (z:=(-154951)) (w:=222980) s5_6 s6_7
private theorem s7_8 : Sum (candidate 9) 1345 192 (-219179) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 9) 1537 192 (-51078) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 9) 1729 192 231055 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 9) 1537 384 179977 := join (a:=1537) (n:=192) (m:=192) (z:=(-51078)) (w:=231055) s8_9 s9_10
private theorem s7_10 : Sum (candidate 9) 1345 576 (-39202) := join (a:=1345) (n:=192) (m:=384) (z:=(-219179)) (w:=179977) s7_8 s8_10
private theorem s5_10 : Sum (candidate 9) 961 960 28827 := join (a:=961) (n:=384) (m:=576) (z:=68029) (w:=(-39202)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 9) 1 1920 95076 := join (a:=1) (n:=960) (m:=960) (z:=66249) (w:=28827) s0_5 s5_10
private theorem s10_11 : Sum (candidate 9) 1921 192 57150 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 9) 2113 192 (-113044) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 9) 1921 384 (-55894) := join (a:=1921) (n:=192) (m:=192) (z:=57150) (w:=(-113044)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 9) 2305 192 (-179953) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 9) 2497 192 (-4281) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 9) 2689 192 (-59180) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 9) 2497 384 (-63461) := join (a:=2497) (n:=192) (m:=192) (z:=(-4281)) (w:=(-59180)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 9) 2305 576 (-243414) := join (a:=2305) (n:=192) (m:=384) (z:=(-179953)) (w:=(-63461)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 9) 1921 960 (-299308) := join (a:=1921) (n:=384) (m:=576) (z:=(-55894)) (w:=(-243414)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 9) 2881 192 348262 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 9) 3073 192 265568 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 9) 3265 192 (-248456) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 9) 3073 384 17112 := join (a:=3073) (n:=192) (m:=192) (z:=265568) (w:=(-248456)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 9) 2881 576 365374 := join (a:=2881) (n:=192) (m:=384) (z:=348262) (w:=17112) s15_16 s16_18
private theorem s18_19 : Sum (candidate 9) 3457 192 (-297338) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 9) 3649 192 (-113084) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 9) 3841 192 (-24878) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 9) 3649 384 (-137962) := join (a:=3649) (n:=192) (m:=192) (z:=(-113084)) (w:=(-24878)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 9) 3457 576 (-435300) := join (a:=3457) (n:=192) (m:=384) (z:=(-297338)) (w:=(-137962)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 9) 2881 1152 (-69926) := join (a:=2881) (n:=576) (m:=576) (z:=365374) (w:=(-435300)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 9) 1921 2112 (-369234) := join (a:=1921) (n:=960) (m:=1152) (z:=(-299308)) (w:=(-69926)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 9) 1 4032 (-274158) := join (a:=1) (n:=1920) (m:=2112) (z:=95076) (w:=(-369234)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 9) 4033 192 72487 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 9) 4225 192 201647 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 9) 4033 384 274134 := join (a:=4033) (n:=192) (m:=192) (z:=72487) (w:=201647) s21_22 s22_23
private theorem s23_24 : Sum (candidate 9) 4417 192 72334 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 9) 4609 192 87347 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 9) 4801 192 65004 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 9) 4609 384 152351 := join (a:=4609) (n:=192) (m:=192) (z:=87347) (w:=65004) s24_25 s25_26
private theorem s23_26 : Sum (candidate 9) 4417 576 224685 := join (a:=4417) (n:=192) (m:=384) (z:=72334) (w:=152351) s23_24 s24_26
private theorem s21_26 : Sum (candidate 9) 4033 960 498819 := join (a:=4033) (n:=384) (m:=576) (z:=274134) (w:=224685) s21_23 s23_26
private theorem s26_27 : Sum (candidate 9) 4993 192 (-2760) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 9) 5185 192 (-33170) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 9) 4993 384 (-35930) := join (a:=4993) (n:=192) (m:=192) (z:=(-2760)) (w:=(-33170)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 9) 5377 192 (-156476) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 9) 5569 192 (-115205) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 9) 5761 192 (-64628) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 9) 5569 384 (-179833) := join (a:=5569) (n:=192) (m:=192) (z:=(-115205)) (w:=(-64628)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 9) 5377 576 (-336309) := join (a:=5377) (n:=192) (m:=384) (z:=(-156476)) (w:=(-179833)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 9) 4993 960 (-372239) := join (a:=4993) (n:=384) (m:=576) (z:=(-35930)) (w:=(-336309)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 9) 4033 1920 126580 := join (a:=4033) (n:=960) (m:=960) (z:=498819) (w:=(-372239)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 9) 5953 192 (-69464) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 9) 6145 192 (-100757) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 9) 5953 384 (-170221) := join (a:=5953) (n:=192) (m:=192) (z:=(-69464)) (w:=(-100757)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 9) 6337 192 (-32495) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 9) 6529 192 44863 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 9) 6721 192 146484 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 9) 6529 384 191347 := join (a:=6529) (n:=192) (m:=192) (z:=44863) (w:=146484) s34_35 s35_36
private theorem s33_36 : Sum (candidate 9) 6337 576 158852 := join (a:=6337) (n:=192) (m:=384) (z:=(-32495)) (w:=191347) s33_34 s34_36
private theorem s31_36 : Sum (candidate 9) 5953 960 (-11369) := join (a:=5953) (n:=384) (m:=576) (z:=(-170221)) (w:=158852) s31_33 s33_36
private theorem s36_37 : Sum (candidate 9) 6913 192 132322 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 9) 7105 192 112948 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 9) 7297 192 110150 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 9) 7105 384 223098 := join (a:=7105) (n:=192) (m:=192) (z:=112948) (w:=110150) s37_38 s38_39
private theorem s36_39 : Sum (candidate 9) 6913 576 355420 := join (a:=6913) (n:=192) (m:=384) (z:=132322) (w:=223098) s36_37 s37_39
private theorem s39_40 : Sum (candidate 9) 7489 192 87101 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 9) 7681 192 106923 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 9) 7873 192 27405 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 9) 7681 384 134328 := join (a:=7681) (n:=192) (m:=192) (z:=106923) (w:=27405) s40_41 s41_42
private theorem s39_42 : Sum (candidate 9) 7489 576 221429 := join (a:=7489) (n:=192) (m:=384) (z:=87101) (w:=134328) s39_40 s40_42
private theorem s36_42 : Sum (candidate 9) 6913 1152 576849 := join (a:=6913) (n:=576) (m:=576) (z:=355420) (w:=221429) s36_39 s39_42
private theorem s31_42 : Sum (candidate 9) 5953 2112 565480 := join (a:=5953) (n:=960) (m:=1152) (z:=(-11369)) (w:=576849) s31_36 s36_42
private theorem s21_42 : Sum (candidate 9) 4033 4032 692060 := join (a:=4033) (n:=1920) (m:=2112) (z:=126580) (w:=565480) s21_31 s31_42
private theorem s0_42 : Sum (candidate 9) 1 8064 417902 := join (a:=1) (n:=4032) (m:=4032) (z:=(-274158)) (w:=692060) s0_21 s21_42
private theorem s42_43 : Sum (candidate 9) 8065 192 3198 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 9) 8257 192 (-70694) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 9) 8065 384 (-67496) := join (a:=8065) (n:=192) (m:=192) (z:=3198) (w:=(-70694)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 9) 8449 192 (-191916) := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 9) 8641 192 (-172758) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 9) 8833 192 (-174721) := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 9) 8641 384 (-347479) := join (a:=8641) (n:=192) (m:=192) (z:=(-172758)) (w:=(-174721)) s45_46 s46_47
private theorem s44_47 : Sum (candidate 9) 8449 576 (-539395) := join (a:=8449) (n:=192) (m:=384) (z:=(-191916)) (w:=(-347479)) s44_45 s45_47
private theorem s42_47 : Sum (candidate 9) 8065 960 (-606891) := join (a:=8065) (n:=384) (m:=576) (z:=(-67496)) (w:=(-539395)) s42_44 s44_47
private theorem s47_48 : Sum (candidate 9) 9025 192 (-109530) := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 9) 9217 192 (-89813) := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 9) 9025 384 (-199343) := join (a:=9025) (n:=192) (m:=192) (z:=(-109530)) (w:=(-89813)) s47_48 s48_49
private theorem s49_50 : Sum (candidate 9) 9409 192 (-114346) := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 9) 9601 192 (-17757) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 9) 9793 192 (-18313) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 9) 9601 384 (-36070) := join (a:=9601) (n:=192) (m:=192) (z:=(-17757)) (w:=(-18313)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 9) 9409 576 (-150416) := join (a:=9409) (n:=192) (m:=384) (z:=(-114346)) (w:=(-36070)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 9) 9025 960 (-349759) := join (a:=9025) (n:=384) (m:=576) (z:=(-199343)) (w:=(-150416)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 9) 8065 1920 (-956650) := join (a:=8065) (n:=960) (m:=960) (z:=(-606891)) (w:=(-349759)) s42_47 s47_52
private theorem s52_53 : Sum (candidate 9) 9985 192 27853 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 9) 10177 192 82387 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 9) 9985 384 110240 := join (a:=9985) (n:=192) (m:=192) (z:=27853) (w:=82387) s52_53 s53_54
private theorem s54_55 : Sum (candidate 9) 10369 192 121387 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 9) 10561 192 188260 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 9) 10753 192 204945 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 9) 10561 384 393205 := join (a:=10561) (n:=192) (m:=192) (z:=188260) (w:=204945) s55_56 s56_57
private theorem s54_57 : Sum (candidate 9) 10369 576 514592 := join (a:=10369) (n:=192) (m:=384) (z:=121387) (w:=393205) s54_55 s55_57
private theorem s52_57 : Sum (candidate 9) 9985 960 624832 := join (a:=9985) (n:=384) (m:=576) (z:=110240) (w:=514592) s52_54 s54_57
private theorem s57_58 : Sum (candidate 9) 10945 192 182178 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 9) 11137 192 140657 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 9) 11329 192 60328 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 9) 11137 384 200985 := join (a:=11137) (n:=192) (m:=192) (z:=140657) (w:=60328) s58_59 s59_60
private theorem s57_60 : Sum (candidate 9) 10945 576 383163 := join (a:=10945) (n:=192) (m:=384) (z:=182178) (w:=200985) s57_58 s58_60
private theorem s60_61 : Sum (candidate 9) 11521 192 13442 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 9) 11713 192 (-32149) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 9) 11905 192 (-70926) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 9) 11713 384 (-103075) := join (a:=11713) (n:=192) (m:=192) (z:=(-32149)) (w:=(-70926)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 9) 11521 576 (-89633) := join (a:=11521) (n:=192) (m:=384) (z:=13442) (w:=(-103075)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 9) 10945 1152 293530 := join (a:=10945) (n:=576) (m:=576) (z:=383163) (w:=(-89633)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 9) 9985 2112 918362 := join (a:=9985) (n:=960) (m:=1152) (z:=624832) (w:=293530) s52_57 s57_63
private theorem s42_63 : Sum (candidate 9) 8065 4032 (-38288) := join (a:=8065) (n:=1920) (m:=2112) (z:=(-956650)) (w:=918362) s42_52 s52_63
private theorem s63_64 : Sum (candidate 9) 12097 192 (-61740) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 9) 12289 192 (-76987) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 9) 12097 384 (-138727) := join (a:=12097) (n:=192) (m:=192) (z:=(-61740)) (w:=(-76987)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 9) 12481 192 (-125923) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 9) 12673 192 (-116987) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 9) 12865 192 1500 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 9) 12673 384 (-115487) := join (a:=12673) (n:=192) (m:=192) (z:=(-116987)) (w:=1500) s66_67 s67_68
private theorem s65_68 : Sum (candidate 9) 12481 576 (-241410) := join (a:=12481) (n:=192) (m:=384) (z:=(-125923)) (w:=(-115487)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 9) 12097 960 (-380137) := join (a:=12097) (n:=384) (m:=576) (z:=(-138727)) (w:=(-241410)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 9) 13057 192 21481 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 9) 13249 192 (-7148) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 9) 13441 192 16216 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 9) 13249 384 9068 := join (a:=13249) (n:=192) (m:=192) (z:=(-7148)) (w:=16216) s69_70 s70_71
private theorem s68_71 : Sum (candidate 9) 13057 576 30549 := join (a:=13057) (n:=192) (m:=384) (z:=21481) (w:=9068) s68_69 s69_71
private theorem s71_72 : Sum (candidate 9) 13633 192 4394 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 9) 13825 192 (-34985) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 9) 14017 192 (-26120) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 9) 13825 384 (-61105) := join (a:=13825) (n:=192) (m:=192) (z:=(-34985)) (w:=(-26120)) s72_73 s73_74
private theorem s71_74 : Sum (candidate 9) 13633 576 (-56711) := join (a:=13633) (n:=192) (m:=384) (z:=4394) (w:=(-61105)) s71_72 s72_74
private theorem s68_74 : Sum (candidate 9) 13057 1152 (-26162) := join (a:=13057) (n:=576) (m:=576) (z:=30549) (w:=(-56711)) s68_71 s71_74
private theorem s63_74 : Sum (candidate 9) 12097 2112 (-406299) := join (a:=12097) (n:=960) (m:=1152) (z:=(-380137)) (w:=(-26162)) s63_68 s68_74
private theorem s74_75 : Sum (candidate 9) 14209 192 (-15039) := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 9) 14401 192 (-50813) := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 9) 14209 384 (-65852) := join (a:=14209) (n:=192) (m:=192) (z:=(-15039)) (w:=(-50813)) s74_75 s75_76
private theorem s76_77 : Sum (candidate 9) 14593 192 (-35518) := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 9) 14785 192 (-48547) := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 9) 14977 192 (-113158) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 9) 14785 384 (-161705) := join (a:=14785) (n:=192) (m:=192) (z:=(-48547)) (w:=(-113158)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 9) 14593 576 (-197223) := join (a:=14593) (n:=192) (m:=384) (z:=(-35518)) (w:=(-161705)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 9) 14209 960 (-263075) := join (a:=14209) (n:=384) (m:=576) (z:=(-65852)) (w:=(-197223)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 9) 15169 192 (-117083) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 9) 15361 192 (-131031) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 9) 15553 192 (-161564) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 9) 15361 384 (-292595) := join (a:=15361) (n:=192) (m:=192) (z:=(-131031)) (w:=(-161564)) s80_81 s81_82
private theorem s79_82 : Sum (candidate 9) 15169 576 (-409678) := join (a:=15169) (n:=192) (m:=384) (z:=(-117083)) (w:=(-292595)) s79_80 s80_82
private theorem s82_83 : Sum (candidate 9) 15745 192 (-63434) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 9) 15937 192 23023 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 9) 16129 192 87754 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 9) 15937 384 110777 := join (a:=15937) (n:=192) (m:=192) (z:=23023) (w:=87754) s83_84 s84_85
private theorem s82_85 : Sum (candidate 9) 15745 576 47343 := join (a:=15745) (n:=192) (m:=384) (z:=(-63434)) (w:=110777) s82_83 s83_85
private theorem s79_85 : Sum (candidate 9) 15169 1152 (-362335) := join (a:=15169) (n:=576) (m:=576) (z:=(-409678)) (w:=47343) s79_82 s82_85
private theorem s74_85 : Sum (candidate 9) 14209 2112 (-625410) := join (a:=14209) (n:=960) (m:=1152) (z:=(-263075)) (w:=(-362335)) s74_79 s79_85
private theorem s63_85 : Sum (candidate 9) 12097 4224 (-1031709) := join (a:=12097) (n:=2112) (m:=2112) (z:=(-406299)) (w:=(-625410)) s63_74 s74_85
private theorem s42_85 : Sum (candidate 9) 8065 8256 (-1069997) := join (a:=8065) (n:=4032) (m:=4224) (z:=(-38288)) (w:=(-1031709)) s42_63 s63_85
private theorem s0_85 : Sum (candidate 9) 1 16320 (-652095) := join (a:=1) (n:=8064) (m:=8256) (z:=417902) (w:=(-1069997)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 9) 16321 192 82796 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 9) 16513 192 100961 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 9) 16321 384 183757 := join (a:=16321) (n:=192) (m:=192) (z:=82796) (w:=100961) s85_86 s86_87
private theorem s87_88 : Sum (candidate 9) 16705 192 135363 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 9) 16897 192 172055 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 9) 17089 192 181484 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 9) 16897 384 353539 := join (a:=16897) (n:=192) (m:=192) (z:=172055) (w:=181484) s88_89 s89_90
private theorem s87_90 : Sum (candidate 9) 16705 576 488902 := join (a:=16705) (n:=192) (m:=384) (z:=135363) (w:=353539) s87_88 s88_90
private theorem s85_90 : Sum (candidate 9) 16321 960 672659 := join (a:=16321) (n:=384) (m:=576) (z:=183757) (w:=488902) s85_87 s87_90
private theorem s90_91 : Sum (candidate 9) 17281 192 114578 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 9) 17473 192 46801 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 9) 17281 384 161379 := join (a:=17281) (n:=192) (m:=192) (z:=114578) (w:=46801) s90_91 s91_92
private theorem s92_93 : Sum (candidate 9) 17665 192 62736 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 9) 17857 192 38542 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 9) 18049 192 32475 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 9) 17857 384 71017 := join (a:=17857) (n:=192) (m:=192) (z:=38542) (w:=32475) s93_94 s94_95
private theorem s92_95 : Sum (candidate 9) 17665 576 133753 := join (a:=17665) (n:=192) (m:=384) (z:=62736) (w:=71017) s92_93 s93_95
private theorem s90_95 : Sum (candidate 9) 17281 960 295132 := join (a:=17281) (n:=384) (m:=576) (z:=161379) (w:=133753) s90_92 s92_95
private theorem s85_95 : Sum (candidate 9) 16321 1920 967791 := join (a:=16321) (n:=960) (m:=960) (z:=672659) (w:=295132) s85_90 s90_95
private theorem s95_96 : Sum (candidate 9) 18241 192 41834 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 9) 18433 192 39864 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 9) 18241 384 81698 := join (a:=18241) (n:=192) (m:=192) (z:=41834) (w:=39864) s95_96 s96_97
private theorem s97_98 : Sum (candidate 9) 18625 192 41405 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 9) 18817 192 86966 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 9) 19009 192 96775 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 9) 18817 384 183741 := join (a:=18817) (n:=192) (m:=192) (z:=86966) (w:=96775) s98_99 s99_100
private theorem s97_100 : Sum (candidate 9) 18625 576 225146 := join (a:=18625) (n:=192) (m:=384) (z:=41405) (w:=183741) s97_98 s98_100
private theorem s95_100 : Sum (candidate 9) 18241 960 306844 := join (a:=18241) (n:=384) (m:=576) (z:=81698) (w:=225146) s95_97 s97_100
private theorem s100_101 : Sum (candidate 9) 19201 192 72697 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 9) 19393 192 63839 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 9) 19585 192 27584 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 9) 19393 384 91423 := join (a:=19393) (n:=192) (m:=192) (z:=63839) (w:=27584) s101_102 s102_103
private theorem s100_103 : Sum (candidate 9) 19201 576 164120 := join (a:=19201) (n:=192) (m:=384) (z:=72697) (w:=91423) s100_101 s101_103
private theorem s103_104 : Sum (candidate 9) 19777 192 (-20750) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 9) 19969 192 (-69323) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 9) 20161 192 (-96483) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 9) 19969 384 (-165806) := join (a:=19969) (n:=192) (m:=192) (z:=(-69323)) (w:=(-96483)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 9) 19777 576 (-186556) := join (a:=19777) (n:=192) (m:=384) (z:=(-20750)) (w:=(-165806)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 9) 19201 1152 (-22436) := join (a:=19201) (n:=576) (m:=576) (z:=164120) (w:=(-186556)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 9) 18241 2112 284408 := join (a:=18241) (n:=960) (m:=1152) (z:=306844) (w:=(-22436)) s95_100 s100_106
private theorem s85_106 : Sum (candidate 9) 16321 4032 1252199 := join (a:=16321) (n:=1920) (m:=2112) (z:=967791) (w:=284408) s85_95 s95_106
private theorem s106_107 : Sum (candidate 9) 20353 192 (-97456) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 9) 20545 192 (-132294) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 9) 20353 384 (-229750) := join (a:=20353) (n:=192) (m:=192) (z:=(-97456)) (w:=(-132294)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 9) 20737 192 (-133783) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 9) 20929 192 (-130824) := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 9) 21121 192 (-121526) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 9) 20929 384 (-252350) := join (a:=20929) (n:=192) (m:=192) (z:=(-130824)) (w:=(-121526)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 9) 20737 576 (-386133) := join (a:=20737) (n:=192) (m:=384) (z:=(-133783)) (w:=(-252350)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 9) 20353 960 (-615883) := join (a:=20353) (n:=384) (m:=576) (z:=(-229750)) (w:=(-386133)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 9) 21313 192 (-79780) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 9) 21505 192 (-76829) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 9) 21697 192 (-105389) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 9) 21505 384 (-182218) := join (a:=21505) (n:=192) (m:=192) (z:=(-76829)) (w:=(-105389)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 9) 21313 576 (-261998) := join (a:=21313) (n:=192) (m:=384) (z:=(-79780)) (w:=(-182218)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 9) 21889 192 (-113234) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 9) 22081 192 (-125740) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 9) 22273 192 (-128369) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 9) 22081 384 (-254109) := join (a:=22081) (n:=192) (m:=192) (z:=(-125740)) (w:=(-128369)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 9) 21889 576 (-367343) := join (a:=21889) (n:=192) (m:=384) (z:=(-113234)) (w:=(-254109)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 9) 21313 1152 (-629341) := join (a:=21313) (n:=576) (m:=576) (z:=(-261998)) (w:=(-367343)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 9) 20353 2112 (-1245224) := join (a:=20353) (n:=960) (m:=1152) (z:=(-615883)) (w:=(-629341)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 9) 22465 192 (-93513) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 9) 22657 192 (-56602) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 9) 22465 384 (-150115) := join (a:=22465) (n:=192) (m:=192) (z:=(-93513)) (w:=(-56602)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 9) 22849 192 (-35278) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 9) 23041 192 (-18293) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 9) 23233 192 (-17520) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 9) 23041 384 (-35813) := join (a:=23041) (n:=192) (m:=192) (z:=(-18293)) (w:=(-17520)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 9) 22849 576 (-71091) := join (a:=22849) (n:=192) (m:=384) (z:=(-35278)) (w:=(-35813)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 9) 22465 960 (-221206) := join (a:=22465) (n:=384) (m:=576) (z:=(-150115)) (w:=(-71091)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 9) 23425 192 (-10097) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 9) 23617 192 10894 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 9) 23809 192 37637 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 9) 23617 384 48531 := join (a:=23617) (n:=192) (m:=192) (z:=10894) (w:=37637) s123_124 s124_125
private theorem s122_125 : Sum (candidate 9) 23425 576 38434 := join (a:=23425) (n:=192) (m:=384) (z:=(-10097)) (w:=48531) s122_123 s123_125
private theorem s125_126 : Sum (candidate 9) 24001 192 49398 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 9) 24193 192 72294 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 9) 24385 192 85139 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 9) 24193 384 157433 := join (a:=24193) (n:=192) (m:=192) (z:=72294) (w:=85139) s126_127 s127_128
private theorem s125_128 : Sum (candidate 9) 24001 576 206831 := join (a:=24001) (n:=192) (m:=384) (z:=49398) (w:=157433) s125_126 s126_128
private theorem s122_128 : Sum (candidate 9) 23425 1152 245265 := join (a:=23425) (n:=576) (m:=576) (z:=38434) (w:=206831) s122_125 s125_128
private theorem s117_128 : Sum (candidate 9) 22465 2112 24059 := join (a:=22465) (n:=960) (m:=1152) (z:=(-221206)) (w:=245265) s117_122 s122_128
private theorem s106_128 : Sum (candidate 9) 20353 4224 (-1221165) := join (a:=20353) (n:=2112) (m:=2112) (z:=(-1245224)) (w:=24059) s106_117 s117_128
private theorem s85_128 : Sum (candidate 9) 16321 8256 31034 := join (a:=16321) (n:=4032) (m:=4224) (z:=1252199) (w:=(-1221165)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 9) 24577 192 47235 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 9) 24769 192 48367 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 9) 24577 384 95602 := join (a:=24577) (n:=192) (m:=192) (z:=47235) (w:=48367) s128_129 s129_130
private theorem s130_131 : Sum (candidate 9) 24961 192 56955 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 9) 25153 192 100074 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 9) 25345 192 104621 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 9) 25153 384 204695 := join (a:=25153) (n:=192) (m:=192) (z:=100074) (w:=104621) s131_132 s132_133
private theorem s130_133 : Sum (candidate 9) 24961 576 261650 := join (a:=24961) (n:=192) (m:=384) (z:=56955) (w:=204695) s130_131 s131_133
private theorem s128_133 : Sum (candidate 9) 24577 960 357252 := join (a:=24577) (n:=384) (m:=576) (z:=95602) (w:=261650) s128_130 s130_133
private theorem s133_134 : Sum (candidate 9) 25537 192 100124 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 9) 25729 192 75695 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 9) 25537 384 175819 := join (a:=25537) (n:=192) (m:=192) (z:=100124) (w:=75695) s133_134 s134_135
private theorem s135_136 : Sum (candidate 9) 25921 192 33426 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 9) 26113 192 51428 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 9) 26305 192 51286 := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 9) 26113 384 102714 := join (a:=26113) (n:=192) (m:=192) (z:=51428) (w:=51286) s136_137 s137_138
private theorem s135_138 : Sum (candidate 9) 25921 576 136140 := join (a:=25921) (n:=192) (m:=384) (z:=33426) (w:=102714) s135_136 s136_138
private theorem s133_138 : Sum (candidate 9) 25537 960 311959 := join (a:=25537) (n:=384) (m:=576) (z:=175819) (w:=136140) s133_135 s135_138
private theorem s128_138 : Sum (candidate 9) 24577 1920 669211 := join (a:=24577) (n:=960) (m:=960) (z:=357252) (w:=311959) s128_133 s133_138
private theorem s138_139 : Sum (candidate 9) 26497 192 42220 := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 9) 26689 192 54619 := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 9) 26497 384 96839 := join (a:=26497) (n:=192) (m:=192) (z:=42220) (w:=54619) s138_139 s139_140
private theorem s140_141 : Sum (candidate 9) 26881 192 32847 := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 9) 27073 192 15198 := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 9) 27265 192 29554 := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 9) 27073 384 44752 := join (a:=27073) (n:=192) (m:=192) (z:=15198) (w:=29554) s141_142 s142_143
private theorem s140_143 : Sum (candidate 9) 26881 576 77599 := join (a:=26881) (n:=192) (m:=384) (z:=32847) (w:=44752) s140_141 s141_143
private theorem s138_143 : Sum (candidate 9) 26497 960 174438 := join (a:=26497) (n:=384) (m:=576) (z:=96839) (w:=77599) s138_140 s140_143
private theorem s143_144 : Sum (candidate 9) 27457 192 47319 := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 9) 27649 192 37856 := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 9) 27841 192 16482 := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 9) 27649 384 54338 := join (a:=27649) (n:=192) (m:=192) (z:=37856) (w:=16482) s144_145 s145_146
private theorem s143_146 : Sum (candidate 9) 27457 576 101657 := join (a:=27457) (n:=192) (m:=384) (z:=47319) (w:=54338) s143_144 s144_146
private theorem s146_147 : Sum (candidate 9) 28033 192 (-2166) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 9) 28225 192 31376 := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 9) 28417 192 26962 := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 9) 28225 384 58338 := join (a:=28225) (n:=192) (m:=192) (z:=31376) (w:=26962) s147_148 s148_149
private theorem s146_149 : Sum (candidate 9) 28033 576 56172 := join (a:=28033) (n:=192) (m:=384) (z:=(-2166)) (w:=58338) s146_147 s147_149
private theorem s143_149 : Sum (candidate 9) 27457 1152 157829 := join (a:=27457) (n:=576) (m:=576) (z:=101657) (w:=56172) s143_146 s146_149
private theorem s138_149 : Sum (candidate 9) 26497 2112 332267 := join (a:=26497) (n:=960) (m:=1152) (z:=174438) (w:=157829) s138_143 s143_149
private theorem s128_149 : Sum (candidate 9) 24577 4032 1001478 := join (a:=24577) (n:=1920) (m:=2112) (z:=669211) (w:=332267) s128_138 s138_149
private theorem s149_150 : Sum (candidate 9) 28609 192 37187 := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 9) 28801 192 22364 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 9) 28609 384 59551 := join (a:=28609) (n:=192) (m:=192) (z:=37187) (w:=22364) s149_150 s150_151
private theorem s151_152 : Sum (candidate 9) 28993 192 19544 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 9) 29185 192 33201 := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 9) 29377 192 14440 := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 9) 29185 384 47641 := join (a:=29185) (n:=192) (m:=192) (z:=33201) (w:=14440) s152_153 s153_154
private theorem s151_154 : Sum (candidate 9) 28993 576 67185 := join (a:=28993) (n:=192) (m:=384) (z:=19544) (w:=47641) s151_152 s152_154
private theorem s149_154 : Sum (candidate 9) 28609 960 126736 := join (a:=28609) (n:=384) (m:=576) (z:=59551) (w:=67185) s149_151 s151_154
private theorem s154_155 : Sum (candidate 9) 29569 192 (-24961) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 9) 29761 192 (-12492) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 9) 29953 192 1094 := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 9) 29761 384 (-11398) := join (a:=29761) (n:=192) (m:=192) (z:=(-12492)) (w:=1094) s155_156 s156_157
private theorem s154_157 : Sum (candidate 9) 29569 576 (-36359) := join (a:=29569) (n:=192) (m:=384) (z:=(-24961)) (w:=(-11398)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 9) 30145 192 22657 := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 9) 30337 192 23956 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 9) 30529 192 (-641) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 9) 30337 384 23315 := join (a:=30337) (n:=192) (m:=192) (z:=23956) (w:=(-641)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 9) 30145 576 45972 := join (a:=30145) (n:=192) (m:=384) (z:=22657) (w:=23315) s157_158 s158_160
private theorem s154_160 : Sum (candidate 9) 29569 1152 9613 := join (a:=29569) (n:=576) (m:=576) (z:=(-36359)) (w:=45972) s154_157 s157_160
private theorem s149_160 : Sum (candidate 9) 28609 2112 136349 := join (a:=28609) (n:=960) (m:=1152) (z:=126736) (w:=9613) s149_154 s154_160
private theorem s160_161 : Sum (candidate 9) 30721 192 25823 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 9) 30913 192 34953 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 9) 30721 384 60776 := join (a:=30721) (n:=192) (m:=192) (z:=25823) (w:=34953) s160_161 s161_162
private theorem s162_163 : Sum (candidate 9) 31105 192 42331 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 9) 31297 192 12596 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 9) 31489 192 (-15482) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 9) 31297 384 (-2886) := join (a:=31297) (n:=192) (m:=192) (z:=12596) (w:=(-15482)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 9) 31105 576 39445 := join (a:=31105) (n:=192) (m:=384) (z:=42331) (w:=(-2886)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 9) 30721 960 100221 := join (a:=30721) (n:=384) (m:=576) (z:=60776) (w:=39445) s160_162 s162_165
private theorem s165_166 : Sum (candidate 9) 31681 192 (-32370) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 9) 31873 192 (-82453) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 9) 32065 192 (-98961) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 9) 31873 384 (-181414) := join (a:=31873) (n:=192) (m:=192) (z:=(-82453)) (w:=(-98961)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 9) 31681 576 (-213784) := join (a:=31681) (n:=192) (m:=384) (z:=(-32370)) (w:=(-181414)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 9) 32257 192 (-82838) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 9) 32449 192 (-60639) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 9) 32641 128 (-43502) := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 9) 32449 320 (-104141) := join (a:=32449) (n:=192) (m:=128) (z:=(-60639)) (w:=(-43502)) s169_170 s170_171
private theorem s168_171 : Sum (candidate 9) 32257 512 (-186979) := join (a:=32257) (n:=192) (m:=320) (z:=(-82838)) (w:=(-104141)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 9) 31681 1088 (-400763) := join (a:=31681) (n:=576) (m:=512) (z:=(-213784)) (w:=(-186979)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 9) 30721 2048 (-300542) := join (a:=30721) (n:=960) (m:=1088) (z:=100221) (w:=(-400763)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 9) 28609 4160 (-164193) := join (a:=28609) (n:=2112) (m:=2048) (z:=136349) (w:=(-300542)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 9) 24577 8192 837285 := join (a:=24577) (n:=4032) (m:=4160) (z:=1001478) (w:=(-164193)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 9) 16321 16448 868319 := join (a:=16321) (n:=8256) (m:=8192) (z:=31034) (w:=837285) s85_128 s128_171
private theorem s0_171 : Sum (candidate 9) 1 32768 216224 := join (a:=1) (n:=16320) (m:=16448) (z:=(-652095)) (w:=868319) s0_85 s85_171
public theorem bound : Sum (candidate 9) 1 32768 216224 := s0_171
end ButheNumeric.Rect.RectHead9Part00
