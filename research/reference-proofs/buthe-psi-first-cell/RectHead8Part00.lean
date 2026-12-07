module
public import RectOps
namespace ButheNumeric.Rect.RectHead8Part00
private theorem s0_1 : Sum (candidate 8) 1 192 (-34440) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 8) 193 192 112987 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 8) 1 384 78547 := join (a:=1) (n:=192) (m:=192) (z:=(-34440)) (w:=112987) s0_1 s1_2
private theorem s2_3 : Sum (candidate 8) 385 192 (-15845) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 8) 577 192 (-178578) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 8) 769 192 191309 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 8) 577 384 12731 := join (a:=577) (n:=192) (m:=192) (z:=(-178578)) (w:=191309) s3_4 s4_5
private theorem s2_5 : Sum (candidate 8) 385 576 (-3114) := join (a:=385) (n:=192) (m:=384) (z:=(-15845)) (w:=12731) s2_3 s3_5
private theorem s0_5 : Sum (candidate 8) 1 960 75433 := join (a:=1) (n:=384) (m:=576) (z:=78547) (w:=(-3114)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 8) 961 192 (-204526) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 8) 1153 192 119337 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 8) 961 384 (-85189) := join (a:=961) (n:=192) (m:=192) (z:=(-204526)) (w:=119337) s5_6 s6_7
private theorem s7_8 : Sum (candidate 8) 1345 192 160410 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 8) 1537 192 (-249942) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 8) 1729 192 (-90313) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 8) 1537 384 (-340255) := join (a:=1537) (n:=192) (m:=192) (z:=(-249942)) (w:=(-90313)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 8) 1345 576 (-179845) := join (a:=1345) (n:=192) (m:=384) (z:=160410) (w:=(-340255)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 8) 961 960 (-265034) := join (a:=961) (n:=384) (m:=576) (z:=(-85189)) (w:=(-179845)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 8) 1 1920 (-189601) := join (a:=1) (n:=960) (m:=960) (z:=75433) (w:=(-265034)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 8) 1921 192 280578 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 8) 2113 192 91889 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 8) 1921 384 372467 := join (a:=1921) (n:=192) (m:=192) (z:=280578) (w:=91889) s10_11 s11_12
private theorem s12_13 : Sum (candidate 8) 2305 192 (-124022) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 8) 2497 192 (-113198) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 8) 2689 192 (-58937) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 8) 2497 384 (-172135) := join (a:=2497) (n:=192) (m:=192) (z:=(-113198)) (w:=(-58937)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 8) 2305 576 (-296157) := join (a:=2305) (n:=192) (m:=384) (z:=(-124022)) (w:=(-172135)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 8) 1921 960 76310 := join (a:=1921) (n:=384) (m:=576) (z:=372467) (w:=(-296157)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 8) 2881 192 (-98662) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 8) 3073 192 15245 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 8) 3265 192 358657 := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 8) 3073 384 373902 := join (a:=3073) (n:=192) (m:=192) (z:=15245) (w:=358657) s16_17 s17_18
private theorem s15_18 : Sum (candidate 8) 2881 576 275240 := join (a:=2881) (n:=192) (m:=384) (z:=(-98662)) (w:=373902) s15_16 s16_18
private theorem s18_19 : Sum (candidate 8) 3457 192 306367 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 8) 3649 192 (-219555) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 8) 3841 192 (-247211) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 8) 3649 384 (-466766) := join (a:=3649) (n:=192) (m:=192) (z:=(-219555)) (w:=(-247211)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 8) 3457 576 (-160399) := join (a:=3457) (n:=192) (m:=384) (z:=306367) (w:=(-466766)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 8) 2881 1152 114841 := join (a:=2881) (n:=576) (m:=576) (z:=275240) (w:=(-160399)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 8) 1921 2112 191151 := join (a:=1921) (n:=960) (m:=1152) (z:=76310) (w:=114841) s10_15 s15_21
private theorem s0_21 : Sum (candidate 8) 1 4032 1550 := join (a:=1) (n:=1920) (m:=2112) (z:=(-189601)) (w:=191151) s0_10 s10_21
private theorem s21_22 : Sum (candidate 8) 4033 192 (-270919) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 8) 4225 192 (-44040) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 8) 4033 384 (-314959) := join (a:=4033) (n:=192) (m:=192) (z:=(-270919)) (w:=(-44040)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 8) 4417 192 12920 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 8) 4609 192 127553 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 8) 4801 192 186745 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 8) 4609 384 314298 := join (a:=4609) (n:=192) (m:=192) (z:=127553) (w:=186745) s24_25 s25_26
private theorem s23_26 : Sum (candidate 8) 4417 576 327218 := join (a:=4417) (n:=192) (m:=384) (z:=12920) (w:=314298) s23_24 s24_26
private theorem s21_26 : Sum (candidate 8) 4033 960 12259 := join (a:=4033) (n:=384) (m:=576) (z:=(-314959)) (w:=327218) s21_23 s23_26
private theorem s26_27 : Sum (candidate 8) 4993 192 69637 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 8) 5185 192 88504 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 8) 4993 384 158141 := join (a:=4993) (n:=192) (m:=192) (z:=69637) (w:=88504) s26_27 s27_28
private theorem s28_29 : Sum (candidate 8) 5377 192 55084 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 8) 5569 192 15494 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 8) 5761 192 23080 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 8) 5569 384 38574 := join (a:=5569) (n:=192) (m:=192) (z:=15494) (w:=23080) s29_30 s30_31
private theorem s28_31 : Sum (candidate 8) 5377 576 93658 := join (a:=5377) (n:=192) (m:=384) (z:=55084) (w:=38574) s28_29 s29_31
private theorem s26_31 : Sum (candidate 8) 4993 960 251799 := join (a:=4993) (n:=384) (m:=576) (z:=158141) (w:=93658) s26_28 s28_31
private theorem s21_31 : Sum (candidate 8) 4033 1920 264058 := join (a:=4033) (n:=960) (m:=960) (z:=12259) (w:=251799) s21_26 s26_31
private theorem s31_32 : Sum (candidate 8) 5953 192 (-121000) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 8) 6145 192 (-146764) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 8) 5953 384 (-267764) := join (a:=5953) (n:=192) (m:=192) (z:=(-121000)) (w:=(-146764)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 8) 6337 192 (-110564) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 8) 6529 192 (-55857) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 8) 6721 192 (-75311) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 8) 6529 384 (-131168) := join (a:=6529) (n:=192) (m:=192) (z:=(-55857)) (w:=(-75311)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 8) 6337 576 (-241732) := join (a:=6337) (n:=192) (m:=384) (z:=(-110564)) (w:=(-131168)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 8) 5953 960 (-509496) := join (a:=5953) (n:=384) (m:=576) (z:=(-267764)) (w:=(-241732)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 8) 6913 192 (-99188) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 8) 7105 192 (-31777) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 8) 7297 192 (-11854) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 8) 7105 384 (-43631) := join (a:=7105) (n:=192) (m:=192) (z:=(-31777)) (w:=(-11854)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 8) 6913 576 (-142819) := join (a:=6913) (n:=192) (m:=384) (z:=(-99188)) (w:=(-43631)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 8) 7489 192 134032 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 8) 7681 192 144538 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 8) 7873 192 106200 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 8) 7681 384 250738 := join (a:=7681) (n:=192) (m:=192) (z:=144538) (w:=106200) s40_41 s41_42
private theorem s39_42 : Sum (candidate 8) 7489 576 384770 := join (a:=7489) (n:=192) (m:=384) (z:=134032) (w:=250738) s39_40 s40_42
private theorem s36_42 : Sum (candidate 8) 6913 1152 241951 := join (a:=6913) (n:=576) (m:=576) (z:=(-142819)) (w:=384770) s36_39 s39_42
private theorem s31_42 : Sum (candidate 8) 5953 2112 (-267545) := join (a:=5953) (n:=960) (m:=1152) (z:=(-509496)) (w:=241951) s31_36 s36_42
private theorem s21_42 : Sum (candidate 8) 4033 4032 (-3487) := join (a:=4033) (n:=1920) (m:=2112) (z:=264058) (w:=(-267545)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 8) 1 8064 (-1937) := join (a:=1) (n:=4032) (m:=4032) (z:=1550) (w:=(-3487)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 8) 8065 192 126203 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 8) 8257 192 106690 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 8) 8065 384 232893 := join (a:=8065) (n:=192) (m:=192) (z:=126203) (w:=106690) s42_43 s43_44
private theorem s44_45 : Sum (candidate 8) 8449 192 87661 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 8) 8641 192 106195 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 8) 8833 192 44972 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 8) 8641 384 151167 := join (a:=8641) (n:=192) (m:=192) (z:=106195) (w:=44972) s45_46 s46_47
private theorem s44_47 : Sum (candidate 8) 8449 576 238828 := join (a:=8449) (n:=192) (m:=384) (z:=87661) (w:=151167) s44_45 s45_47
private theorem s42_47 : Sum (candidate 8) 8065 960 471721 := join (a:=8065) (n:=384) (m:=576) (z:=232893) (w:=238828) s42_44 s44_47
private theorem s47_48 : Sum (candidate 8) 9025 192 (-8474) := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 8) 9217 192 (-18110) := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 8) 9025 384 (-26584) := join (a:=9025) (n:=192) (m:=192) (z:=(-8474)) (w:=(-18110)) s47_48 s48_49
private theorem s49_50 : Sum (candidate 8) 9409 192 (-124556) := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 8) 9601 192 (-221826) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 8) 9793 192 (-153876) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 8) 9601 384 (-375702) := join (a:=9601) (n:=192) (m:=192) (z:=(-221826)) (w:=(-153876)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 8) 9409 576 (-500258) := join (a:=9409) (n:=192) (m:=384) (z:=(-124556)) (w:=(-375702)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 8) 9025 960 (-526842) := join (a:=9025) (n:=384) (m:=576) (z:=(-26584)) (w:=(-500258)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 8) 8065 1920 (-55121) := join (a:=8065) (n:=960) (m:=960) (z:=471721) (w:=(-526842)) s42_47 s47_52
private theorem s52_53 : Sum (candidate 8) 9985 192 (-166780) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 8) 10177 192 (-112130) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 8) 9985 384 (-278910) := join (a:=9985) (n:=192) (m:=192) (z:=(-166780)) (w:=(-112130)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 8) 10369 192 (-88924) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 8) 10561 192 (-117030) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 8) 10753 192 (-36447) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 8) 10561 384 (-153477) := join (a:=10561) (n:=192) (m:=192) (z:=(-117030)) (w:=(-36447)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 8) 10369 576 (-242401) := join (a:=10369) (n:=192) (m:=384) (z:=(-88924)) (w:=(-153477)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 8) 9985 960 (-521311) := join (a:=9985) (n:=384) (m:=576) (z:=(-278910)) (w:=(-242401)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 8) 10945 192 (-19041) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 8) 11137 192 (-4888) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 8) 11329 192 58908 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 8) 11137 384 54020 := join (a:=11137) (n:=192) (m:=192) (z:=(-4888)) (w:=58908) s58_59 s59_60
private theorem s57_60 : Sum (candidate 8) 10945 576 34979 := join (a:=10945) (n:=192) (m:=384) (z:=(-19041)) (w:=54020) s57_58 s58_60
private theorem s60_61 : Sum (candidate 8) 11521 192 80750 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 8) 11713 192 136188 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 8) 11905 192 192320 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 8) 11713 384 328508 := join (a:=11713) (n:=192) (m:=192) (z:=136188) (w:=192320) s61_62 s62_63
private theorem s60_63 : Sum (candidate 8) 11521 576 409258 := join (a:=11521) (n:=192) (m:=384) (z:=80750) (w:=328508) s60_61 s61_63
private theorem s57_63 : Sum (candidate 8) 10945 1152 444237 := join (a:=10945) (n:=576) (m:=576) (z:=34979) (w:=409258) s57_60 s60_63
private theorem s52_63 : Sum (candidate 8) 9985 2112 (-77074) := join (a:=9985) (n:=960) (m:=1152) (z:=(-521311)) (w:=444237) s52_57 s57_63
private theorem s42_63 : Sum (candidate 8) 8065 4032 (-132195) := join (a:=8065) (n:=1920) (m:=2112) (z:=(-55121)) (w:=(-77074)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 8) 12097 192 207313 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 8) 12289 192 178366 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 8) 12097 384 385679 := join (a:=12097) (n:=192) (m:=192) (z:=207313) (w:=178366) s63_64 s64_65
private theorem s65_66 : Sum (candidate 8) 12481 192 162086 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 8) 12673 192 91407 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 8) 12865 192 32332 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 8) 12673 384 123739 := join (a:=12673) (n:=192) (m:=192) (z:=91407) (w:=32332) s66_67 s67_68
private theorem s65_68 : Sum (candidate 8) 12481 576 285825 := join (a:=12481) (n:=192) (m:=384) (z:=162086) (w:=123739) s65_66 s66_68
private theorem s63_68 : Sum (candidate 8) 12097 960 671504 := join (a:=12097) (n:=384) (m:=576) (z:=385679) (w:=285825) s63_65 s65_68
private theorem s68_69 : Sum (candidate 8) 13057 192 3683 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 8) 13249 192 (-55315) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 8) 13441 192 (-65563) := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 8) 13249 384 (-120878) := join (a:=13249) (n:=192) (m:=192) (z:=(-55315)) (w:=(-65563)) s69_70 s70_71
private theorem s68_71 : Sum (candidate 8) 13057 576 (-117195) := join (a:=13057) (n:=192) (m:=384) (z:=3683) (w:=(-120878)) s68_69 s69_71
private theorem s71_72 : Sum (candidate 8) 13633 192 (-63006) := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 8) 13825 192 (-76924) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 8) 14017 192 (-115827) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 8) 13825 384 (-192751) := join (a:=13825) (n:=192) (m:=192) (z:=(-76924)) (w:=(-115827)) s72_73 s73_74
private theorem s71_74 : Sum (candidate 8) 13633 576 (-255757) := join (a:=13633) (n:=192) (m:=384) (z:=(-63006)) (w:=(-192751)) s71_72 s72_74
private theorem s68_74 : Sum (candidate 8) 13057 1152 (-372952) := join (a:=13057) (n:=576) (m:=576) (z:=(-117195)) (w:=(-255757)) s68_71 s71_74
private theorem s63_74 : Sum (candidate 8) 12097 2112 298552 := join (a:=12097) (n:=960) (m:=1152) (z:=671504) (w:=(-372952)) s63_68 s68_74
private theorem s74_75 : Sum (candidate 8) 14209 192 (-134391) := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 8) 14401 192 (-49768) := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 8) 14209 384 (-184159) := join (a:=14209) (n:=192) (m:=192) (z:=(-134391)) (w:=(-49768)) s74_75 s75_76
private theorem s76_77 : Sum (candidate 8) 14593 192 34982 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 8) 14785 192 5283 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 8) 14977 192 (-12771) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 8) 14785 384 (-7488) := join (a:=14785) (n:=192) (m:=192) (z:=5283) (w:=(-12771)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 8) 14593 576 27494 := join (a:=14593) (n:=192) (m:=384) (z:=34982) (w:=(-7488)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 8) 14209 960 (-156665) := join (a:=14209) (n:=384) (m:=576) (z:=(-184159)) (w:=27494) s74_76 s76_79
private theorem s79_80 : Sum (candidate 8) 15169 192 31560 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 8) 15361 192 (-1175) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 8) 15553 192 (-34511) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 8) 15361 384 (-35686) := join (a:=15361) (n:=192) (m:=192) (z:=(-1175)) (w:=(-34511)) s80_81 s81_82
private theorem s79_82 : Sum (candidate 8) 15169 576 (-4126) := join (a:=15169) (n:=192) (m:=384) (z:=31560) (w:=(-35686)) s79_80 s80_82
private theorem s82_83 : Sum (candidate 8) 15745 192 (-32492) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 8) 15937 192 (-3010) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 8) 16129 192 (-45684) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 8) 15937 384 (-48694) := join (a:=15937) (n:=192) (m:=192) (z:=(-3010)) (w:=(-45684)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 8) 15745 576 (-81186) := join (a:=15745) (n:=192) (m:=384) (z:=(-32492)) (w:=(-48694)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 8) 15169 1152 (-85312) := join (a:=15169) (n:=576) (m:=576) (z:=(-4126)) (w:=(-81186)) s79_82 s82_85
private theorem s74_85 : Sum (candidate 8) 14209 2112 (-241977) := join (a:=14209) (n:=960) (m:=1152) (z:=(-156665)) (w:=(-85312)) s74_79 s79_85
private theorem s63_85 : Sum (candidate 8) 12097 4224 56575 := join (a:=12097) (n:=2112) (m:=2112) (z:=298552) (w:=(-241977)) s63_74 s74_85
private theorem s42_85 : Sum (candidate 8) 8065 8256 (-75620) := join (a:=8065) (n:=4032) (m:=4224) (z:=(-132195)) (w:=56575) s42_63 s63_85
private theorem s0_85 : Sum (candidate 8) 1 16320 (-77557) := join (a:=1) (n:=8064) (m:=8256) (z:=(-1937)) (w:=(-75620)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 8) 16321 192 (-45697) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 8) 16513 192 (-29193) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 8) 16321 384 (-74890) := join (a:=16321) (n:=192) (m:=192) (z:=(-45697)) (w:=(-29193)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 8) 16705 192 (-67234) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 8) 16897 192 (-124609) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 8) 17089 192 (-114173) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 8) 16897 384 (-238782) := join (a:=16897) (n:=192) (m:=192) (z:=(-124609)) (w:=(-114173)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 8) 16705 576 (-306016) := join (a:=16705) (n:=192) (m:=384) (z:=(-67234)) (w:=(-238782)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 8) 16321 960 (-380906) := join (a:=16321) (n:=384) (m:=576) (z:=(-74890)) (w:=(-306016)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 8) 17281 192 (-129022) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 8) 17473 192 (-168749) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 8) 17281 384 (-297771) := join (a:=17281) (n:=192) (m:=192) (z:=(-129022)) (w:=(-168749)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 8) 17665 192 (-85458) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 8) 17857 192 (-15970) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 8) 18049 192 58719 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 8) 17857 384 42749 := join (a:=17857) (n:=192) (m:=192) (z:=(-15970)) (w:=58719) s93_94 s94_95
private theorem s92_95 : Sum (candidate 8) 17665 576 (-42709) := join (a:=17665) (n:=192) (m:=384) (z:=(-85458)) (w:=42749) s92_93 s93_95
private theorem s90_95 : Sum (candidate 8) 17281 960 (-340480) := join (a:=17281) (n:=384) (m:=576) (z:=(-297771)) (w:=(-42709)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 8) 16321 1920 (-721386) := join (a:=16321) (n:=960) (m:=960) (z:=(-380906)) (w:=(-340480)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 8) 18241 192 99824 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 8) 18433 192 78586 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 8) 18241 384 178410 := join (a:=18241) (n:=192) (m:=192) (z:=99824) (w:=78586) s95_96 s96_97
private theorem s97_98 : Sum (candidate 8) 18625 192 106684 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 8) 18817 192 139047 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 8) 19009 192 172801 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 8) 18817 384 311848 := join (a:=18817) (n:=192) (m:=192) (z:=139047) (w:=172801) s98_99 s99_100
private theorem s97_100 : Sum (candidate 8) 18625 576 418532 := join (a:=18625) (n:=192) (m:=384) (z:=106684) (w:=311848) s97_98 s98_100
private theorem s95_100 : Sum (candidate 8) 18241 960 596942 := join (a:=18241) (n:=384) (m:=576) (z:=178410) (w:=418532) s95_97 s97_100
private theorem s100_101 : Sum (candidate 8) 19201 192 180920 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 8) 19393 192 141967 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 8) 19585 192 61304 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 8) 19393 384 203271 := join (a:=19393) (n:=192) (m:=192) (z:=141967) (w:=61304) s101_102 s102_103
private theorem s100_103 : Sum (candidate 8) 19201 576 384191 := join (a:=19201) (n:=192) (m:=384) (z:=180920) (w:=203271) s100_101 s101_103
private theorem s103_104 : Sum (candidate 8) 19777 192 54946 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 8) 19969 192 52467 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 8) 20161 192 36360 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 8) 19969 384 88827 := join (a:=19969) (n:=192) (m:=192) (z:=52467) (w:=36360) s104_105 s105_106
private theorem s103_106 : Sum (candidate 8) 19777 576 143773 := join (a:=19777) (n:=192) (m:=384) (z:=54946) (w:=88827) s103_104 s104_106
private theorem s100_106 : Sum (candidate 8) 19201 1152 527964 := join (a:=19201) (n:=576) (m:=576) (z:=384191) (w:=143773) s100_103 s103_106
private theorem s95_106 : Sum (candidate 8) 18241 2112 1124906 := join (a:=18241) (n:=960) (m:=1152) (z:=596942) (w:=527964) s95_100 s100_106
private theorem s85_106 : Sum (candidate 8) 16321 4032 403520 := join (a:=16321) (n:=1920) (m:=2112) (z:=(-721386)) (w:=1124906) s85_95 s95_106
private theorem s106_107 : Sum (candidate 8) 20353 192 35734 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 8) 20545 192 40535 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 8) 20353 384 76269 := join (a:=20353) (n:=192) (m:=192) (z:=35734) (w:=40535) s106_107 s107_108
private theorem s108_109 : Sum (candidate 8) 20737 192 37736 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 8) 20929 192 37009 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 8) 21121 192 78304 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 8) 20929 384 115313 := join (a:=20929) (n:=192) (m:=192) (z:=37009) (w:=78304) s109_110 s110_111
private theorem s108_111 : Sum (candidate 8) 20737 576 153049 := join (a:=20737) (n:=192) (m:=384) (z:=37736) (w:=115313) s108_109 s109_111
private theorem s106_111 : Sum (candidate 8) 20353 960 229318 := join (a:=20353) (n:=384) (m:=576) (z:=76269) (w:=153049) s106_108 s108_111
private theorem s111_112 : Sum (candidate 8) 21313 192 97835 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 8) 21505 192 87458 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 8) 21697 192 60233 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 8) 21505 384 147691 := join (a:=21505) (n:=192) (m:=192) (z:=87458) (w:=60233) s112_113 s113_114
private theorem s111_114 : Sum (candidate 8) 21313 576 245526 := join (a:=21313) (n:=192) (m:=384) (z:=97835) (w:=147691) s111_112 s112_114
private theorem s114_115 : Sum (candidate 8) 21889 192 65315 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 8) 22081 192 17354 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 8) 22273 192 (-21790) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 8) 22081 384 (-4436) := join (a:=22081) (n:=192) (m:=192) (z:=17354) (w:=(-21790)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 8) 21889 576 60879 := join (a:=21889) (n:=192) (m:=384) (z:=65315) (w:=(-4436)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 8) 21313 1152 306405 := join (a:=21313) (n:=576) (m:=576) (z:=245526) (w:=60879) s111_114 s114_117
private theorem s106_117 : Sum (candidate 8) 20353 2112 535723 := join (a:=20353) (n:=960) (m:=1152) (z:=229318) (w:=306405) s106_111 s111_117
private theorem s117_118 : Sum (candidate 8) 22465 192 (-66141) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 8) 22657 192 (-92035) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 8) 22465 384 (-158176) := join (a:=22465) (n:=192) (m:=192) (z:=(-66141)) (w:=(-92035)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 8) 22849 192 (-100952) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 8) 23041 192 (-116862) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 8) 23233 192 (-139181) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 8) 23041 384 (-256043) := join (a:=23041) (n:=192) (m:=192) (z:=(-116862)) (w:=(-139181)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 8) 22849 576 (-356995) := join (a:=22849) (n:=192) (m:=384) (z:=(-100952)) (w:=(-256043)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 8) 22465 960 (-515171) := join (a:=22465) (n:=384) (m:=576) (z:=(-158176)) (w:=(-356995)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 8) 23425 192 (-130604) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 8) 23617 192 (-130392) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 8) 23809 192 (-115904) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 8) 23617 384 (-246296) := join (a:=23617) (n:=192) (m:=192) (z:=(-130392)) (w:=(-115904)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 8) 23425 576 (-376900) := join (a:=23425) (n:=192) (m:=384) (z:=(-130604)) (w:=(-246296)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 8) 24001 192 (-77173) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 8) 24193 192 (-76546) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 8) 24385 192 (-99247) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 8) 24193 384 (-175793) := join (a:=24193) (n:=192) (m:=192) (z:=(-76546)) (w:=(-99247)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 8) 24001 576 (-252966) := join (a:=24001) (n:=192) (m:=384) (z:=(-77173)) (w:=(-175793)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 8) 23425 1152 (-629866) := join (a:=23425) (n:=576) (m:=576) (z:=(-376900)) (w:=(-252966)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 8) 22465 2112 (-1145037) := join (a:=22465) (n:=960) (m:=1152) (z:=(-515171)) (w:=(-629866)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 8) 20353 4224 (-609314) := join (a:=20353) (n:=2112) (m:=2112) (z:=535723) (w:=(-1145037)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 8) 16321 8256 (-205794) := join (a:=16321) (n:=4032) (m:=4224) (z:=403520) (w:=(-609314)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 8) 24577 192 (-112502) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 8) 24769 192 (-119141) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 8) 24577 384 (-231643) := join (a:=24577) (n:=192) (m:=192) (z:=(-112502)) (w:=(-119141)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 8) 24961 192 (-131122) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 8) 25153 192 (-119865) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 8) 25345 192 (-84691) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 8) 25153 384 (-204556) := join (a:=25153) (n:=192) (m:=192) (z:=(-119865)) (w:=(-84691)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 8) 24961 576 (-335678) := join (a:=24961) (n:=192) (m:=384) (z:=(-131122)) (w:=(-204556)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 8) 24577 960 (-567321) := join (a:=24577) (n:=384) (m:=576) (z:=(-231643)) (w:=(-335678)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 8) 25537 192 (-48239) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 8) 25729 192 (-35855) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 8) 25537 384 (-84094) := join (a:=25537) (n:=192) (m:=192) (z:=(-48239)) (w:=(-35855)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 8) 25921 192 (-17981) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 8) 26113 192 (-15202) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 8) 26305 192 (-13078) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 8) 26113 384 (-28280) := join (a:=26113) (n:=192) (m:=192) (z:=(-15202)) (w:=(-13078)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 8) 25921 576 (-46261) := join (a:=25921) (n:=192) (m:=384) (z:=(-17981)) (w:=(-28280)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 8) 25537 960 (-130355) := join (a:=25537) (n:=384) (m:=576) (z:=(-84094)) (w:=(-46261)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 8) 24577 1920 (-697676) := join (a:=24577) (n:=960) (m:=960) (z:=(-567321)) (w:=(-130355)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 8) 26497 192 (-9794) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 8) 26689 192 35990 := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 8) 26497 384 26196 := join (a:=26497) (n:=192) (m:=192) (z:=(-9794)) (w:=35990) s138_139 s139_140
private theorem s140_141 : Sum (candidate 8) 26881 192 41682 := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 8) 27073 192 51628 := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 8) 27265 192 79097 := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 8) 27073 384 130725 := join (a:=27073) (n:=192) (m:=192) (z:=51628) (w:=79097) s141_142 s142_143
private theorem s140_143 : Sum (candidate 8) 26881 576 172407 := join (a:=26881) (n:=192) (m:=384) (z:=41682) (w:=130725) s140_141 s141_143
private theorem s138_143 : Sum (candidate 8) 26497 960 198603 := join (a:=26497) (n:=384) (m:=576) (z:=26196) (w:=172407) s138_140 s140_143
private theorem s143_144 : Sum (candidate 8) 27457 192 83321 := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 8) 27649 192 46234 := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 8) 27841 192 51389 := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 8) 27649 384 97623 := join (a:=27649) (n:=192) (m:=192) (z:=46234) (w:=51389) s144_145 s145_146
private theorem s143_146 : Sum (candidate 8) 27457 576 180944 := join (a:=27457) (n:=192) (m:=384) (z:=83321) (w:=97623) s143_144 s144_146
private theorem s146_147 : Sum (candidate 8) 28033 192 44317 := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 8) 28225 192 88705 := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 8) 28417 192 105357 := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 8) 28225 384 194062 := join (a:=28225) (n:=192) (m:=192) (z:=88705) (w:=105357) s147_148 s148_149
private theorem s146_149 : Sum (candidate 8) 28033 576 238379 := join (a:=28033) (n:=192) (m:=384) (z:=44317) (w:=194062) s146_147 s147_149
private theorem s143_149 : Sum (candidate 8) 27457 1152 419323 := join (a:=27457) (n:=576) (m:=576) (z:=180944) (w:=238379) s143_146 s146_149
private theorem s138_149 : Sum (candidate 8) 26497 2112 617926 := join (a:=26497) (n:=960) (m:=1152) (z:=198603) (w:=419323) s138_143 s143_149
private theorem s128_149 : Sum (candidate 8) 24577 4032 (-79750) := join (a:=24577) (n:=1920) (m:=2112) (z:=(-697676)) (w:=617926) s128_138 s138_149
private theorem s149_150 : Sum (candidate 8) 28609 192 103233 := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 8) 28801 192 98559 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 8) 28609 384 201792 := join (a:=28609) (n:=192) (m:=192) (z:=103233) (w:=98559) s149_150 s150_151
private theorem s151_152 : Sum (candidate 8) 28993 192 67962 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 8) 29185 192 31503 := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 8) 29377 192 49711 := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 8) 29185 384 81214 := join (a:=29185) (n:=192) (m:=192) (z:=31503) (w:=49711) s152_153 s153_154
private theorem s151_154 : Sum (candidate 8) 28993 576 149176 := join (a:=28993) (n:=192) (m:=384) (z:=67962) (w:=81214) s151_152 s152_154
private theorem s149_154 : Sum (candidate 8) 28609 960 350968 := join (a:=28609) (n:=384) (m:=576) (z:=201792) (w:=149176) s149_151 s151_154
private theorem s154_155 : Sum (candidate 8) 29569 192 53630 := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 8) 29761 192 42666 := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 8) 29953 192 44388 := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 8) 29761 384 87054 := join (a:=29761) (n:=192) (m:=192) (z:=42666) (w:=44388) s155_156 s156_157
private theorem s154_157 : Sum (candidate 8) 29569 576 140684 := join (a:=29569) (n:=192) (m:=384) (z:=53630) (w:=87054) s154_155 s155_157
private theorem s157_158 : Sum (candidate 8) 30145 192 56774 := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 8) 30337 192 16149 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 8) 30529 192 25170 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 8) 30337 384 41319 := join (a:=30337) (n:=192) (m:=192) (z:=16149) (w:=25170) s158_159 s159_160
private theorem s157_160 : Sum (candidate 8) 30145 576 98093 := join (a:=30145) (n:=192) (m:=384) (z:=56774) (w:=41319) s157_158 s158_160
private theorem s154_160 : Sum (candidate 8) 29569 1152 238777 := join (a:=29569) (n:=576) (m:=576) (z:=140684) (w:=98093) s154_157 s157_160
private theorem s149_160 : Sum (candidate 8) 28609 2112 589745 := join (a:=28609) (n:=960) (m:=1152) (z:=350968) (w:=238777) s149_154 s154_160
private theorem s160_161 : Sum (candidate 8) 30721 192 26466 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 8) 30913 192 50028 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 8) 30721 384 76494 := join (a:=30721) (n:=192) (m:=192) (z:=26466) (w:=50028) s160_161 s161_162
private theorem s162_163 : Sum (candidate 8) 31105 192 39719 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 8) 31297 192 19803 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 8) 31489 192 (-1867) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 8) 31297 384 17936 := join (a:=31297) (n:=192) (m:=192) (z:=19803) (w:=(-1867)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 8) 31105 576 57655 := join (a:=31105) (n:=192) (m:=384) (z:=39719) (w:=17936) s162_163 s163_165
private theorem s160_165 : Sum (candidate 8) 30721 960 134149 := join (a:=30721) (n:=384) (m:=576) (z:=76494) (w:=57655) s160_162 s162_165
private theorem s165_166 : Sum (candidate 8) 31681 192 17696 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 8) 31873 192 33957 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 8) 32065 192 28390 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 8) 31873 384 62347 := join (a:=31873) (n:=192) (m:=192) (z:=33957) (w:=28390) s166_167 s167_168
private theorem s165_168 : Sum (candidate 8) 31681 576 80043 := join (a:=31681) (n:=192) (m:=384) (z:=17696) (w:=62347) s165_166 s166_168
private theorem s168_169 : Sum (candidate 8) 32257 192 37061 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 8) 32449 192 18086 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 8) 32641 128 9921 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 8) 32449 320 28007 := join (a:=32449) (n:=192) (m:=128) (z:=18086) (w:=9921) s169_170 s170_171
private theorem s168_171 : Sum (candidate 8) 32257 512 65068 := join (a:=32257) (n:=192) (m:=320) (z:=37061) (w:=28007) s168_169 s169_171
private theorem s165_171 : Sum (candidate 8) 31681 1088 145111 := join (a:=31681) (n:=576) (m:=512) (z:=80043) (w:=65068) s165_168 s168_171
private theorem s160_171 : Sum (candidate 8) 30721 2048 279260 := join (a:=30721) (n:=960) (m:=1088) (z:=134149) (w:=145111) s160_165 s165_171
private theorem s149_171 : Sum (candidate 8) 28609 4160 869005 := join (a:=28609) (n:=2112) (m:=2048) (z:=589745) (w:=279260) s149_160 s160_171
private theorem s128_171 : Sum (candidate 8) 24577 8192 789255 := join (a:=24577) (n:=4032) (m:=4160) (z:=(-79750)) (w:=869005) s128_149 s149_171
private theorem s85_171 : Sum (candidate 8) 16321 16448 583461 := join (a:=16321) (n:=8256) (m:=8192) (z:=(-205794)) (w:=789255) s85_128 s128_171
private theorem s0_171 : Sum (candidate 8) 1 32768 505904 := join (a:=1) (n:=16320) (m:=16448) (z:=(-77557)) (w:=583461) s0_85 s85_171
public theorem bound : Sum (candidate 8) 1 32768 505904 := s0_171
end ButheNumeric.Rect.RectHead8Part00
