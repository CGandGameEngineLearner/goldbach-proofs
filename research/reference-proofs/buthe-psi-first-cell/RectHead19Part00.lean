module
public import RectOps
namespace ButheNumeric.Rect.RectHead19Part00
private theorem s0_1 : Sum (candidate 19) 1 192 (-7682) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 19) 193 192 46437 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 19) 1 384 38755 := join (a:=1) (n:=192) (m:=192) (z:=(-7682)) (w:=46437) s0_1 s1_2
private theorem s2_3 : Sum (candidate 19) 385 192 (-16876) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 19) 577 192 (-132194) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 19) 769 192 181737 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 19) 577 384 49543 := join (a:=577) (n:=192) (m:=192) (z:=(-132194)) (w:=181737) s3_4 s4_5
private theorem s2_5 : Sum (candidate 19) 385 576 32667 := join (a:=385) (n:=192) (m:=384) (z:=(-16876)) (w:=49543) s2_3 s3_5
private theorem s0_5 : Sum (candidate 19) 1 960 71422 := join (a:=1) (n:=384) (m:=576) (z:=38755) (w:=32667) s0_2 s2_5
private theorem s5_6 : Sum (candidate 19) 961 192 (-119943) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 19) 1153 192 (-66912) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 19) 961 384 (-186855) := join (a:=961) (n:=192) (m:=192) (z:=(-119943)) (w:=(-66912)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 19) 1345 192 313886 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 19) 1537 192 (-261925) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 19) 1729 192 (-63076) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 19) 1537 384 (-325001) := join (a:=1537) (n:=192) (m:=192) (z:=(-261925)) (w:=(-63076)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 19) 1345 576 (-11115) := join (a:=1345) (n:=192) (m:=384) (z:=313886) (w:=(-325001)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 19) 961 960 (-197970) := join (a:=961) (n:=384) (m:=576) (z:=(-186855)) (w:=(-11115)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 19) 1 1920 (-126548) := join (a:=1) (n:=960) (m:=960) (z:=71422) (w:=(-197970)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 19) 1921 192 139687 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 19) 2113 192 68805 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 19) 1921 384 208492 := join (a:=1921) (n:=192) (m:=192) (z:=139687) (w:=68805) s10_11 s11_12
private theorem s12_13 : Sum (candidate 19) 2305 192 34193 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 19) 2497 192 (-126533) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 19) 2689 192 (-78641) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 19) 2497 384 (-205174) := join (a:=2497) (n:=192) (m:=192) (z:=(-126533)) (w:=(-78641)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 19) 2305 576 (-170981) := join (a:=2305) (n:=192) (m:=384) (z:=34193) (w:=(-205174)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 19) 1921 960 37511 := join (a:=1921) (n:=384) (m:=576) (z:=208492) (w:=(-170981)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 19) 2881 192 (-67641) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 19) 3073 192 74552 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 19) 3265 192 124358 := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 19) 3073 384 198910 := join (a:=3073) (n:=192) (m:=192) (z:=74552) (w:=124358) s16_17 s17_18
private theorem s15_18 : Sum (candidate 19) 2881 576 131269 := join (a:=2881) (n:=192) (m:=384) (z:=(-67641)) (w:=198910) s15_16 s16_18
private theorem s18_19 : Sum (candidate 19) 3457 192 95264 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 19) 3649 192 60908 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 19) 3841 192 (-54143) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 19) 3649 384 6765 := join (a:=3649) (n:=192) (m:=192) (z:=60908) (w:=(-54143)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 19) 3457 576 102029 := join (a:=3457) (n:=192) (m:=384) (z:=95264) (w:=6765) s18_19 s19_21
private theorem s15_21 : Sum (candidate 19) 2881 1152 233298 := join (a:=2881) (n:=576) (m:=576) (z:=131269) (w:=102029) s15_18 s18_21
private theorem s10_21 : Sum (candidate 19) 1921 2112 270809 := join (a:=1921) (n:=960) (m:=1152) (z:=37511) (w:=233298) s10_15 s15_21
private theorem s0_21 : Sum (candidate 19) 1 4032 144261 := join (a:=1) (n:=1920) (m:=2112) (z:=(-126548)) (w:=270809) s0_10 s10_21
private theorem s21_22 : Sum (candidate 19) 4033 192 (-187597) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 19) 4225 192 (-125130) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 19) 4033 384 (-312727) := join (a:=4033) (n:=192) (m:=192) (z:=(-187597)) (w:=(-125130)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 19) 4417 192 (-74920) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 19) 4609 192 (-4061) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 19) 4801 192 94109 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 19) 4609 384 90048 := join (a:=4609) (n:=192) (m:=192) (z:=(-4061)) (w:=94109) s24_25 s25_26
private theorem s23_26 : Sum (candidate 19) 4417 576 15128 := join (a:=4417) (n:=192) (m:=384) (z:=(-74920)) (w:=90048) s23_24 s24_26
private theorem s21_26 : Sum (candidate 19) 4033 960 (-297599) := join (a:=4033) (n:=384) (m:=576) (z:=(-312727)) (w:=15128) s21_23 s23_26
private theorem s26_27 : Sum (candidate 19) 4993 192 194336 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 19) 5185 192 158285 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 19) 4993 384 352621 := join (a:=4993) (n:=192) (m:=192) (z:=194336) (w:=158285) s26_27 s27_28
private theorem s28_29 : Sum (candidate 19) 5377 192 29538 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 19) 5569 192 (-58665) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 19) 5761 192 (-76893) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 19) 5569 384 (-135558) := join (a:=5569) (n:=192) (m:=192) (z:=(-58665)) (w:=(-76893)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 19) 5377 576 (-106020) := join (a:=5377) (n:=192) (m:=384) (z:=29538) (w:=(-135558)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 19) 4993 960 246601 := join (a:=4993) (n:=384) (m:=576) (z:=352621) (w:=(-106020)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 19) 4033 1920 (-50998) := join (a:=4033) (n:=960) (m:=960) (z:=(-297599)) (w:=246601) s21_26 s26_31
private theorem s31_32 : Sum (candidate 19) 5953 192 (-101063) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 19) 6145 192 16389 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 19) 5953 384 (-84674) := join (a:=5953) (n:=192) (m:=192) (z:=(-101063)) (w:=16389) s31_32 s32_33
private theorem s33_34 : Sum (candidate 19) 6337 192 10618 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 19) 6529 192 (-31252) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 19) 6721 192 (-31864) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 19) 6529 384 (-63116) := join (a:=6529) (n:=192) (m:=192) (z:=(-31252)) (w:=(-31864)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 19) 6337 576 (-52498) := join (a:=6337) (n:=192) (m:=384) (z:=10618) (w:=(-63116)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 19) 5953 960 (-137172) := join (a:=5953) (n:=384) (m:=576) (z:=(-84674)) (w:=(-52498)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 19) 6913 192 (-43646) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 19) 7105 192 (-116694) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 19) 7297 192 (-142202) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 19) 7105 384 (-258896) := join (a:=7105) (n:=192) (m:=192) (z:=(-116694)) (w:=(-142202)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 19) 6913 576 (-302542) := join (a:=6913) (n:=192) (m:=384) (z:=(-43646)) (w:=(-258896)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 19) 7489 192 10562 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 19) 7681 192 92598 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 19) 7873 192 140853 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 19) 7681 384 233451 := join (a:=7681) (n:=192) (m:=192) (z:=92598) (w:=140853) s40_41 s41_42
private theorem s39_42 : Sum (candidate 19) 7489 576 244013 := join (a:=7489) (n:=192) (m:=384) (z:=10562) (w:=233451) s39_40 s40_42
private theorem s36_42 : Sum (candidate 19) 6913 1152 (-58529) := join (a:=6913) (n:=576) (m:=576) (z:=(-302542)) (w:=244013) s36_39 s39_42
private theorem s31_42 : Sum (candidate 19) 5953 2112 (-195701) := join (a:=5953) (n:=960) (m:=1152) (z:=(-137172)) (w:=(-58529)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 19) 4033 4032 (-246699) := join (a:=4033) (n:=1920) (m:=2112) (z:=(-50998)) (w:=(-195701)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 19) 1 8064 (-102438) := join (a:=1) (n:=4032) (m:=4032) (z:=144261) (w:=(-246699)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 19) 8065 192 158640 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 19) 8257 192 57166 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 19) 8065 384 215806 := join (a:=8065) (n:=192) (m:=192) (z:=158640) (w:=57166) s42_43 s43_44
private theorem s44_45 : Sum (candidate 19) 8449 192 36452 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 19) 8641 192 41299 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 19) 8833 192 68482 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 19) 8641 384 109781 := join (a:=8641) (n:=192) (m:=192) (z:=41299) (w:=68482) s45_46 s46_47
private theorem s44_47 : Sum (candidate 19) 8449 576 146233 := join (a:=8449) (n:=192) (m:=384) (z:=36452) (w:=109781) s44_45 s45_47
private theorem s42_47 : Sum (candidate 19) 8065 960 362039 := join (a:=8065) (n:=384) (m:=576) (z:=215806) (w:=146233) s42_44 s44_47
private theorem s47_48 : Sum (candidate 19) 9025 192 77822 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 19) 9217 192 31358 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 19) 9025 384 109180 := join (a:=9025) (n:=192) (m:=192) (z:=77822) (w:=31358) s47_48 s48_49
private theorem s49_50 : Sum (candidate 19) 9409 192 (-62237) := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 19) 9601 192 (-109211) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 19) 9793 192 (-134234) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 19) 9601 384 (-243445) := join (a:=9601) (n:=192) (m:=192) (z:=(-109211)) (w:=(-134234)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 19) 9409 576 (-305682) := join (a:=9409) (n:=192) (m:=384) (z:=(-62237)) (w:=(-243445)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 19) 9025 960 (-196502) := join (a:=9025) (n:=384) (m:=576) (z:=109180) (w:=(-305682)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 19) 8065 1920 165537 := join (a:=8065) (n:=960) (m:=960) (z:=362039) (w:=(-196502)) s42_47 s47_52
private theorem s52_53 : Sum (candidate 19) 9985 192 (-104121) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 19) 10177 192 (-90375) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 19) 9985 384 (-194496) := join (a:=9985) (n:=192) (m:=192) (z:=(-104121)) (w:=(-90375)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 19) 10369 192 (-120011) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 19) 10561 192 (-106380) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 19) 10753 192 (-38113) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 19) 10561 384 (-144493) := join (a:=10561) (n:=192) (m:=192) (z:=(-106380)) (w:=(-38113)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 19) 10369 576 (-264504) := join (a:=10369) (n:=192) (m:=384) (z:=(-120011)) (w:=(-144493)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 19) 9985 960 (-459000) := join (a:=9985) (n:=384) (m:=576) (z:=(-194496)) (w:=(-264504)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 19) 10945 192 (-16205) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 19) 11137 192 12100 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 19) 11329 192 52297 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 19) 11137 384 64397 := join (a:=11137) (n:=192) (m:=192) (z:=12100) (w:=52297) s58_59 s59_60
private theorem s57_60 : Sum (candidate 19) 10945 576 48192 := join (a:=10945) (n:=192) (m:=384) (z:=(-16205)) (w:=64397) s57_58 s58_60
private theorem s60_61 : Sum (candidate 19) 11521 192 70225 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 19) 11713 192 51543 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 19) 11905 192 101346 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 19) 11713 384 152889 := join (a:=11713) (n:=192) (m:=192) (z:=51543) (w:=101346) s61_62 s62_63
private theorem s60_63 : Sum (candidate 19) 11521 576 223114 := join (a:=11521) (n:=192) (m:=384) (z:=70225) (w:=152889) s60_61 s61_63
private theorem s57_63 : Sum (candidate 19) 10945 1152 271306 := join (a:=10945) (n:=576) (m:=576) (z:=48192) (w:=223114) s57_60 s60_63
private theorem s52_63 : Sum (candidate 19) 9985 2112 (-187694) := join (a:=9985) (n:=960) (m:=1152) (z:=(-459000)) (w:=271306) s52_57 s57_63
private theorem s42_63 : Sum (candidate 19) 8065 4032 (-22157) := join (a:=8065) (n:=1920) (m:=2112) (z:=165537) (w:=(-187694)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 19) 12097 192 85760 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 19) 12289 192 44469 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 19) 12097 384 130229 := join (a:=12097) (n:=192) (m:=192) (z:=85760) (w:=44469) s63_64 s64_65
private theorem s65_66 : Sum (candidate 19) 12481 192 44001 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 19) 12673 192 36535 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 19) 12865 192 30352 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 19) 12673 384 66887 := join (a:=12673) (n:=192) (m:=192) (z:=36535) (w:=30352) s66_67 s67_68
private theorem s65_68 : Sum (candidate 19) 12481 576 110888 := join (a:=12481) (n:=192) (m:=384) (z:=44001) (w:=66887) s65_66 s66_68
private theorem s63_68 : Sum (candidate 19) 12097 960 241117 := join (a:=12097) (n:=384) (m:=576) (z:=130229) (w:=110888) s63_65 s65_68
private theorem s68_69 : Sum (candidate 19) 13057 192 35576 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 19) 13249 192 11779 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 19) 13441 192 32350 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 19) 13249 384 44129 := join (a:=13249) (n:=192) (m:=192) (z:=11779) (w:=32350) s69_70 s70_71
private theorem s68_71 : Sum (candidate 19) 13057 576 79705 := join (a:=13057) (n:=192) (m:=384) (z:=35576) (w:=44129) s68_69 s69_71
private theorem s71_72 : Sum (candidate 19) 13633 192 21932 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 19) 13825 192 21416 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 19) 14017 192 (-17761) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 19) 13825 384 3655 := join (a:=13825) (n:=192) (m:=192) (z:=21416) (w:=(-17761)) s72_73 s73_74
private theorem s71_74 : Sum (candidate 19) 13633 576 25587 := join (a:=13633) (n:=192) (m:=384) (z:=21932) (w:=3655) s71_72 s72_74
private theorem s68_74 : Sum (candidate 19) 13057 1152 105292 := join (a:=13057) (n:=576) (m:=576) (z:=79705) (w:=25587) s68_71 s71_74
private theorem s63_74 : Sum (candidate 19) 12097 2112 346409 := join (a:=12097) (n:=960) (m:=1152) (z:=241117) (w:=105292) s63_68 s68_74
private theorem s74_75 : Sum (candidate 19) 14209 192 18489 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 19) 14401 192 8527 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 19) 14209 384 27016 := join (a:=14209) (n:=192) (m:=192) (z:=18489) (w:=8527) s74_75 s75_76
private theorem s76_77 : Sum (candidate 19) 14593 192 36590 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 19) 14785 192 8295 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 19) 14977 192 (-45412) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 19) 14785 384 (-37117) := join (a:=14785) (n:=192) (m:=192) (z:=8295) (w:=(-45412)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 19) 14593 576 (-527) := join (a:=14593) (n:=192) (m:=384) (z:=36590) (w:=(-37117)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 19) 14209 960 26489 := join (a:=14209) (n:=384) (m:=576) (z:=27016) (w:=(-527)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 19) 15169 192 (-92463) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 19) 15361 192 (-64996) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 19) 15553 192 (-56388) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 19) 15361 384 (-121384) := join (a:=15361) (n:=192) (m:=192) (z:=(-64996)) (w:=(-56388)) s80_81 s81_82
private theorem s79_82 : Sum (candidate 19) 15169 576 (-213847) := join (a:=15169) (n:=192) (m:=384) (z:=(-92463)) (w:=(-121384)) s79_80 s80_82
private theorem s82_83 : Sum (candidate 19) 15745 192 (-85378) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 19) 15937 192 (-111470) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 19) 16129 192 (-120439) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 19) 15937 384 (-231909) := join (a:=15937) (n:=192) (m:=192) (z:=(-111470)) (w:=(-120439)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 19) 15745 576 (-317287) := join (a:=15745) (n:=192) (m:=384) (z:=(-85378)) (w:=(-231909)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 19) 15169 1152 (-531134) := join (a:=15169) (n:=576) (m:=576) (z:=(-213847)) (w:=(-317287)) s79_82 s82_85
private theorem s74_85 : Sum (candidate 19) 14209 2112 (-504645) := join (a:=14209) (n:=960) (m:=1152) (z:=26489) (w:=(-531134)) s74_79 s79_85
private theorem s63_85 : Sum (candidate 19) 12097 4224 (-158236) := join (a:=12097) (n:=2112) (m:=2112) (z:=346409) (w:=(-504645)) s63_74 s74_85
private theorem s42_85 : Sum (candidate 19) 8065 8256 (-180393) := join (a:=8065) (n:=4032) (m:=4224) (z:=(-22157)) (w:=(-158236)) s42_63 s63_85
private theorem s0_85 : Sum (candidate 19) 1 16320 (-282831) := join (a:=1) (n:=8064) (m:=8256) (z:=(-102438)) (w:=(-180393)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 19) 16321 192 (-91071) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 19) 16513 192 (-34369) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 19) 16321 384 (-125440) := join (a:=16321) (n:=192) (m:=192) (z:=(-91071)) (w:=(-34369)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 19) 16705 192 2256 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 19) 16897 192 36008 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 19) 17089 192 67827 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 19) 16897 384 103835 := join (a:=16897) (n:=192) (m:=192) (z:=36008) (w:=67827) s88_89 s89_90
private theorem s87_90 : Sum (candidate 19) 16705 576 106091 := join (a:=16705) (n:=192) (m:=384) (z:=2256) (w:=103835) s87_88 s88_90
private theorem s85_90 : Sum (candidate 19) 16321 960 (-19349) := join (a:=16321) (n:=384) (m:=576) (z:=(-125440)) (w:=106091) s85_87 s87_90
private theorem s90_91 : Sum (candidate 19) 17281 192 52084 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 19) 17473 192 23283 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 19) 17281 384 75367 := join (a:=17281) (n:=192) (m:=192) (z:=52084) (w:=23283) s90_91 s91_92
private theorem s92_93 : Sum (candidate 19) 17665 192 4648 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 19) 17857 192 3741 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 19) 18049 192 (-11487) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 19) 17857 384 (-7746) := join (a:=17857) (n:=192) (m:=192) (z:=3741) (w:=(-11487)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 19) 17665 576 (-3098) := join (a:=17665) (n:=192) (m:=384) (z:=4648) (w:=(-7746)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 19) 17281 960 72269 := join (a:=17281) (n:=384) (m:=576) (z:=75367) (w:=(-3098)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 19) 16321 1920 52920 := join (a:=16321) (n:=960) (m:=960) (z:=(-19349)) (w:=72269) s85_90 s90_95
private theorem s95_96 : Sum (candidate 19) 18241 192 (-34014) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 19) 18433 192 (-32062) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 19) 18241 384 (-66076) := join (a:=18241) (n:=192) (m:=192) (z:=(-34014)) (w:=(-32062)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 19) 18625 192 24673 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 19) 18817 192 30242 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 19) 19009 192 21967 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 19) 18817 384 52209 := join (a:=18817) (n:=192) (m:=192) (z:=30242) (w:=21967) s98_99 s99_100
private theorem s97_100 : Sum (candidate 19) 18625 576 76882 := join (a:=18625) (n:=192) (m:=384) (z:=24673) (w:=52209) s97_98 s98_100
private theorem s95_100 : Sum (candidate 19) 18241 960 10806 := join (a:=18241) (n:=384) (m:=576) (z:=(-66076)) (w:=76882) s95_97 s97_100
private theorem s100_101 : Sum (candidate 19) 19201 192 394 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 19) 19393 192 9748 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 19) 19585 192 12544 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 19) 19393 384 22292 := join (a:=19393) (n:=192) (m:=192) (z:=9748) (w:=12544) s101_102 s102_103
private theorem s100_103 : Sum (candidate 19) 19201 576 22686 := join (a:=19201) (n:=192) (m:=384) (z:=394) (w:=22292) s100_101 s101_103
private theorem s103_104 : Sum (candidate 19) 19777 192 27183 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 19) 19969 192 36683 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 19) 20161 192 37762 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 19) 19969 384 74445 := join (a:=19969) (n:=192) (m:=192) (z:=36683) (w:=37762) s104_105 s105_106
private theorem s103_106 : Sum (candidate 19) 19777 576 101628 := join (a:=19777) (n:=192) (m:=384) (z:=27183) (w:=74445) s103_104 s104_106
private theorem s100_106 : Sum (candidate 19) 19201 1152 124314 := join (a:=19201) (n:=576) (m:=576) (z:=22686) (w:=101628) s100_103 s103_106
private theorem s95_106 : Sum (candidate 19) 18241 2112 135120 := join (a:=18241) (n:=960) (m:=1152) (z:=10806) (w:=124314) s95_100 s100_106
private theorem s85_106 : Sum (candidate 19) 16321 4032 188040 := join (a:=16321) (n:=1920) (m:=2112) (z:=52920) (w:=135120) s85_95 s95_106
private theorem s106_107 : Sum (candidate 19) 20353 192 49109 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 19) 20545 192 71245 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 19) 20353 384 120354 := join (a:=20353) (n:=192) (m:=192) (z:=49109) (w:=71245) s106_107 s107_108
private theorem s108_109 : Sum (candidate 19) 20737 192 69248 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 19) 20929 192 64007 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 19) 21121 192 61491 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 19) 20929 384 125498 := join (a:=20929) (n:=192) (m:=192) (z:=64007) (w:=61491) s109_110 s110_111
private theorem s108_111 : Sum (candidate 19) 20737 576 194746 := join (a:=20737) (n:=192) (m:=384) (z:=69248) (w:=125498) s108_109 s109_111
private theorem s106_111 : Sum (candidate 19) 20353 960 315100 := join (a:=20353) (n:=384) (m:=576) (z:=120354) (w:=194746) s106_108 s108_111
private theorem s111_112 : Sum (candidate 19) 21313 192 62427 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 19) 21505 192 63302 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 19) 21697 192 56356 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 19) 21505 384 119658 := join (a:=21505) (n:=192) (m:=192) (z:=63302) (w:=56356) s112_113 s113_114
private theorem s111_114 : Sum (candidate 19) 21313 576 182085 := join (a:=21313) (n:=192) (m:=384) (z:=62427) (w:=119658) s111_112 s112_114
private theorem s114_115 : Sum (candidate 19) 21889 192 59713 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 19) 22081 192 52085 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 19) 22273 192 28295 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 19) 22081 384 80380 := join (a:=22081) (n:=192) (m:=192) (z:=52085) (w:=28295) s115_116 s116_117
private theorem s114_117 : Sum (candidate 19) 21889 576 140093 := join (a:=21889) (n:=192) (m:=384) (z:=59713) (w:=80380) s114_115 s115_117
private theorem s111_117 : Sum (candidate 19) 21313 1152 322178 := join (a:=21313) (n:=576) (m:=576) (z:=182085) (w:=140093) s111_114 s114_117
private theorem s106_117 : Sum (candidate 19) 20353 2112 637278 := join (a:=20353) (n:=960) (m:=1152) (z:=315100) (w:=322178) s106_111 s111_117
private theorem s117_118 : Sum (candidate 19) 22465 192 7245 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 19) 22657 192 (-33715) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 19) 22465 384 (-26470) := join (a:=22465) (n:=192) (m:=192) (z:=7245) (w:=(-33715)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 19) 22849 192 (-38606) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 19) 23041 192 (-44130) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 19) 23233 192 (-36227) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 19) 23041 384 (-80357) := join (a:=23041) (n:=192) (m:=192) (z:=(-44130)) (w:=(-36227)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 19) 22849 576 (-118963) := join (a:=22849) (n:=192) (m:=384) (z:=(-38606)) (w:=(-80357)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 19) 22465 960 (-145433) := join (a:=22465) (n:=384) (m:=576) (z:=(-26470)) (w:=(-118963)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 19) 23425 192 (-28652) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 19) 23617 192 (-21166) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 19) 23809 192 (-50057) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 19) 23617 384 (-71223) := join (a:=23617) (n:=192) (m:=192) (z:=(-21166)) (w:=(-50057)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 19) 23425 576 (-99875) := join (a:=23425) (n:=192) (m:=384) (z:=(-28652)) (w:=(-71223)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 19) 24001 192 (-57914) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 19) 24193 192 (-74005) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 19) 24385 192 (-79832) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 19) 24193 384 (-153837) := join (a:=24193) (n:=192) (m:=192) (z:=(-74005)) (w:=(-79832)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 19) 24001 576 (-211751) := join (a:=24001) (n:=192) (m:=384) (z:=(-57914)) (w:=(-153837)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 19) 23425 1152 (-311626) := join (a:=23425) (n:=576) (m:=576) (z:=(-99875)) (w:=(-211751)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 19) 22465 2112 (-457059) := join (a:=22465) (n:=960) (m:=1152) (z:=(-145433)) (w:=(-311626)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 19) 20353 4224 180219 := join (a:=20353) (n:=2112) (m:=2112) (z:=637278) (w:=(-457059)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 19) 16321 8256 368259 := join (a:=16321) (n:=4032) (m:=4224) (z:=188040) (w:=180219) s85_106 s106_128
private theorem s128_129 : Sum (candidate 19) 24577 192 (-79584) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 19) 24769 192 (-81612) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 19) 24577 384 (-161196) := join (a:=24577) (n:=192) (m:=192) (z:=(-79584)) (w:=(-81612)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 19) 24961 192 (-75550) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 19) 25153 192 (-62779) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 19) 25345 192 (-58620) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 19) 25153 384 (-121399) := join (a:=25153) (n:=192) (m:=192) (z:=(-62779)) (w:=(-58620)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 19) 24961 576 (-196949) := join (a:=24961) (n:=192) (m:=384) (z:=(-75550)) (w:=(-121399)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 19) 24577 960 (-358145) := join (a:=24577) (n:=384) (m:=576) (z:=(-161196)) (w:=(-196949)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 19) 25537 192 (-53145) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 19) 25729 192 (-67909) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 19) 25537 384 (-121054) := join (a:=25537) (n:=192) (m:=192) (z:=(-53145)) (w:=(-67909)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 19) 25921 192 (-63900) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 19) 26113 192 (-57483) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 19) 26305 192 (-48762) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 19) 26113 384 (-106245) := join (a:=26113) (n:=192) (m:=192) (z:=(-57483)) (w:=(-48762)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 19) 25921 576 (-170145) := join (a:=25921) (n:=192) (m:=384) (z:=(-63900)) (w:=(-106245)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 19) 25537 960 (-291199) := join (a:=25537) (n:=384) (m:=576) (z:=(-121054)) (w:=(-170145)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 19) 24577 1920 (-649344) := join (a:=24577) (n:=960) (m:=960) (z:=(-358145)) (w:=(-291199)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 19) 26497 192 (-39127) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 19) 26689 192 (-52828) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 19) 26497 384 (-91955) := join (a:=26497) (n:=192) (m:=192) (z:=(-39127)) (w:=(-52828)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 19) 26881 192 (-45953) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 19) 27073 192 (-42950) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 19) 27265 192 (-32737) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 19) 27073 384 (-75687) := join (a:=27073) (n:=192) (m:=192) (z:=(-42950)) (w:=(-32737)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 19) 26881 576 (-121640) := join (a:=26881) (n:=192) (m:=384) (z:=(-45953)) (w:=(-75687)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 19) 26497 960 (-213595) := join (a:=26497) (n:=384) (m:=576) (z:=(-91955)) (w:=(-121640)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 19) 27457 192 (-2340) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 19) 27649 192 6153 := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 19) 27841 192 18485 := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 19) 27649 384 24638 := join (a:=27649) (n:=192) (m:=192) (z:=6153) (w:=18485) s144_145 s145_146
private theorem s143_146 : Sum (candidate 19) 27457 576 22298 := join (a:=27457) (n:=192) (m:=384) (z:=(-2340)) (w:=24638) s143_144 s144_146
private theorem s146_147 : Sum (candidate 19) 28033 192 28322 := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 19) 28225 192 45931 := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 19) 28417 192 66366 := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 19) 28225 384 112297 := join (a:=28225) (n:=192) (m:=192) (z:=45931) (w:=66366) s147_148 s148_149
private theorem s146_149 : Sum (candidate 19) 28033 576 140619 := join (a:=28033) (n:=192) (m:=384) (z:=28322) (w:=112297) s146_147 s147_149
private theorem s143_149 : Sum (candidate 19) 27457 1152 162917 := join (a:=27457) (n:=576) (m:=576) (z:=22298) (w:=140619) s143_146 s146_149
private theorem s138_149 : Sum (candidate 19) 26497 2112 (-50678) := join (a:=26497) (n:=960) (m:=1152) (z:=(-213595)) (w:=162917) s138_143 s143_149
private theorem s128_149 : Sum (candidate 19) 24577 4032 (-700022) := join (a:=24577) (n:=1920) (m:=2112) (z:=(-649344)) (w:=(-50678)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 19) 28609 192 55058 := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 19) 28801 192 69798 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 19) 28609 384 124856 := join (a:=28609) (n:=192) (m:=192) (z:=55058) (w:=69798) s149_150 s150_151
private theorem s151_152 : Sum (candidate 19) 28993 192 73357 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 19) 29185 192 92232 := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 19) 29377 192 90198 := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 19) 29185 384 182430 := join (a:=29185) (n:=192) (m:=192) (z:=92232) (w:=90198) s152_153 s153_154
private theorem s151_154 : Sum (candidate 19) 28993 576 255787 := join (a:=28993) (n:=192) (m:=384) (z:=73357) (w:=182430) s151_152 s152_154
private theorem s149_154 : Sum (candidate 19) 28609 960 380643 := join (a:=28609) (n:=384) (m:=576) (z:=124856) (w:=255787) s149_151 s151_154
private theorem s154_155 : Sum (candidate 19) 29569 192 87275 := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 19) 29761 192 78233 := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 19) 29953 192 55146 := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 19) 29761 384 133379 := join (a:=29761) (n:=192) (m:=192) (z:=78233) (w:=55146) s155_156 s156_157
private theorem s154_157 : Sum (candidate 19) 29569 576 220654 := join (a:=29569) (n:=192) (m:=384) (z:=87275) (w:=133379) s154_155 s155_157
private theorem s157_158 : Sum (candidate 19) 30145 192 65274 := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 19) 30337 192 47354 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 19) 30529 192 25170 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 19) 30337 384 72524 := join (a:=30337) (n:=192) (m:=192) (z:=47354) (w:=25170) s158_159 s159_160
private theorem s157_160 : Sum (candidate 19) 30145 576 137798 := join (a:=30145) (n:=192) (m:=384) (z:=65274) (w:=72524) s157_158 s158_160
private theorem s154_160 : Sum (candidate 19) 29569 1152 358452 := join (a:=29569) (n:=576) (m:=576) (z:=220654) (w:=137798) s154_157 s157_160
private theorem s149_160 : Sum (candidate 19) 28609 2112 739095 := join (a:=28609) (n:=960) (m:=1152) (z:=380643) (w:=358452) s149_154 s154_160
private theorem s160_161 : Sum (candidate 19) 30721 192 13100 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 19) 30913 192 30017 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 19) 30721 384 43117 := join (a:=30721) (n:=192) (m:=192) (z:=13100) (w:=30017) s160_161 s161_162
private theorem s162_163 : Sum (candidate 19) 31105 192 34209 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 19) 31297 192 22118 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 19) 31489 192 29472 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 19) 31297 384 51590 := join (a:=31297) (n:=192) (m:=192) (z:=22118) (w:=29472) s163_164 s164_165
private theorem s162_165 : Sum (candidate 19) 31105 576 85799 := join (a:=31105) (n:=192) (m:=384) (z:=34209) (w:=51590) s162_163 s163_165
private theorem s160_165 : Sum (candidate 19) 30721 960 128916 := join (a:=30721) (n:=384) (m:=576) (z:=43117) (w:=85799) s160_162 s162_165
private theorem s165_166 : Sum (candidate 19) 31681 192 35406 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 19) 31873 192 36154 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 19) 32065 192 17370 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 19) 31873 384 53524 := join (a:=31873) (n:=192) (m:=192) (z:=36154) (w:=17370) s166_167 s167_168
private theorem s165_168 : Sum (candidate 19) 31681 576 88930 := join (a:=31681) (n:=192) (m:=384) (z:=35406) (w:=53524) s165_166 s166_168
private theorem s168_169 : Sum (candidate 19) 32257 192 33351 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 19) 32449 192 36651 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 19) 32641 128 18487 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 19) 32449 320 55138 := join (a:=32449) (n:=192) (m:=128) (z:=36651) (w:=18487) s169_170 s170_171
private theorem s168_171 : Sum (candidate 19) 32257 512 88489 := join (a:=32257) (n:=192) (m:=320) (z:=33351) (w:=55138) s168_169 s169_171
private theorem s165_171 : Sum (candidate 19) 31681 1088 177419 := join (a:=31681) (n:=576) (m:=512) (z:=88930) (w:=88489) s165_168 s168_171
private theorem s160_171 : Sum (candidate 19) 30721 2048 306335 := join (a:=30721) (n:=960) (m:=1088) (z:=128916) (w:=177419) s160_165 s165_171
private theorem s149_171 : Sum (candidate 19) 28609 4160 1045430 := join (a:=28609) (n:=2112) (m:=2048) (z:=739095) (w:=306335) s149_160 s160_171
private theorem s128_171 : Sum (candidate 19) 24577 8192 345408 := join (a:=24577) (n:=4032) (m:=4160) (z:=(-700022)) (w:=1045430) s128_149 s149_171
private theorem s85_171 : Sum (candidate 19) 16321 16448 713667 := join (a:=16321) (n:=8256) (m:=8192) (z:=368259) (w:=345408) s85_128 s128_171
private theorem s0_171 : Sum (candidate 19) 1 32768 430836 := join (a:=1) (n:=16320) (m:=16448) (z:=(-282831)) (w:=713667) s0_85 s85_171
public theorem bound : Sum (candidate 19) 1 32768 430836 := s0_171
end ButheNumeric.Rect.RectHead19Part00
