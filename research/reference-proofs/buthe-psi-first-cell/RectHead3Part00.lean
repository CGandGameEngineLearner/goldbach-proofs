module
public import RectOps
namespace ButheNumeric.Rect.RectHead3Part00
private theorem s0_1 : Sum (candidate 3) 1 192 34946 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 3) 193 192 7275 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 3) 1 384 42221 := join (a:=1) (n:=192) (m:=192) (z:=34946) (w:=7275) s0_1 s1_2
private theorem s2_3 : Sum (candidate 3) 385 192 (-223575) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 3) 577 192 110319 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 3) 769 192 169005 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 3) 577 384 279324 := join (a:=577) (n:=192) (m:=192) (z:=110319) (w:=169005) s3_4 s4_5
private theorem s2_5 : Sum (candidate 3) 385 576 55749 := join (a:=385) (n:=192) (m:=384) (z:=(-223575)) (w:=279324) s2_3 s3_5
private theorem s0_5 : Sum (candidate 3) 1 960 97970 := join (a:=1) (n:=384) (m:=576) (z:=42221) (w:=55749) s0_2 s2_5
private theorem s5_6 : Sum (candidate 3) 961 192 (-28864) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 3) 1153 192 (-285605) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 3) 961 384 (-314469) := join (a:=961) (n:=192) (m:=192) (z:=(-28864)) (w:=(-285605)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 3) 1345 192 379558 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 3) 1537 192 165148 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 3) 1729 192 (-682258) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 3) 1537 384 (-517110) := join (a:=1537) (n:=192) (m:=192) (z:=165148) (w:=(-682258)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 3) 1345 576 (-137552) := join (a:=1345) (n:=192) (m:=384) (z:=379558) (w:=(-517110)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 3) 961 960 (-452021) := join (a:=961) (n:=384) (m:=576) (z:=(-314469)) (w:=(-137552)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 3) 1 1920 (-354051) := join (a:=1) (n:=960) (m:=960) (z:=97970) (w:=(-452021)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 3) 1921 192 122563 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 3) 2113 192 259873 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 3) 1921 384 382436 := join (a:=1921) (n:=192) (m:=192) (z:=122563) (w:=259873) s10_11 s11_12
private theorem s12_13 : Sum (candidate 3) 2305 192 288336 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 3) 2497 192 (-198712) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 3) 2689 192 78662 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 3) 2497 384 (-120050) := join (a:=2497) (n:=192) (m:=192) (z:=(-198712)) (w:=78662) s13_14 s14_15
private theorem s12_15 : Sum (candidate 3) 2305 576 168286 := join (a:=2305) (n:=192) (m:=384) (z:=288336) (w:=(-120050)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 3) 1921 960 550722 := join (a:=1921) (n:=384) (m:=576) (z:=382436) (w:=168286) s10_12 s12_15
private theorem s15_16 : Sum (candidate 3) 2881 192 (-534340) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 3) 3073 192 (-195906) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 3) 3265 192 262079 := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 3) 3073 384 66173 := join (a:=3073) (n:=192) (m:=192) (z:=(-195906)) (w:=262079) s16_17 s17_18
private theorem s15_18 : Sum (candidate 3) 2881 576 (-468167) := join (a:=2881) (n:=192) (m:=384) (z:=(-534340)) (w:=66173) s15_16 s16_18
private theorem s18_19 : Sum (candidate 3) 3457 192 423631 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 3) 3649 192 193696 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 3) 3841 192 52717 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 3) 3649 384 246413 := join (a:=3649) (n:=192) (m:=192) (z:=193696) (w:=52717) s19_20 s20_21
private theorem s18_21 : Sum (candidate 3) 3457 576 670044 := join (a:=3457) (n:=192) (m:=384) (z:=423631) (w:=246413) s18_19 s19_21
private theorem s15_21 : Sum (candidate 3) 2881 1152 201877 := join (a:=2881) (n:=576) (m:=576) (z:=(-468167)) (w:=670044) s15_18 s18_21
private theorem s10_21 : Sum (candidate 3) 1921 2112 752599 := join (a:=1921) (n:=960) (m:=1152) (z:=550722) (w:=201877) s10_15 s15_21
private theorem s0_21 : Sum (candidate 3) 1 4032 398548 := join (a:=1) (n:=1920) (m:=2112) (z:=(-354051)) (w:=752599) s0_10 s10_21
private theorem s21_22 : Sum (candidate 3) 4033 192 89279 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 3) 4225 192 (-310249) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 3) 4033 384 (-220970) := join (a:=4033) (n:=192) (m:=192) (z:=89279) (w:=(-310249)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 3) 4417 192 (-434175) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 3) 4609 192 (-387443) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 3) 4801 192 (-60021) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 3) 4609 384 (-447464) := join (a:=4609) (n:=192) (m:=192) (z:=(-387443)) (w:=(-60021)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 3) 4417 576 (-881639) := join (a:=4417) (n:=192) (m:=384) (z:=(-434175)) (w:=(-447464)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 3) 4033 960 (-1102609) := join (a:=4033) (n:=384) (m:=576) (z:=(-220970)) (w:=(-881639)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 3) 4993 192 293309 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 3) 5185 192 287666 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 3) 4993 384 580975 := join (a:=4993) (n:=192) (m:=192) (z:=293309) (w:=287666) s26_27 s27_28
private theorem s28_29 : Sum (candidate 3) 5377 192 350692 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 3) 5569 192 57284 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 3) 5761 192 47330 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 3) 5569 384 104614 := join (a:=5569) (n:=192) (m:=192) (z:=57284) (w:=47330) s29_30 s30_31
private theorem s28_31 : Sum (candidate 3) 5377 576 455306 := join (a:=5377) (n:=192) (m:=384) (z:=350692) (w:=104614) s28_29 s29_31
private theorem s26_31 : Sum (candidate 3) 4993 960 1036281 := join (a:=4993) (n:=384) (m:=576) (z:=580975) (w:=455306) s26_28 s28_31
private theorem s21_31 : Sum (candidate 3) 4033 1920 (-66328) := join (a:=4033) (n:=960) (m:=960) (z:=(-1102609)) (w:=1036281) s21_26 s26_31
private theorem s31_32 : Sum (candidate 3) 5953 192 160877 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 3) 6145 192 (-34484) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 3) 5953 384 126393 := join (a:=5953) (n:=192) (m:=192) (z:=160877) (w:=(-34484)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 3) 6337 192 (-184004) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 3) 6529 192 (-148385) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 3) 6721 192 (-8939) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 3) 6529 384 (-157324) := join (a:=6529) (n:=192) (m:=192) (z:=(-148385)) (w:=(-8939)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 3) 6337 576 (-341328) := join (a:=6337) (n:=192) (m:=384) (z:=(-184004)) (w:=(-157324)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 3) 5953 960 (-214935) := join (a:=5953) (n:=384) (m:=576) (z:=126393) (w:=(-341328)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 3) 6913 192 (-199266) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 3) 7105 192 (-221289) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 3) 7297 192 (-118989) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 3) 7105 384 (-340278) := join (a:=7105) (n:=192) (m:=192) (z:=(-221289)) (w:=(-118989)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 3) 6913 576 (-539544) := join (a:=6913) (n:=192) (m:=384) (z:=(-199266)) (w:=(-340278)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 3) 7489 192 121958 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 3) 7681 192 (-70637) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 3) 7873 192 (-63214) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 3) 7681 384 (-133851) := join (a:=7681) (n:=192) (m:=192) (z:=(-70637)) (w:=(-63214)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 3) 7489 576 (-11893) := join (a:=7489) (n:=192) (m:=384) (z:=121958) (w:=(-133851)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 3) 6913 1152 (-551437) := join (a:=6913) (n:=576) (m:=576) (z:=(-539544)) (w:=(-11893)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 3) 5953 2112 (-766372) := join (a:=5953) (n:=960) (m:=1152) (z:=(-214935)) (w:=(-551437)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 3) 4033 4032 (-832700) := join (a:=4033) (n:=1920) (m:=2112) (z:=(-66328)) (w:=(-766372)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 3) 1 8064 (-434152) := join (a:=1) (n:=4032) (m:=4032) (z:=398548) (w:=(-832700)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 3) 8065 192 (-191378) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 3) 8257 192 (-100943) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 3) 8065 384 (-292321) := join (a:=8065) (n:=192) (m:=192) (z:=(-191378)) (w:=(-100943)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 3) 8449 192 113376 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 3) 8641 192 311909 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 3) 8833 192 378410 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 3) 8641 384 690319 := join (a:=8641) (n:=192) (m:=192) (z:=311909) (w:=378410) s45_46 s46_47
private theorem s44_47 : Sum (candidate 3) 8449 576 803695 := join (a:=8449) (n:=192) (m:=384) (z:=113376) (w:=690319) s44_45 s45_47
private theorem s42_47 : Sum (candidate 3) 8065 960 511374 := join (a:=8065) (n:=384) (m:=576) (z:=(-292321)) (w:=803695) s42_44 s44_47
private theorem s47_48 : Sum (candidate 3) 9025 192 355258 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 3) 9217 192 381741 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 3) 9025 384 736999 := join (a:=9025) (n:=192) (m:=192) (z:=355258) (w:=381741) s47_48 s48_49
private theorem s49_50 : Sum (candidate 3) 9409 192 370564 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 3) 9601 192 47138 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 3) 9793 192 (-202825) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 3) 9601 384 (-155687) := join (a:=9601) (n:=192) (m:=192) (z:=47138) (w:=(-202825)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 3) 9409 576 214877 := join (a:=9409) (n:=192) (m:=384) (z:=370564) (w:=(-155687)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 3) 9025 960 951876 := join (a:=9025) (n:=384) (m:=576) (z:=736999) (w:=214877) s47_49 s49_52
private theorem s42_52 : Sum (candidate 3) 8065 1920 1463250 := join (a:=8065) (n:=960) (m:=960) (z:=511374) (w:=951876) s42_47 s47_52
private theorem s52_53 : Sum (candidate 3) 9985 192 (-258047) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 3) 10177 192 (-282338) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 3) 9985 384 (-540385) := join (a:=9985) (n:=192) (m:=192) (z:=(-258047)) (w:=(-282338)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 3) 10369 192 (-219783) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 3) 10561 192 (-261812) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 3) 10753 192 (-409903) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 3) 10561 384 (-671715) := join (a:=10561) (n:=192) (m:=192) (z:=(-261812)) (w:=(-409903)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 3) 10369 576 (-891498) := join (a:=10369) (n:=192) (m:=384) (z:=(-219783)) (w:=(-671715)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 3) 9985 960 (-1431883) := join (a:=9985) (n:=384) (m:=576) (z:=(-540385)) (w:=(-891498)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 3) 10945 192 (-290481) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 3) 11137 192 (-34571) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 3) 11329 192 (-16263) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 3) 11137 384 (-50834) := join (a:=11137) (n:=192) (m:=192) (z:=(-34571)) (w:=(-16263)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 3) 10945 576 (-341315) := join (a:=10945) (n:=192) (m:=384) (z:=(-290481)) (w:=(-50834)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 3) 11521 192 (-58972) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 3) 11713 192 (-60870) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 3) 11905 192 44302 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 3) 11713 384 (-16568) := join (a:=11713) (n:=192) (m:=192) (z:=(-60870)) (w:=44302) s61_62 s62_63
private theorem s60_63 : Sum (candidate 3) 11521 576 (-75540) := join (a:=11521) (n:=192) (m:=384) (z:=(-58972)) (w:=(-16568)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 3) 10945 1152 (-416855) := join (a:=10945) (n:=576) (m:=576) (z:=(-341315)) (w:=(-75540)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 3) 9985 2112 (-1848738) := join (a:=9985) (n:=960) (m:=1152) (z:=(-1431883)) (w:=(-416855)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 3) 8065 4032 (-385488) := join (a:=8065) (n:=1920) (m:=2112) (z:=1463250) (w:=(-1848738)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 3) 12097 192 19128 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 3) 12289 192 56391 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 3) 12097 384 75519 := join (a:=12097) (n:=192) (m:=192) (z:=19128) (w:=56391) s63_64 s64_65
private theorem s65_66 : Sum (candidate 3) 12481 192 141465 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 3) 12673 192 201417 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 3) 12865 192 221002 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 3) 12673 384 422419 := join (a:=12673) (n:=192) (m:=192) (z:=201417) (w:=221002) s66_67 s67_68
private theorem s65_68 : Sum (candidate 3) 12481 576 563884 := join (a:=12481) (n:=192) (m:=384) (z:=141465) (w:=422419) s65_66 s66_68
private theorem s63_68 : Sum (candidate 3) 12097 960 639403 := join (a:=12097) (n:=384) (m:=576) (z:=75519) (w:=563884) s63_65 s65_68
private theorem s68_69 : Sum (candidate 3) 13057 192 183295 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 3) 13249 192 103176 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 3) 13441 192 47437 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 3) 13249 384 150613 := join (a:=13249) (n:=192) (m:=192) (z:=103176) (w:=47437) s69_70 s70_71
private theorem s68_71 : Sum (candidate 3) 13057 576 333908 := join (a:=13057) (n:=192) (m:=384) (z:=183295) (w:=150613) s68_69 s69_71
private theorem s71_72 : Sum (candidate 3) 13633 192 67302 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 3) 13825 192 133478 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 3) 14017 192 78541 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 3) 13825 384 212019 := join (a:=13825) (n:=192) (m:=192) (z:=133478) (w:=78541) s72_73 s73_74
private theorem s71_74 : Sum (candidate 3) 13633 576 279321 := join (a:=13633) (n:=192) (m:=384) (z:=67302) (w:=212019) s71_72 s72_74
private theorem s68_74 : Sum (candidate 3) 13057 1152 613229 := join (a:=13057) (n:=576) (m:=576) (z:=333908) (w:=279321) s68_71 s71_74
private theorem s63_74 : Sum (candidate 3) 12097 2112 1252632 := join (a:=12097) (n:=960) (m:=1152) (z:=639403) (w:=613229) s63_68 s68_74
private theorem s74_75 : Sum (candidate 3) 14209 192 48854 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 3) 14401 192 28835 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 3) 14209 384 77689 := join (a:=14209) (n:=192) (m:=192) (z:=48854) (w:=28835) s74_75 s75_76
private theorem s76_77 : Sum (candidate 3) 14593 192 50571 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 3) 14785 192 115567 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 3) 14977 192 645 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 3) 14785 384 116212 := join (a:=14785) (n:=192) (m:=192) (z:=115567) (w:=645) s77_78 s78_79
private theorem s76_79 : Sum (candidate 3) 14593 576 166783 := join (a:=14593) (n:=192) (m:=384) (z:=50571) (w:=116212) s76_77 s77_79
private theorem s74_79 : Sum (candidate 3) 14209 960 244472 := join (a:=14209) (n:=384) (m:=576) (z:=77689) (w:=166783) s74_76 s76_79
private theorem s79_80 : Sum (candidate 3) 15169 192 (-30202) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 3) 15361 192 21026 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 3) 15553 192 61974 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 3) 15361 384 83000 := join (a:=15361) (n:=192) (m:=192) (z:=21026) (w:=61974) s80_81 s81_82
private theorem s79_82 : Sum (candidate 3) 15169 576 52798 := join (a:=15169) (n:=192) (m:=384) (z:=(-30202)) (w:=83000) s79_80 s80_82
private theorem s82_83 : Sum (candidate 3) 15745 192 (-37576) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 3) 15937 192 (-122658) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 3) 16129 192 (-128329) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 3) 15937 384 (-250987) := join (a:=15937) (n:=192) (m:=192) (z:=(-122658)) (w:=(-128329)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 3) 15745 576 (-288563) := join (a:=15745) (n:=192) (m:=384) (z:=(-37576)) (w:=(-250987)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 3) 15169 1152 (-235765) := join (a:=15169) (n:=576) (m:=576) (z:=52798) (w:=(-288563)) s79_82 s82_85
private theorem s74_85 : Sum (candidate 3) 14209 2112 8707 := join (a:=14209) (n:=960) (m:=1152) (z:=244472) (w:=(-235765)) s74_79 s79_85
private theorem s63_85 : Sum (candidate 3) 12097 4224 1261339 := join (a:=12097) (n:=2112) (m:=2112) (z:=1252632) (w:=8707) s63_74 s74_85
private theorem s42_85 : Sum (candidate 3) 8065 8256 875851 := join (a:=8065) (n:=4032) (m:=4224) (z:=(-385488)) (w:=1261339) s42_63 s63_85
private theorem s0_85 : Sum (candidate 3) 1 16320 441699 := join (a:=1) (n:=8064) (m:=8256) (z:=(-434152)) (w:=875851) s0_42 s42_85
private theorem s85_86 : Sum (candidate 3) 16321 192 (-147907) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 3) 16513 192 (-193314) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 3) 16321 384 (-341221) := join (a:=16321) (n:=192) (m:=192) (z:=(-147907)) (w:=(-193314)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 3) 16705 192 (-105833) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 3) 16897 192 (-111606) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 3) 17089 192 (-128697) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 3) 16897 384 (-240303) := join (a:=16897) (n:=192) (m:=192) (z:=(-111606)) (w:=(-128697)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 3) 16705 576 (-346136) := join (a:=16705) (n:=192) (m:=384) (z:=(-105833)) (w:=(-240303)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 3) 16321 960 (-687357) := join (a:=16321) (n:=384) (m:=576) (z:=(-341221)) (w:=(-346136)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 3) 17281 192 (-80113) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 3) 17473 192 (-59339) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 3) 17281 384 (-139452) := join (a:=17281) (n:=192) (m:=192) (z:=(-80113)) (w:=(-59339)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 3) 17665 192 (-54881) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 3) 17857 192 (-29847) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 3) 18049 192 (-100580) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 3) 17857 384 (-130427) := join (a:=17857) (n:=192) (m:=192) (z:=(-29847)) (w:=(-100580)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 3) 17665 576 (-185308) := join (a:=17665) (n:=192) (m:=384) (z:=(-54881)) (w:=(-130427)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 3) 17281 960 (-324760) := join (a:=17281) (n:=384) (m:=576) (z:=(-139452)) (w:=(-185308)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 3) 16321 1920 (-1012117) := join (a:=16321) (n:=960) (m:=960) (z:=(-687357)) (w:=(-324760)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 3) 18241 192 (-78658) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 3) 18433 192 (-100991) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 3) 18241 384 (-179649) := join (a:=18241) (n:=192) (m:=192) (z:=(-78658)) (w:=(-100991)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 3) 18625 192 (-93410) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 3) 18817 192 (-108065) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 3) 19009 192 (-60587) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 3) 18817 384 (-168652) := join (a:=18817) (n:=192) (m:=192) (z:=(-108065)) (w:=(-60587)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 3) 18625 576 (-262062) := join (a:=18625) (n:=192) (m:=384) (z:=(-93410)) (w:=(-168652)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 3) 18241 960 (-441711) := join (a:=18241) (n:=384) (m:=576) (z:=(-179649)) (w:=(-262062)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 3) 19201 192 20084 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 3) 19393 192 (-57367) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 3) 19585 192 (-37047) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 3) 19393 384 (-94414) := join (a:=19393) (n:=192) (m:=192) (z:=(-57367)) (w:=(-37047)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 3) 19201 576 (-74330) := join (a:=19201) (n:=192) (m:=384) (z:=20084) (w:=(-94414)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 3) 19777 192 54483 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 3) 19969 192 116038 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 3) 20161 192 167089 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 3) 19969 384 283127 := join (a:=19969) (n:=192) (m:=192) (z:=116038) (w:=167089) s104_105 s105_106
private theorem s103_106 : Sum (candidate 3) 19777 576 337610 := join (a:=19777) (n:=192) (m:=384) (z:=54483) (w:=283127) s103_104 s104_106
private theorem s100_106 : Sum (candidate 3) 19201 1152 263280 := join (a:=19201) (n:=576) (m:=576) (z:=(-74330)) (w:=337610) s100_103 s103_106
private theorem s95_106 : Sum (candidate 3) 18241 2112 (-178431) := join (a:=18241) (n:=960) (m:=1152) (z:=(-441711)) (w:=263280) s95_100 s100_106
private theorem s85_106 : Sum (candidate 3) 16321 4032 (-1190548) := join (a:=16321) (n:=1920) (m:=2112) (z:=(-1012117)) (w:=(-178431)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 3) 20353 192 114076 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 3) 20545 192 157834 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 3) 20353 384 271910 := join (a:=20353) (n:=192) (m:=192) (z:=114076) (w:=157834) s106_107 s107_108
private theorem s108_109 : Sum (candidate 3) 20737 192 142670 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 3) 20929 192 145649 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 3) 21121 192 108984 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 3) 20929 384 254633 := join (a:=20929) (n:=192) (m:=192) (z:=145649) (w:=108984) s109_110 s110_111
private theorem s108_111 : Sum (candidate 3) 20737 576 397303 := join (a:=20737) (n:=192) (m:=384) (z:=142670) (w:=254633) s108_109 s109_111
private theorem s106_111 : Sum (candidate 3) 20353 960 669213 := join (a:=20353) (n:=384) (m:=576) (z:=271910) (w:=397303) s106_108 s108_111
private theorem s111_112 : Sum (candidate 3) 21313 192 73497 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 3) 21505 192 160407 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 3) 21697 192 104495 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 3) 21505 384 264902 := join (a:=21505) (n:=192) (m:=192) (z:=160407) (w:=104495) s112_113 s113_114
private theorem s111_114 : Sum (candidate 3) 21313 576 338399 := join (a:=21313) (n:=192) (m:=384) (z:=73497) (w:=264902) s111_112 s112_114
private theorem s114_115 : Sum (candidate 3) 21889 192 114062 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 3) 22081 192 109486 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 3) 22273 192 106462 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 3) 22081 384 215948 := join (a:=22081) (n:=192) (m:=192) (z:=109486) (w:=106462) s115_116 s116_117
private theorem s114_117 : Sum (candidate 3) 21889 576 330010 := join (a:=21889) (n:=192) (m:=384) (z:=114062) (w:=215948) s114_115 s115_117
private theorem s111_117 : Sum (candidate 3) 21313 1152 668409 := join (a:=21313) (n:=576) (m:=576) (z:=338399) (w:=330010) s111_114 s114_117
private theorem s106_117 : Sum (candidate 3) 20353 2112 1337622 := join (a:=20353) (n:=960) (m:=1152) (z:=669213) (w:=668409) s106_111 s111_117
private theorem s117_118 : Sum (candidate 3) 22465 192 104132 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 3) 22657 192 88407 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 3) 22465 384 192539 := join (a:=22465) (n:=192) (m:=192) (z:=104132) (w:=88407) s117_118 s118_119
private theorem s119_120 : Sum (candidate 3) 22849 192 68938 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 3) 23041 192 49029 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 3) 23233 192 129255 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 3) 23041 384 178284 := join (a:=23041) (n:=192) (m:=192) (z:=49029) (w:=129255) s120_121 s121_122
private theorem s119_122 : Sum (candidate 3) 22849 576 247222 := join (a:=22849) (n:=192) (m:=384) (z:=68938) (w:=178284) s119_120 s120_122
private theorem s117_122 : Sum (candidate 3) 22465 960 439761 := join (a:=22465) (n:=384) (m:=576) (z:=192539) (w:=247222) s117_119 s119_122
private theorem s122_123 : Sum (candidate 3) 23425 192 142215 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 3) 23617 192 82498 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 3) 23809 192 3829 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 3) 23617 384 86327 := join (a:=23617) (n:=192) (m:=192) (z:=82498) (w:=3829) s123_124 s124_125
private theorem s122_125 : Sum (candidate 3) 23425 576 228542 := join (a:=23425) (n:=192) (m:=384) (z:=142215) (w:=86327) s122_123 s123_125
private theorem s125_126 : Sum (candidate 3) 24001 192 (-4250) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 3) 24193 192 (-13376) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 3) 24385 192 (-8778) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 3) 24193 384 (-22154) := join (a:=24193) (n:=192) (m:=192) (z:=(-13376)) (w:=(-8778)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 3) 24001 576 (-26404) := join (a:=24001) (n:=192) (m:=384) (z:=(-4250)) (w:=(-22154)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 3) 23425 1152 202138 := join (a:=23425) (n:=576) (m:=576) (z:=228542) (w:=(-26404)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 3) 22465 2112 641899 := join (a:=22465) (n:=960) (m:=1152) (z:=439761) (w:=202138) s117_122 s122_128
private theorem s106_128 : Sum (candidate 3) 20353 4224 1979521 := join (a:=20353) (n:=2112) (m:=2112) (z:=1337622) (w:=641899) s106_117 s117_128
private theorem s85_128 : Sum (candidate 3) 16321 8256 788973 := join (a:=16321) (n:=4032) (m:=4224) (z:=(-1190548)) (w:=1979521) s85_106 s106_128
private theorem s128_129 : Sum (candidate 3) 24577 192 32376 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 3) 24769 192 (-45249) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 3) 24577 384 (-12873) := join (a:=24577) (n:=192) (m:=192) (z:=32376) (w:=(-45249)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 3) 24961 192 (-61624) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 3) 25153 192 (-105037) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 3) 25345 192 (-139049) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 3) 25153 384 (-244086) := join (a:=25153) (n:=192) (m:=192) (z:=(-105037)) (w:=(-139049)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 3) 24961 576 (-305710) := join (a:=24961) (n:=192) (m:=384) (z:=(-61624)) (w:=(-244086)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 3) 24577 960 (-318583) := join (a:=24577) (n:=384) (m:=576) (z:=(-12873)) (w:=(-305710)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 3) 25537 192 (-193047) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 3) 25729 192 (-242674) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 3) 25537 384 (-435721) := join (a:=25537) (n:=192) (m:=192) (z:=(-193047)) (w:=(-242674)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 3) 25921 192 (-216315) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 3) 26113 192 (-175883) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 3) 26305 192 (-126464) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 3) 26113 384 (-302347) := join (a:=26113) (n:=192) (m:=192) (z:=(-175883)) (w:=(-126464)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 3) 25921 576 (-518662) := join (a:=25921) (n:=192) (m:=384) (z:=(-216315)) (w:=(-302347)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 3) 25537 960 (-954383) := join (a:=25537) (n:=384) (m:=576) (z:=(-435721)) (w:=(-518662)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 3) 24577 1920 (-1272966) := join (a:=24577) (n:=960) (m:=960) (z:=(-318583)) (w:=(-954383)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 3) 26497 192 (-169537) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 3) 26689 192 (-201797) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 3) 26497 384 (-371334) := join (a:=26497) (n:=192) (m:=192) (z:=(-169537)) (w:=(-201797)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 3) 26881 192 (-152933) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 3) 27073 192 (-95699) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 3) 27265 192 (-123745) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 3) 27073 384 (-219444) := join (a:=27073) (n:=192) (m:=192) (z:=(-95699)) (w:=(-123745)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 3) 26881 576 (-372377) := join (a:=26881) (n:=192) (m:=384) (z:=(-152933)) (w:=(-219444)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 3) 26497 960 (-743711) := join (a:=26497) (n:=384) (m:=576) (z:=(-371334)) (w:=(-372377)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 3) 27457 192 (-108803) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 3) 27649 192 (-107507) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 3) 27841 192 (-87914) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 3) 27649 384 (-195421) := join (a:=27649) (n:=192) (m:=192) (z:=(-107507)) (w:=(-87914)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 3) 27457 576 (-304224) := join (a:=27457) (n:=192) (m:=384) (z:=(-108803)) (w:=(-195421)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 3) 28033 192 (-73841) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 3) 28225 192 (-119818) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 3) 28417 192 (-120078) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 3) 28225 384 (-239896) := join (a:=28225) (n:=192) (m:=192) (z:=(-119818)) (w:=(-120078)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 3) 28033 576 (-313737) := join (a:=28033) (n:=192) (m:=384) (z:=(-73841)) (w:=(-239896)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 3) 27457 1152 (-617961) := join (a:=27457) (n:=576) (m:=576) (z:=(-304224)) (w:=(-313737)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 3) 26497 2112 (-1361672) := join (a:=26497) (n:=960) (m:=1152) (z:=(-743711)) (w:=(-617961)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 3) 24577 4032 (-2634638) := join (a:=24577) (n:=1920) (m:=2112) (z:=(-1272966)) (w:=(-1361672)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 3) 28609 192 (-103694) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 3) 28801 192 (-40207) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 3) 28609 384 (-143901) := join (a:=28609) (n:=192) (m:=192) (z:=(-103694)) (w:=(-40207)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 3) 28993 192 5710 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 3) 29185 192 (-19057) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 3) 29377 192 (-29333) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 3) 29185 384 (-48390) := join (a:=29185) (n:=192) (m:=192) (z:=(-19057)) (w:=(-29333)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 3) 28993 576 (-42680) := join (a:=28993) (n:=192) (m:=384) (z:=5710) (w:=(-48390)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 3) 28609 960 (-186581) := join (a:=28609) (n:=384) (m:=576) (z:=(-143901)) (w:=(-42680)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 3) 29569 192 (-5987) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 3) 29761 192 (-19625) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 3) 29953 192 (-3648) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 3) 29761 384 (-23273) := join (a:=29761) (n:=192) (m:=192) (z:=(-19625)) (w:=(-3648)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 3) 29569 576 (-29260) := join (a:=29569) (n:=192) (m:=384) (z:=(-5987)) (w:=(-23273)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 3) 30145 192 39690 := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 3) 30337 192 46607 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 3) 30529 192 84396 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 3) 30337 384 131003 := join (a:=30337) (n:=192) (m:=192) (z:=46607) (w:=84396) s158_159 s159_160
private theorem s157_160 : Sum (candidate 3) 30145 576 170693 := join (a:=30145) (n:=192) (m:=384) (z:=39690) (w:=131003) s157_158 s158_160
private theorem s154_160 : Sum (candidate 3) 29569 1152 141433 := join (a:=29569) (n:=576) (m:=576) (z:=(-29260)) (w:=170693) s154_157 s157_160
private theorem s149_160 : Sum (candidate 3) 28609 2112 (-45148) := join (a:=28609) (n:=960) (m:=1152) (z:=(-186581)) (w:=141433) s149_154 s154_160
private theorem s160_161 : Sum (candidate 3) 30721 192 89493 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 3) 30913 192 73096 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 3) 30721 384 162589 := join (a:=30721) (n:=192) (m:=192) (z:=89493) (w:=73096) s160_161 s161_162
private theorem s162_163 : Sum (candidate 3) 31105 192 85995 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 3) 31297 192 131098 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 3) 31489 192 146580 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 3) 31297 384 277678 := join (a:=31297) (n:=192) (m:=192) (z:=131098) (w:=146580) s163_164 s164_165
private theorem s162_165 : Sum (candidate 3) 31105 576 363673 := join (a:=31105) (n:=192) (m:=384) (z:=85995) (w:=277678) s162_163 s163_165
private theorem s160_165 : Sum (candidate 3) 30721 960 526262 := join (a:=30721) (n:=384) (m:=576) (z:=162589) (w:=363673) s160_162 s162_165
private theorem s165_166 : Sum (candidate 3) 31681 192 166047 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 3) 31873 192 190882 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 3) 32065 192 207660 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 3) 31873 384 398542 := join (a:=31873) (n:=192) (m:=192) (z:=190882) (w:=207660) s166_167 s167_168
private theorem s165_168 : Sum (candidate 3) 31681 576 564589 := join (a:=31681) (n:=192) (m:=384) (z:=166047) (w:=398542) s165_166 s166_168
private theorem s168_169 : Sum (candidate 3) 32257 192 203795 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 3) 32449 192 205131 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 3) 32641 128 143611 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 3) 32449 320 348742 := join (a:=32449) (n:=192) (m:=128) (z:=205131) (w:=143611) s169_170 s170_171
private theorem s168_171 : Sum (candidate 3) 32257 512 552537 := join (a:=32257) (n:=192) (m:=320) (z:=203795) (w:=348742) s168_169 s169_171
private theorem s165_171 : Sum (candidate 3) 31681 1088 1117126 := join (a:=31681) (n:=576) (m:=512) (z:=564589) (w:=552537) s165_168 s168_171
private theorem s160_171 : Sum (candidate 3) 30721 2048 1643388 := join (a:=30721) (n:=960) (m:=1088) (z:=526262) (w:=1117126) s160_165 s165_171
private theorem s149_171 : Sum (candidate 3) 28609 4160 1598240 := join (a:=28609) (n:=2112) (m:=2048) (z:=(-45148)) (w:=1643388) s149_160 s160_171
private theorem s128_171 : Sum (candidate 3) 24577 8192 (-1036398) := join (a:=24577) (n:=4032) (m:=4160) (z:=(-2634638)) (w:=1598240) s128_149 s149_171
private theorem s85_171 : Sum (candidate 3) 16321 16448 (-247425) := join (a:=16321) (n:=8256) (m:=8192) (z:=788973) (w:=(-1036398)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 3) 1 32768 194274 := join (a:=1) (n:=16320) (m:=16448) (z:=441699) (w:=(-247425)) s0_85 s85_171
public theorem bound : Sum (candidate 3) 1 32768 194274 := s0_171
end ButheNumeric.Rect.RectHead3Part00
