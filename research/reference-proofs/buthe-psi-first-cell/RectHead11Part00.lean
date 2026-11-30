module
public import RectOps
namespace ButheNumeric.Rect.RectHead11Part00
private theorem s0_1 : Sum (candidate 11) 1 192 38394 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 11) 193 192 (-126846) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 11) 1 384 (-88452) := join (a:=1) (n:=192) (m:=192) (z:=38394) (w:=(-126846)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 11) 385 192 24791 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 11) 577 192 129600 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 11) 769 192 (-114036) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 11) 577 384 15564 := join (a:=577) (n:=192) (m:=192) (z:=129600) (w:=(-114036)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 11) 385 576 40355 := join (a:=385) (n:=192) (m:=384) (z:=24791) (w:=15564) s2_3 s3_5
private theorem s0_5 : Sum (candidate 11) 1 960 (-48097) := join (a:=1) (n:=384) (m:=576) (z:=(-88452)) (w:=40355) s0_2 s2_5
private theorem s5_6 : Sum (candidate 11) 961 192 180686 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 11) 1153 192 (-328429) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 11) 961 384 (-147743) := join (a:=961) (n:=192) (m:=192) (z:=180686) (w:=(-328429)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 11) 1345 192 262961 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 11) 1537 192 57477 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 11) 1729 192 (-131750) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 11) 1537 384 (-74273) := join (a:=1537) (n:=192) (m:=192) (z:=57477) (w:=(-131750)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 11) 1345 576 188688 := join (a:=1345) (n:=192) (m:=384) (z:=262961) (w:=(-74273)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 11) 961 960 40945 := join (a:=961) (n:=384) (m:=576) (z:=(-147743)) (w:=188688) s5_7 s7_10
private theorem s0_10 : Sum (candidate 11) 1 1920 (-7152) := join (a:=1) (n:=960) (m:=960) (z:=(-48097)) (w:=40945) s0_5 s5_10
private theorem s10_11 : Sum (candidate 11) 1921 192 (-70539) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 11) 2113 192 (-120013) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 11) 1921 384 (-190552) := join (a:=1921) (n:=192) (m:=192) (z:=(-70539)) (w:=(-120013)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 11) 2305 192 289000 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 11) 2497 192 230794 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 11) 2689 192 (-248140) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 11) 2497 384 (-17346) := join (a:=2497) (n:=192) (m:=192) (z:=230794) (w:=(-248140)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 11) 2305 576 271654 := join (a:=2305) (n:=192) (m:=384) (z:=289000) (w:=(-17346)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 11) 1921 960 81102 := join (a:=1921) (n:=384) (m:=576) (z:=(-190552)) (w:=271654) s10_12 s12_15
private theorem s15_16 : Sum (candidate 11) 2881 192 (-268492) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 11) 3073 192 (-36393) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 11) 3265 192 68141 := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 11) 3073 384 31748 := join (a:=3073) (n:=192) (m:=192) (z:=(-36393)) (w:=68141) s16_17 s17_18
private theorem s15_18 : Sum (candidate 11) 2881 576 (-236744) := join (a:=2881) (n:=192) (m:=384) (z:=(-268492)) (w:=31748) s15_16 s16_18
private theorem s18_19 : Sum (candidate 11) 3457 192 184203 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 11) 3649 192 86078 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 11) 3841 192 46871 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 11) 3649 384 132949 := join (a:=3649) (n:=192) (m:=192) (z:=86078) (w:=46871) s19_20 s20_21
private theorem s18_21 : Sum (candidate 11) 3457 576 317152 := join (a:=3457) (n:=192) (m:=384) (z:=184203) (w:=132949) s18_19 s19_21
private theorem s15_21 : Sum (candidate 11) 2881 1152 80408 := join (a:=2881) (n:=576) (m:=576) (z:=(-236744)) (w:=317152) s15_18 s18_21
private theorem s10_21 : Sum (candidate 11) 1921 2112 161510 := join (a:=1921) (n:=960) (m:=1152) (z:=81102) (w:=80408) s10_15 s15_21
private theorem s0_21 : Sum (candidate 11) 1 4032 154358 := join (a:=1) (n:=1920) (m:=2112) (z:=(-7152)) (w:=161510) s0_10 s10_21
private theorem s21_22 : Sum (candidate 11) 4033 192 25621 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 11) 4225 192 (-35903) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 11) 4033 384 (-10282) := join (a:=4033) (n:=192) (m:=192) (z:=25621) (w:=(-35903)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 11) 4417 192 (-145358) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 11) 4609 192 (-97760) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 11) 4801 192 (-64213) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 11) 4609 384 (-161973) := join (a:=4609) (n:=192) (m:=192) (z:=(-97760)) (w:=(-64213)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 11) 4417 576 (-307331) := join (a:=4417) (n:=192) (m:=384) (z:=(-145358)) (w:=(-161973)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 11) 4033 960 (-317613) := join (a:=4033) (n:=384) (m:=576) (z:=(-10282)) (w:=(-307331)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 11) 4993 192 (-95959) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 11) 5185 192 (-35951) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 11) 4993 384 (-131910) := join (a:=4993) (n:=192) (m:=192) (z:=(-95959)) (w:=(-35951)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 11) 5377 192 103272 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 11) 5569 192 141131 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 11) 5761 192 110996 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 11) 5569 384 252127 := join (a:=5569) (n:=192) (m:=192) (z:=141131) (w:=110996) s29_30 s30_31
private theorem s28_31 : Sum (candidate 11) 5377 576 355399 := join (a:=5377) (n:=192) (m:=384) (z:=103272) (w:=252127) s28_29 s29_31
private theorem s26_31 : Sum (candidate 11) 4993 960 223489 := join (a:=4993) (n:=384) (m:=576) (z:=(-131910)) (w:=355399) s26_28 s28_31
private theorem s21_31 : Sum (candidate 11) 4033 1920 (-94124) := join (a:=4033) (n:=960) (m:=960) (z:=(-317613)) (w:=223489) s21_26 s26_31
private theorem s31_32 : Sum (candidate 11) 5953 192 108198 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 11) 6145 192 77285 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 11) 5953 384 185483 := join (a:=5953) (n:=192) (m:=192) (z:=108198) (w:=77285) s31_32 s32_33
private theorem s33_34 : Sum (candidate 11) 6337 192 97736 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 11) 6529 192 (-2499) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 11) 6721 192 (-54622) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 11) 6529 384 (-57121) := join (a:=6529) (n:=192) (m:=192) (z:=(-2499)) (w:=(-54622)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 11) 6337 576 40615 := join (a:=6337) (n:=192) (m:=384) (z:=97736) (w:=(-57121)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 11) 5953 960 226098 := join (a:=5953) (n:=384) (m:=576) (z:=185483) (w:=40615) s31_33 s33_36
private theorem s36_37 : Sum (candidate 11) 6913 192 (-196473) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 11) 7105 192 (-165356) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 11) 7297 192 (-139155) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 11) 7105 384 (-304511) := join (a:=7105) (n:=192) (m:=192) (z:=(-165356)) (w:=(-139155)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 11) 6913 576 (-500984) := join (a:=6913) (n:=192) (m:=384) (z:=(-196473)) (w:=(-304511)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 11) 7489 192 (-94311) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 11) 7681 192 (-108361) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 11) 7873 192 (-16390) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 11) 7681 384 (-124751) := join (a:=7681) (n:=192) (m:=192) (z:=(-108361)) (w:=(-16390)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 11) 7489 576 (-219062) := join (a:=7489) (n:=192) (m:=384) (z:=(-94311)) (w:=(-124751)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 11) 6913 1152 (-720046) := join (a:=6913) (n:=576) (m:=576) (z:=(-500984)) (w:=(-219062)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 11) 5953 2112 (-493948) := join (a:=5953) (n:=960) (m:=1152) (z:=226098) (w:=(-720046)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 11) 4033 4032 (-588072) := join (a:=4033) (n:=1920) (m:=2112) (z:=(-94124)) (w:=(-493948)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 11) 1 8064 (-433714) := join (a:=1) (n:=4032) (m:=4032) (z:=154358) (w:=(-588072)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 11) 8065 192 199 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 11) 8257 192 71329 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 11) 8065 384 71528 := join (a:=8065) (n:=192) (m:=192) (z:=199) (w:=71329) s42_43 s43_44
private theorem s44_45 : Sum (candidate 11) 8449 192 111047 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 11) 8641 192 191142 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 11) 8833 192 190661 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 11) 8641 384 381803 := join (a:=8641) (n:=192) (m:=192) (z:=191142) (w:=190661) s45_46 s46_47
private theorem s44_47 : Sum (candidate 11) 8449 576 492850 := join (a:=8449) (n:=192) (m:=384) (z:=111047) (w:=381803) s44_45 s45_47
private theorem s42_47 : Sum (candidate 11) 8065 960 564378 := join (a:=8065) (n:=384) (m:=576) (z:=71528) (w:=492850) s42_44 s44_47
private theorem s47_48 : Sum (candidate 11) 9025 192 170357 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 11) 9217 192 78427 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 11) 9025 384 248784 := join (a:=9025) (n:=192) (m:=192) (z:=170357) (w:=78427) s47_48 s48_49
private theorem s49_50 : Sum (candidate 11) 9409 192 16247 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 11) 9601 192 (-47089) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 11) 9793 192 (-67148) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 11) 9601 384 (-114237) := join (a:=9601) (n:=192) (m:=192) (z:=(-47089)) (w:=(-67148)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 11) 9409 576 (-97990) := join (a:=9409) (n:=192) (m:=384) (z:=16247) (w:=(-114237)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 11) 9025 960 150794 := join (a:=9025) (n:=384) (m:=576) (z:=248784) (w:=(-97990)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 11) 8065 1920 715172 := join (a:=8065) (n:=960) (m:=960) (z:=564378) (w:=150794) s42_47 s47_52
private theorem s52_53 : Sum (candidate 11) 9985 192 (-68862) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 11) 10177 192 (-118900) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 11) 9985 384 (-187762) := join (a:=9985) (n:=192) (m:=192) (z:=(-68862)) (w:=(-118900)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 11) 10369 192 (-103498) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 11) 10561 192 21361 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 11) 10753 192 3083 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 11) 10561 384 24444 := join (a:=10561) (n:=192) (m:=192) (z:=21361) (w:=3083) s55_56 s56_57
private theorem s54_57 : Sum (candidate 11) 10369 576 (-79054) := join (a:=10369) (n:=192) (m:=384) (z:=(-103498)) (w:=24444) s54_55 s55_57
private theorem s52_57 : Sum (candidate 11) 9985 960 (-266816) := join (a:=9985) (n:=384) (m:=576) (z:=(-187762)) (w:=(-79054)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 11) 10945 192 4590 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 11) 11137 192 6639 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 11) 11329 192 (-36219) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 11) 11137 384 (-29580) := join (a:=11137) (n:=192) (m:=192) (z:=6639) (w:=(-36219)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 11) 10945 576 (-24990) := join (a:=10945) (n:=192) (m:=384) (z:=4590) (w:=(-29580)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 11) 11521 192 (-10420) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 11) 11713 192 (-43686) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 11) 11905 192 (-40556) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 11) 11713 384 (-84242) := join (a:=11713) (n:=192) (m:=192) (z:=(-43686)) (w:=(-40556)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 11) 11521 576 (-94662) := join (a:=11521) (n:=192) (m:=384) (z:=(-10420)) (w:=(-84242)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 11) 10945 1152 (-119652) := join (a:=10945) (n:=576) (m:=576) (z:=(-24990)) (w:=(-94662)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 11) 9985 2112 (-386468) := join (a:=9985) (n:=960) (m:=1152) (z:=(-266816)) (w:=(-119652)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 11) 8065 4032 328704 := join (a:=8065) (n:=1920) (m:=2112) (z:=715172) (w:=(-386468)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 11) 12097 192 (-54625) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 11) 12289 192 (-124884) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 11) 12097 384 (-179509) := join (a:=12097) (n:=192) (m:=192) (z:=(-54625)) (w:=(-124884)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 11) 12481 192 (-115328) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 11) 12673 192 (-161377) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 11) 12865 192 (-66382) := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 11) 12673 384 (-227759) := join (a:=12673) (n:=192) (m:=192) (z:=(-161377)) (w:=(-66382)) s66_67 s67_68
private theorem s65_68 : Sum (candidate 11) 12481 576 (-343087) := join (a:=12481) (n:=192) (m:=384) (z:=(-115328)) (w:=(-227759)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 11) 12097 960 (-522596) := join (a:=12097) (n:=384) (m:=576) (z:=(-179509)) (w:=(-343087)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 11) 13057 192 40068 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 11) 13249 192 92133 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 11) 13441 192 93814 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 11) 13249 384 185947 := join (a:=13249) (n:=192) (m:=192) (z:=92133) (w:=93814) s69_70 s70_71
private theorem s68_71 : Sum (candidate 11) 13057 576 226015 := join (a:=13057) (n:=192) (m:=384) (z:=40068) (w:=185947) s68_69 s69_71
private theorem s71_72 : Sum (candidate 11) 13633 192 129238 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 11) 13825 192 174593 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 11) 14017 192 165664 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 11) 13825 384 340257 := join (a:=13825) (n:=192) (m:=192) (z:=174593) (w:=165664) s72_73 s73_74
private theorem s71_74 : Sum (candidate 11) 13633 576 469495 := join (a:=13633) (n:=192) (m:=384) (z:=129238) (w:=340257) s71_72 s72_74
private theorem s68_74 : Sum (candidate 11) 13057 1152 695510 := join (a:=13057) (n:=576) (m:=576) (z:=226015) (w:=469495) s68_71 s71_74
private theorem s63_74 : Sum (candidate 11) 12097 2112 172914 := join (a:=12097) (n:=960) (m:=1152) (z:=(-522596)) (w:=695510) s63_68 s68_74
private theorem s74_75 : Sum (candidate 11) 14209 192 68921 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 11) 14401 192 58776 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 11) 14209 384 127697 := join (a:=14209) (n:=192) (m:=192) (z:=68921) (w:=58776) s74_75 s75_76
private theorem s76_77 : Sum (candidate 11) 14593 192 38983 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 11) 14785 192 35583 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 11) 14977 192 39084 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 11) 14785 384 74667 := join (a:=14785) (n:=192) (m:=192) (z:=35583) (w:=39084) s77_78 s78_79
private theorem s76_79 : Sum (candidate 11) 14593 576 113650 := join (a:=14593) (n:=192) (m:=384) (z:=38983) (w:=74667) s76_77 s77_79
private theorem s74_79 : Sum (candidate 11) 14209 960 241347 := join (a:=14209) (n:=384) (m:=576) (z:=127697) (w:=113650) s74_76 s76_79
private theorem s79_80 : Sum (candidate 11) 15169 192 37838 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 11) 15361 192 83198 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 11) 15553 192 94886 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 11) 15361 384 178084 := join (a:=15361) (n:=192) (m:=192) (z:=83198) (w:=94886) s80_81 s81_82
private theorem s79_82 : Sum (candidate 11) 15169 576 215922 := join (a:=15169) (n:=192) (m:=384) (z:=37838) (w:=178084) s79_80 s80_82
private theorem s82_83 : Sum (candidate 11) 15745 192 62668 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 11) 15937 192 54766 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 11) 16129 192 (-12765) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 11) 15937 384 42001 := join (a:=15937) (n:=192) (m:=192) (z:=54766) (w:=(-12765)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 11) 15745 576 104669 := join (a:=15745) (n:=192) (m:=384) (z:=62668) (w:=42001) s82_83 s83_85
private theorem s79_85 : Sum (candidate 11) 15169 1152 320591 := join (a:=15169) (n:=576) (m:=576) (z:=215922) (w:=104669) s79_82 s82_85
private theorem s74_85 : Sum (candidate 11) 14209 2112 561938 := join (a:=14209) (n:=960) (m:=1152) (z:=241347) (w:=320591) s74_79 s79_85
private theorem s63_85 : Sum (candidate 11) 12097 4224 734852 := join (a:=12097) (n:=2112) (m:=2112) (z:=172914) (w:=561938) s63_74 s74_85
private theorem s42_85 : Sum (candidate 11) 8065 8256 1063556 := join (a:=8065) (n:=4032) (m:=4224) (z:=328704) (w:=734852) s42_63 s63_85
private theorem s0_85 : Sum (candidate 11) 1 16320 629842 := join (a:=1) (n:=8064) (m:=8256) (z:=(-433714)) (w:=1063556) s0_42 s42_85
private theorem s85_86 : Sum (candidate 11) 16321 192 (-68426) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 11) 16513 192 (-96633) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 11) 16321 384 (-165059) := join (a:=16321) (n:=192) (m:=192) (z:=(-68426)) (w:=(-96633)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 11) 16705 192 (-111471) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 11) 16897 192 (-135530) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 11) 17089 192 (-131085) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 11) 16897 384 (-266615) := join (a:=16897) (n:=192) (m:=192) (z:=(-135530)) (w:=(-131085)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 11) 16705 576 (-378086) := join (a:=16705) (n:=192) (m:=384) (z:=(-111471)) (w:=(-266615)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 11) 16321 960 (-543145) := join (a:=16321) (n:=384) (m:=576) (z:=(-165059)) (w:=(-378086)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 11) 17281 192 (-117284) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 11) 17473 192 (-73267) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 11) 17281 384 (-190551) := join (a:=17281) (n:=192) (m:=192) (z:=(-117284)) (w:=(-73267)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 11) 17665 192 (-91440) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 11) 17857 192 (-113411) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 11) 18049 192 (-125788) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 11) 17857 384 (-239199) := join (a:=17857) (n:=192) (m:=192) (z:=(-113411)) (w:=(-125788)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 11) 17665 576 (-330639) := join (a:=17665) (n:=192) (m:=384) (z:=(-91440)) (w:=(-239199)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 11) 17281 960 (-521190) := join (a:=17281) (n:=384) (m:=576) (z:=(-190551)) (w:=(-330639)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 11) 16321 1920 (-1064335) := join (a:=16321) (n:=960) (m:=960) (z:=(-543145)) (w:=(-521190)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 11) 18241 192 (-122378) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 11) 18433 192 (-76720) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 11) 18241 384 (-199098) := join (a:=18241) (n:=192) (m:=192) (z:=(-122378)) (w:=(-76720)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 11) 18625 192 (-40901) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 11) 18817 192 (-19926) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 11) 19009 192 (-18884) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 11) 18817 384 (-38810) := join (a:=18817) (n:=192) (m:=192) (z:=(-19926)) (w:=(-18884)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 11) 18625 576 (-79711) := join (a:=18625) (n:=192) (m:=384) (z:=(-40901)) (w:=(-38810)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 11) 18241 960 (-278809) := join (a:=18241) (n:=384) (m:=576) (z:=(-199098)) (w:=(-79711)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 11) 19201 192 (-7430) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 11) 19393 192 32251 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 11) 19585 192 47678 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 11) 19393 384 79929 := join (a:=19393) (n:=192) (m:=192) (z:=32251) (w:=47678) s101_102 s102_103
private theorem s100_103 : Sum (candidate 11) 19201 576 72499 := join (a:=19201) (n:=192) (m:=384) (z:=(-7430)) (w:=79929) s100_101 s101_103
private theorem s103_104 : Sum (candidate 11) 19777 192 72235 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 11) 19969 192 74190 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 11) 20161 192 49301 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 11) 19969 384 123491 := join (a:=19969) (n:=192) (m:=192) (z:=74190) (w:=49301) s104_105 s105_106
private theorem s103_106 : Sum (candidate 11) 19777 576 195726 := join (a:=19777) (n:=192) (m:=384) (z:=72235) (w:=123491) s103_104 s104_106
private theorem s100_106 : Sum (candidate 11) 19201 1152 268225 := join (a:=19201) (n:=576) (m:=576) (z:=72499) (w:=195726) s100_103 s103_106
private theorem s95_106 : Sum (candidate 11) 18241 2112 (-10584) := join (a:=18241) (n:=960) (m:=1152) (z:=(-278809)) (w:=268225) s95_100 s100_106
private theorem s85_106 : Sum (candidate 11) 16321 4032 (-1074919) := join (a:=16321) (n:=1920) (m:=2112) (z:=(-1064335)) (w:=(-10584)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 11) 20353 192 46679 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 11) 20545 192 97019 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 11) 20353 384 143698 := join (a:=20353) (n:=192) (m:=192) (z:=46679) (w:=97019) s106_107 s107_108
private theorem s108_109 : Sum (candidate 11) 20737 192 104265 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 11) 20929 192 94473 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 11) 21121 192 49803 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 11) 20929 384 144276 := join (a:=20929) (n:=192) (m:=192) (z:=94473) (w:=49803) s109_110 s110_111
private theorem s108_111 : Sum (candidate 11) 20737 576 248541 := join (a:=20737) (n:=192) (m:=384) (z:=104265) (w:=144276) s108_109 s109_111
private theorem s106_111 : Sum (candidate 11) 20353 960 392239 := join (a:=20353) (n:=384) (m:=576) (z:=143698) (w:=248541) s106_108 s108_111
private theorem s111_112 : Sum (candidate 11) 21313 192 44332 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 11) 21505 192 51329 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 11) 21697 192 42232 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 11) 21505 384 93561 := join (a:=21505) (n:=192) (m:=192) (z:=51329) (w:=42232) s112_113 s113_114
private theorem s111_114 : Sum (candidate 11) 21313 576 137893 := join (a:=21313) (n:=192) (m:=384) (z:=44332) (w:=93561) s111_112 s112_114
private theorem s114_115 : Sum (candidate 11) 21889 192 52852 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 11) 22081 192 16300 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 11) 22273 192 27863 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 11) 22081 384 44163 := join (a:=22081) (n:=192) (m:=192) (z:=16300) (w:=27863) s115_116 s116_117
private theorem s114_117 : Sum (candidate 11) 21889 576 97015 := join (a:=21889) (n:=192) (m:=384) (z:=52852) (w:=44163) s114_115 s115_117
private theorem s111_117 : Sum (candidate 11) 21313 1152 234908 := join (a:=21313) (n:=576) (m:=576) (z:=137893) (w:=97015) s111_114 s114_117
private theorem s106_117 : Sum (candidate 11) 20353 2112 627147 := join (a:=20353) (n:=960) (m:=1152) (z:=392239) (w:=234908) s106_111 s111_117
private theorem s117_118 : Sum (candidate 11) 22465 192 46965 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 11) 22657 192 29611 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 11) 22465 384 76576 := join (a:=22465) (n:=192) (m:=192) (z:=46965) (w:=29611) s117_118 s118_119
private theorem s119_120 : Sum (candidate 11) 22849 192 4147 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 11) 23041 192 23227 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 11) 23233 192 28288 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 11) 23041 384 51515 := join (a:=23041) (n:=192) (m:=192) (z:=23227) (w:=28288) s120_121 s121_122
private theorem s119_122 : Sum (candidate 11) 22849 576 55662 := join (a:=22849) (n:=192) (m:=384) (z:=4147) (w:=51515) s119_120 s120_122
private theorem s117_122 : Sum (candidate 11) 22465 960 132238 := join (a:=22465) (n:=384) (m:=576) (z:=76576) (w:=55662) s117_119 s119_122
private theorem s122_123 : Sum (candidate 11) 23425 192 35249 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 11) 23617 192 16705 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 11) 23809 192 31115 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 11) 23617 384 47820 := join (a:=23617) (n:=192) (m:=192) (z:=16705) (w:=31115) s123_124 s124_125
private theorem s122_125 : Sum (candidate 11) 23425 576 83069 := join (a:=23425) (n:=192) (m:=384) (z:=35249) (w:=47820) s122_123 s123_125
private theorem s125_126 : Sum (candidate 11) 24001 192 17989 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 11) 24193 192 (-26174) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 11) 24385 192 (-7289) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 11) 24193 384 (-33463) := join (a:=24193) (n:=192) (m:=192) (z:=(-26174)) (w:=(-7289)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 11) 24001 576 (-15474) := join (a:=24001) (n:=192) (m:=384) (z:=17989) (w:=(-33463)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 11) 23425 1152 67595 := join (a:=23425) (n:=576) (m:=576) (z:=83069) (w:=(-15474)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 11) 22465 2112 199833 := join (a:=22465) (n:=960) (m:=1152) (z:=132238) (w:=67595) s117_122 s122_128
private theorem s106_128 : Sum (candidate 11) 20353 4224 826980 := join (a:=20353) (n:=2112) (m:=2112) (z:=627147) (w:=199833) s106_117 s117_128
private theorem s85_128 : Sum (candidate 11) 16321 8256 (-247939) := join (a:=16321) (n:=4032) (m:=4224) (z:=(-1074919)) (w:=826980) s85_106 s106_128
private theorem s128_129 : Sum (candidate 11) 24577 192 12535 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 11) 24769 192 29168 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 11) 24577 384 41703 := join (a:=24577) (n:=192) (m:=192) (z:=12535) (w:=29168) s128_129 s129_130
private theorem s130_131 : Sum (candidate 11) 24961 192 131 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 11) 25153 192 28857 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 11) 25345 192 40073 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 11) 25153 384 68930 := join (a:=25153) (n:=192) (m:=192) (z:=28857) (w:=40073) s131_132 s132_133
private theorem s130_133 : Sum (candidate 11) 24961 576 69061 := join (a:=24961) (n:=192) (m:=384) (z:=131) (w:=68930) s130_131 s131_133
private theorem s128_133 : Sum (candidate 11) 24577 960 110764 := join (a:=24577) (n:=384) (m:=576) (z:=41703) (w:=69061) s128_130 s130_133
private theorem s133_134 : Sum (candidate 11) 25537 192 26133 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 11) 25729 192 (-13568) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 11) 25537 384 12565 := join (a:=25537) (n:=192) (m:=192) (z:=26133) (w:=(-13568)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 11) 25921 192 (-37107) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 11) 26113 192 (-91670) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 11) 26305 192 (-93012) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 11) 26113 384 (-184682) := join (a:=26113) (n:=192) (m:=192) (z:=(-91670)) (w:=(-93012)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 11) 25921 576 (-221789) := join (a:=25921) (n:=192) (m:=384) (z:=(-37107)) (w:=(-184682)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 11) 25537 960 (-209224) := join (a:=25537) (n:=384) (m:=576) (z:=12565) (w:=(-221789)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 11) 24577 1920 (-98460) := join (a:=24577) (n:=960) (m:=960) (z:=110764) (w:=(-209224)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 11) 26497 192 (-65780) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 11) 26689 192 (-66111) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 11) 26497 384 (-131891) := join (a:=26497) (n:=192) (m:=192) (z:=(-65780)) (w:=(-66111)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 11) 26881 192 (-52145) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 11) 27073 192 (-63469) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 11) 27265 192 (-85691) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 11) 27073 384 (-149160) := join (a:=27073) (n:=192) (m:=192) (z:=(-63469)) (w:=(-85691)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 11) 26881 576 (-201305) := join (a:=26881) (n:=192) (m:=384) (z:=(-52145)) (w:=(-149160)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 11) 26497 960 (-333196) := join (a:=26497) (n:=384) (m:=576) (z:=(-131891)) (w:=(-201305)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 11) 27457 192 (-110402) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 11) 27649 192 (-110100) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 11) 27841 192 (-119473) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 11) 27649 384 (-229573) := join (a:=27649) (n:=192) (m:=192) (z:=(-110100)) (w:=(-119473)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 11) 27457 576 (-339975) := join (a:=27457) (n:=192) (m:=384) (z:=(-110402)) (w:=(-229573)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 11) 28033 192 (-120515) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 11) 28225 192 (-100516) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 11) 28417 192 (-57429) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 11) 28225 384 (-157945) := join (a:=28225) (n:=192) (m:=192) (z:=(-100516)) (w:=(-57429)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 11) 28033 576 (-278460) := join (a:=28033) (n:=192) (m:=384) (z:=(-120515)) (w:=(-157945)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 11) 27457 1152 (-618435) := join (a:=27457) (n:=576) (m:=576) (z:=(-339975)) (w:=(-278460)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 11) 26497 2112 (-951631) := join (a:=26497) (n:=960) (m:=1152) (z:=(-333196)) (w:=(-618435)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 11) 24577 4032 (-1050091) := join (a:=24577) (n:=1920) (m:=2112) (z:=(-98460)) (w:=(-951631)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 11) 28609 192 (-32702) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 11) 28801 192 (-10365) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 11) 28609 384 (-43067) := join (a:=28609) (n:=192) (m:=192) (z:=(-32702)) (w:=(-10365)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 11) 28993 192 9607 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 11) 29185 192 32793 := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 11) 29377 192 43645 := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 11) 29185 384 76438 := join (a:=29185) (n:=192) (m:=192) (z:=32793) (w:=43645) s152_153 s153_154
private theorem s151_154 : Sum (candidate 11) 28993 576 86045 := join (a:=28993) (n:=192) (m:=384) (z:=9607) (w:=76438) s151_152 s152_154
private theorem s149_154 : Sum (candidate 11) 28609 960 42978 := join (a:=28609) (n:=384) (m:=576) (z:=(-43067)) (w:=86045) s149_151 s151_154
private theorem s154_155 : Sum (candidate 11) 29569 192 71369 := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 11) 29761 192 65130 := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 11) 29953 192 51093 := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 11) 29761 384 116223 := join (a:=29761) (n:=192) (m:=192) (z:=65130) (w:=51093) s155_156 s156_157
private theorem s154_157 : Sum (candidate 11) 29569 576 187592 := join (a:=29569) (n:=192) (m:=384) (z:=71369) (w:=116223) s154_155 s155_157
private theorem s157_158 : Sum (candidate 11) 30145 192 28093 := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 11) 30337 192 19054 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 11) 30529 192 7300 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 11) 30337 384 26354 := join (a:=30337) (n:=192) (m:=192) (z:=19054) (w:=7300) s158_159 s159_160
private theorem s157_160 : Sum (candidate 11) 30145 576 54447 := join (a:=30145) (n:=192) (m:=384) (z:=28093) (w:=26354) s157_158 s158_160
private theorem s154_160 : Sum (candidate 11) 29569 1152 242039 := join (a:=29569) (n:=576) (m:=576) (z:=187592) (w:=54447) s154_157 s157_160
private theorem s149_160 : Sum (candidate 11) 28609 2112 285017 := join (a:=28609) (n:=960) (m:=1152) (z:=42978) (w:=242039) s149_154 s154_160
private theorem s160_161 : Sum (candidate 11) 30721 192 266 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 11) 30913 192 3709 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 11) 30721 384 3975 := join (a:=30721) (n:=192) (m:=192) (z:=266) (w:=3709) s160_161 s161_162
private theorem s162_163 : Sum (candidate 11) 31105 192 (-2702) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 11) 31297 192 (-13655) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 11) 31489 192 (-28563) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 11) 31297 384 (-42218) := join (a:=31297) (n:=192) (m:=192) (z:=(-13655)) (w:=(-28563)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 11) 31105 576 (-44920) := join (a:=31105) (n:=192) (m:=384) (z:=(-2702)) (w:=(-42218)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 11) 30721 960 (-40945) := join (a:=30721) (n:=384) (m:=576) (z:=3975) (w:=(-44920)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 11) 31681 192 (-39916) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 11) 31873 192 (-42902) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 11) 32065 192 (-5292) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 11) 31873 384 (-48194) := join (a:=31873) (n:=192) (m:=192) (z:=(-42902)) (w:=(-5292)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 11) 31681 576 (-88110) := join (a:=31681) (n:=192) (m:=384) (z:=(-39916)) (w:=(-48194)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 11) 32257 192 28142 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 11) 32449 192 35632 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 11) 32641 128 21829 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 11) 32449 320 57461 := join (a:=32449) (n:=192) (m:=128) (z:=35632) (w:=21829) s169_170 s170_171
private theorem s168_171 : Sum (candidate 11) 32257 512 85603 := join (a:=32257) (n:=192) (m:=320) (z:=28142) (w:=57461) s168_169 s169_171
private theorem s165_171 : Sum (candidate 11) 31681 1088 (-2507) := join (a:=31681) (n:=576) (m:=512) (z:=(-88110)) (w:=85603) s165_168 s168_171
private theorem s160_171 : Sum (candidate 11) 30721 2048 (-43452) := join (a:=30721) (n:=960) (m:=1088) (z:=(-40945)) (w:=(-2507)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 11) 28609 4160 241565 := join (a:=28609) (n:=2112) (m:=2048) (z:=285017) (w:=(-43452)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 11) 24577 8192 (-808526) := join (a:=24577) (n:=4032) (m:=4160) (z:=(-1050091)) (w:=241565) s128_149 s149_171
private theorem s85_171 : Sum (candidate 11) 16321 16448 (-1056465) := join (a:=16321) (n:=8256) (m:=8192) (z:=(-247939)) (w:=(-808526)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 11) 1 32768 (-426623) := join (a:=1) (n:=16320) (m:=16448) (z:=629842) (w:=(-1056465)) s0_85 s85_171
public theorem bound : Sum (candidate 11) 1 32768 (-426623) := s0_171
end ButheNumeric.Rect.RectHead11Part00
