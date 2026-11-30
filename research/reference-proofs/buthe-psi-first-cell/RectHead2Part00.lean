module
public import RectOps
namespace ButheNumeric.Rect.RectHead2Part00
private theorem s0_1 : Sum (candidate 2) 1 192 (-36809) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 2) 193 192 64197 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 2) 1 384 27388 := join (a:=1) (n:=192) (m:=192) (z:=(-36809)) (w:=64197) s0_1 s1_2
private theorem s2_3 : Sum (candidate 2) 385 192 35851 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 2) 577 192 (-212684) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 2) 769 192 427416 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 2) 577 384 214732 := join (a:=577) (n:=192) (m:=192) (z:=(-212684)) (w:=427416) s3_4 s4_5
private theorem s2_5 : Sum (candidate 2) 385 576 250583 := join (a:=385) (n:=192) (m:=384) (z:=35851) (w:=214732) s2_3 s3_5
private theorem s0_5 : Sum (candidate 2) 1 960 277971 := join (a:=1) (n:=384) (m:=576) (z:=27388) (w:=250583) s0_2 s2_5
private theorem s5_6 : Sum (candidate 2) 961 192 (-379747) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 2) 1153 192 (-115674) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 2) 961 384 (-495421) := join (a:=961) (n:=192) (m:=192) (z:=(-379747)) (w:=(-115674)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 2) 1345 192 544809 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 2) 1537 192 (-224641) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 2) 1729 192 (-314916) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 2) 1537 384 (-539557) := join (a:=1537) (n:=192) (m:=192) (z:=(-224641)) (w:=(-314916)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 2) 1345 576 5252 := join (a:=1345) (n:=192) (m:=384) (z:=544809) (w:=(-539557)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 2) 961 960 (-490169) := join (a:=961) (n:=384) (m:=576) (z:=(-495421)) (w:=5252) s5_7 s7_10
private theorem s0_10 : Sum (candidate 2) 1 1920 (-212198) := join (a:=1) (n:=960) (m:=960) (z:=277971) (w:=(-490169)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 2) 1921 192 (-273700) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 2) 2113 192 728440 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 2) 1921 384 454740 := join (a:=1921) (n:=192) (m:=192) (z:=(-273700)) (w:=728440) s10_11 s11_12
private theorem s12_13 : Sum (candidate 2) 2305 192 358178 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 2) 2497 192 (-436068) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 2) 2689 192 (-699773) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 2) 2497 384 (-1135841) := join (a:=2497) (n:=192) (m:=192) (z:=(-436068)) (w:=(-699773)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 2) 2305 576 (-777663) := join (a:=2305) (n:=192) (m:=384) (z:=358178) (w:=(-1135841)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 2) 1921 960 (-322923) := join (a:=1921) (n:=384) (m:=576) (z:=454740) (w:=(-777663)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 2) 2881 192 61377 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 2) 3073 192 315127 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 2) 3265 192 197582 := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 2) 3073 384 512709 := join (a:=3073) (n:=192) (m:=192) (z:=315127) (w:=197582) s16_17 s17_18
private theorem s15_18 : Sum (candidate 2) 2881 576 574086 := join (a:=2881) (n:=192) (m:=384) (z:=61377) (w:=512709) s15_16 s16_18
private theorem s18_19 : Sum (candidate 2) 3457 192 341213 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 2) 3649 192 (-79213) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 2) 3841 192 (-127847) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 2) 3649 384 (-207060) := join (a:=3649) (n:=192) (m:=192) (z:=(-79213)) (w:=(-127847)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 2) 3457 576 134153 := join (a:=3457) (n:=192) (m:=384) (z:=341213) (w:=(-207060)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 2) 2881 1152 708239 := join (a:=2881) (n:=576) (m:=576) (z:=574086) (w:=134153) s15_18 s18_21
private theorem s10_21 : Sum (candidate 2) 1921 2112 385316 := join (a:=1921) (n:=960) (m:=1152) (z:=(-322923)) (w:=708239) s10_15 s15_21
private theorem s0_21 : Sum (candidate 2) 1 4032 173118 := join (a:=1) (n:=1920) (m:=2112) (z:=(-212198)) (w:=385316) s0_10 s10_21
private theorem s21_22 : Sum (candidate 2) 4033 192 192572 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 2) 4225 192 (-222433) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 2) 4033 384 (-29861) := join (a:=4033) (n:=192) (m:=192) (z:=192572) (w:=(-222433)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 2) 4417 192 (-652703) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 2) 4609 192 (-321832) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 2) 4801 192 219062 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 2) 4609 384 (-102770) := join (a:=4609) (n:=192) (m:=192) (z:=(-321832)) (w:=219062) s24_25 s25_26
private theorem s23_26 : Sum (candidate 2) 4417 576 (-755473) := join (a:=4417) (n:=192) (m:=384) (z:=(-652703)) (w:=(-102770)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 2) 4033 960 (-785334) := join (a:=4033) (n:=384) (m:=576) (z:=(-29861)) (w:=(-755473)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 2) 4993 192 201667 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 2) 5185 192 370615 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 2) 4993 384 572282 := join (a:=4993) (n:=192) (m:=192) (z:=201667) (w:=370615) s26_27 s27_28
private theorem s28_29 : Sum (candidate 2) 5377 192 485921 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 2) 5569 192 69657 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 2) 5761 192 107941 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 2) 5569 384 177598 := join (a:=5569) (n:=192) (m:=192) (z:=69657) (w:=107941) s29_30 s30_31
private theorem s28_31 : Sum (candidate 2) 5377 576 663519 := join (a:=5377) (n:=192) (m:=384) (z:=485921) (w:=177598) s28_29 s29_31
private theorem s26_31 : Sum (candidate 2) 4993 960 1235801 := join (a:=4993) (n:=384) (m:=576) (z:=572282) (w:=663519) s26_28 s28_31
private theorem s21_31 : Sum (candidate 2) 4033 1920 450467 := join (a:=4033) (n:=960) (m:=960) (z:=(-785334)) (w:=1235801) s21_26 s26_31
private theorem s31_32 : Sum (candidate 2) 5953 192 (-16667) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 2) 6145 192 122472 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 2) 5953 384 105805 := join (a:=5953) (n:=192) (m:=192) (z:=(-16667)) (w:=122472) s31_32 s32_33
private theorem s33_34 : Sum (candidate 2) 6337 192 (-195212) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 2) 6529 192 (-465639) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 2) 6721 192 (-456231) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 2) 6529 384 (-921870) := join (a:=6529) (n:=192) (m:=192) (z:=(-465639)) (w:=(-456231)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 2) 6337 576 (-1117082) := join (a:=6337) (n:=192) (m:=384) (z:=(-195212)) (w:=(-921870)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 2) 5953 960 (-1011277) := join (a:=5953) (n:=384) (m:=576) (z:=105805) (w:=(-1117082)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 2) 6913 192 (-424247) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 2) 7105 192 (-232703) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 2) 7297 192 (-14213) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 2) 7105 384 (-246916) := join (a:=7105) (n:=192) (m:=192) (z:=(-232703)) (w:=(-14213)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 2) 6913 576 (-671163) := join (a:=6913) (n:=192) (m:=384) (z:=(-424247)) (w:=(-246916)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 2) 7489 192 300204 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 2) 7681 192 242996 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 2) 7873 192 327491 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 2) 7681 384 570487 := join (a:=7681) (n:=192) (m:=192) (z:=242996) (w:=327491) s40_41 s41_42
private theorem s39_42 : Sum (candidate 2) 7489 576 870691 := join (a:=7489) (n:=192) (m:=384) (z:=300204) (w:=570487) s39_40 s40_42
private theorem s36_42 : Sum (candidate 2) 6913 1152 199528 := join (a:=6913) (n:=576) (m:=576) (z:=(-671163)) (w:=870691) s36_39 s39_42
private theorem s31_42 : Sum (candidate 2) 5953 2112 (-811749) := join (a:=5953) (n:=960) (m:=1152) (z:=(-1011277)) (w:=199528) s31_36 s36_42
private theorem s21_42 : Sum (candidate 2) 4033 4032 (-361282) := join (a:=4033) (n:=1920) (m:=2112) (z:=450467) (w:=(-811749)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 2) 1 8064 (-188164) := join (a:=1) (n:=4032) (m:=4032) (z:=173118) (w:=(-361282)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 2) 8065 192 382919 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 2) 8257 192 174880 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 2) 8065 384 557799 := join (a:=8065) (n:=192) (m:=192) (z:=382919) (w:=174880) s42_43 s43_44
private theorem s44_45 : Sum (candidate 2) 8449 192 56016 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 2) 8641 192 16416 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 2) 8833 192 136037 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 2) 8641 384 152453 := join (a:=8641) (n:=192) (m:=192) (z:=16416) (w:=136037) s45_46 s46_47
private theorem s44_47 : Sum (candidate 2) 8449 576 208469 := join (a:=8449) (n:=192) (m:=384) (z:=56016) (w:=152453) s44_45 s45_47
private theorem s42_47 : Sum (candidate 2) 8065 960 766268 := join (a:=8065) (n:=384) (m:=576) (z:=557799) (w:=208469) s42_44 s44_47
private theorem s47_48 : Sum (candidate 2) 9025 192 159189 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 2) 9217 192 6551 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 2) 9025 384 165740 := join (a:=9025) (n:=192) (m:=192) (z:=159189) (w:=6551) s47_48 s48_49
private theorem s49_50 : Sum (candidate 2) 9409 192 (-149554) := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 2) 9601 192 (-183864) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 2) 9793 192 (-167530) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 2) 9601 384 (-351394) := join (a:=9601) (n:=192) (m:=192) (z:=(-183864)) (w:=(-167530)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 2) 9409 576 (-500948) := join (a:=9409) (n:=192) (m:=384) (z:=(-149554)) (w:=(-351394)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 2) 9025 960 (-335208) := join (a:=9025) (n:=384) (m:=576) (z:=165740) (w:=(-500948)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 2) 8065 1920 431060 := join (a:=8065) (n:=960) (m:=960) (z:=766268) (w:=(-335208)) s42_47 s47_52
private theorem s52_53 : Sum (candidate 2) 9985 192 (-69415) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 2) 10177 192 (-153) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 2) 9985 384 (-69568) := join (a:=9985) (n:=192) (m:=192) (z:=(-69415)) (w:=(-153)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 2) 10369 192 (-207607) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 2) 10561 192 (-176662) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 2) 10753 192 (-246829) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 2) 10561 384 (-423491) := join (a:=10561) (n:=192) (m:=192) (z:=(-176662)) (w:=(-246829)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 2) 10369 576 (-631098) := join (a:=10369) (n:=192) (m:=384) (z:=(-207607)) (w:=(-423491)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 2) 9985 960 (-700666) := join (a:=9985) (n:=384) (m:=576) (z:=(-69568)) (w:=(-631098)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 2) 10945 192 (-170169) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 2) 11137 192 44373 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 2) 11329 192 130866 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 2) 11137 384 175239 := join (a:=11137) (n:=192) (m:=192) (z:=44373) (w:=130866) s58_59 s59_60
private theorem s57_60 : Sum (candidate 2) 10945 576 5070 := join (a:=10945) (n:=192) (m:=384) (z:=(-170169)) (w:=175239) s57_58 s58_60
private theorem s60_61 : Sum (candidate 2) 11521 192 (-10799) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 2) 11713 192 (-127025) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 2) 11905 192 (-62123) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 2) 11713 384 (-189148) := join (a:=11713) (n:=192) (m:=192) (z:=(-127025)) (w:=(-62123)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 2) 11521 576 (-199947) := join (a:=11521) (n:=192) (m:=384) (z:=(-10799)) (w:=(-189148)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 2) 10945 1152 (-194877) := join (a:=10945) (n:=576) (m:=576) (z:=5070) (w:=(-199947)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 2) 9985 2112 (-895543) := join (a:=9985) (n:=960) (m:=1152) (z:=(-700666)) (w:=(-194877)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 2) 8065 4032 (-464483) := join (a:=8065) (n:=1920) (m:=2112) (z:=431060) (w:=(-895543)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 2) 12097 192 (-193159) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 2) 12289 192 (-127890) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 2) 12097 384 (-321049) := join (a:=12097) (n:=192) (m:=192) (z:=(-193159)) (w:=(-127890)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 2) 12481 192 (-117776) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 2) 12673 192 39383 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 2) 12865 192 264848 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 2) 12673 384 304231 := join (a:=12673) (n:=192) (m:=192) (z:=39383) (w:=264848) s66_67 s67_68
private theorem s65_68 : Sum (candidate 2) 12481 576 186455 := join (a:=12481) (n:=192) (m:=384) (z:=(-117776)) (w:=304231) s65_66 s66_68
private theorem s63_68 : Sum (candidate 2) 12097 960 (-134594) := join (a:=12097) (n:=384) (m:=576) (z:=(-321049)) (w:=186455) s63_65 s65_68
private theorem s68_69 : Sum (candidate 2) 13057 192 333450 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 2) 13249 192 376792 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 2) 13441 192 393239 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 2) 13249 384 770031 := join (a:=13249) (n:=192) (m:=192) (z:=376792) (w:=393239) s69_70 s70_71
private theorem s68_71 : Sum (candidate 2) 13057 576 1103481 := join (a:=13057) (n:=192) (m:=384) (z:=333450) (w:=770031) s68_69 s69_71
private theorem s71_72 : Sum (candidate 2) 13633 192 330267 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 2) 13825 192 372120 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 2) 14017 192 416585 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 2) 13825 384 788705 := join (a:=13825) (n:=192) (m:=192) (z:=372120) (w:=416585) s72_73 s73_74
private theorem s71_74 : Sum (candidate 2) 13633 576 1118972 := join (a:=13633) (n:=192) (m:=384) (z:=330267) (w:=788705) s71_72 s72_74
private theorem s68_74 : Sum (candidate 2) 13057 1152 2222453 := join (a:=13057) (n:=576) (m:=576) (z:=1103481) (w:=1118972) s68_71 s71_74
private theorem s63_74 : Sum (candidate 2) 12097 2112 2087859 := join (a:=12097) (n:=960) (m:=1152) (z:=(-134594)) (w:=2222453) s63_68 s68_74
private theorem s74_75 : Sum (candidate 2) 14209 192 340088 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 2) 14401 192 100026 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 2) 14209 384 440114 := join (a:=14209) (n:=192) (m:=192) (z:=340088) (w:=100026) s74_75 s75_76
private theorem s76_77 : Sum (candidate 2) 14593 192 (-109846) := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 2) 14785 192 (-223366) := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 2) 14977 192 (-246664) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 2) 14785 384 (-470030) := join (a:=14785) (n:=192) (m:=192) (z:=(-223366)) (w:=(-246664)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 2) 14593 576 (-579876) := join (a:=14593) (n:=192) (m:=384) (z:=(-109846)) (w:=(-470030)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 2) 14209 960 (-139762) := join (a:=14209) (n:=384) (m:=576) (z:=440114) (w:=(-579876)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 2) 15169 192 (-296338) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 2) 15361 192 (-267213) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 2) 15553 192 (-231613) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 2) 15361 384 (-498826) := join (a:=15361) (n:=192) (m:=192) (z:=(-267213)) (w:=(-231613)) s80_81 s81_82
private theorem s79_82 : Sum (candidate 2) 15169 576 (-795164) := join (a:=15169) (n:=192) (m:=384) (z:=(-296338)) (w:=(-498826)) s79_80 s80_82
private theorem s82_83 : Sum (candidate 2) 15745 192 (-204167) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 2) 15937 192 (-285996) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 2) 16129 192 (-441559) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 2) 15937 384 (-727555) := join (a:=15937) (n:=192) (m:=192) (z:=(-285996)) (w:=(-441559)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 2) 15745 576 (-931722) := join (a:=15745) (n:=192) (m:=384) (z:=(-204167)) (w:=(-727555)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 2) 15169 1152 (-1726886) := join (a:=15169) (n:=576) (m:=576) (z:=(-795164)) (w:=(-931722)) s79_82 s82_85
private theorem s74_85 : Sum (candidate 2) 14209 2112 (-1866648) := join (a:=14209) (n:=960) (m:=1152) (z:=(-139762)) (w:=(-1726886)) s74_79 s79_85
private theorem s63_85 : Sum (candidate 2) 12097 4224 221211 := join (a:=12097) (n:=2112) (m:=2112) (z:=2087859) (w:=(-1866648)) s63_74 s74_85
private theorem s42_85 : Sum (candidate 2) 8065 8256 (-243272) := join (a:=8065) (n:=4032) (m:=4224) (z:=(-464483)) (w:=221211) s42_63 s63_85
private theorem s0_85 : Sum (candidate 2) 1 16320 (-431436) := join (a:=1) (n:=8064) (m:=8256) (z:=(-188164)) (w:=(-243272)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 2) 16321 192 (-347001) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 2) 16513 192 (-261569) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 2) 16321 384 (-608570) := join (a:=16321) (n:=192) (m:=192) (z:=(-347001)) (w:=(-261569)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 2) 16705 192 (-37613) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 2) 16897 192 (-35734) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 2) 17089 192 (-2517) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 2) 16897 384 (-38251) := join (a:=16897) (n:=192) (m:=192) (z:=(-35734)) (w:=(-2517)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 2) 16705 576 (-75864) := join (a:=16705) (n:=192) (m:=384) (z:=(-37613)) (w:=(-38251)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 2) 16321 960 (-684434) := join (a:=16321) (n:=384) (m:=576) (z:=(-608570)) (w:=(-75864)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 2) 17281 192 (-40025) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 2) 17473 192 (-95742) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 2) 17281 384 (-135767) := join (a:=17281) (n:=192) (m:=192) (z:=(-40025)) (w:=(-95742)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 2) 17665 192 (-43820) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 2) 17857 192 47487 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 2) 18049 192 38824 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 2) 17857 384 86311 := join (a:=17857) (n:=192) (m:=192) (z:=47487) (w:=38824) s93_94 s94_95
private theorem s92_95 : Sum (candidate 2) 17665 576 42491 := join (a:=17665) (n:=192) (m:=384) (z:=(-43820)) (w:=86311) s92_93 s93_95
private theorem s90_95 : Sum (candidate 2) 17281 960 (-93276) := join (a:=17281) (n:=384) (m:=576) (z:=(-135767)) (w:=42491) s90_92 s92_95
private theorem s85_95 : Sum (candidate 2) 16321 1920 (-777710) := join (a:=16321) (n:=960) (m:=960) (z:=(-684434)) (w:=(-93276)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 2) 18241 192 9101 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 2) 18433 192 22839 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 2) 18241 384 31940 := join (a:=18241) (n:=192) (m:=192) (z:=9101) (w:=22839) s95_96 s96_97
private theorem s97_98 : Sum (candidate 2) 18625 192 101848 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 2) 18817 192 171393 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 2) 19009 192 212198 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 2) 18817 384 383591 := join (a:=18817) (n:=192) (m:=192) (z:=171393) (w:=212198) s98_99 s99_100
private theorem s97_100 : Sum (candidate 2) 18625 576 485439 := join (a:=18625) (n:=192) (m:=384) (z:=101848) (w:=383591) s97_98 s98_100
private theorem s95_100 : Sum (candidate 2) 18241 960 517379 := join (a:=18241) (n:=384) (m:=576) (z:=31940) (w:=485439) s95_97 s97_100
private theorem s100_101 : Sum (candidate 2) 19201 192 191801 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 2) 19393 192 229769 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 2) 19585 192 204346 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 2) 19393 384 434115 := join (a:=19393) (n:=192) (m:=192) (z:=229769) (w:=204346) s101_102 s102_103
private theorem s100_103 : Sum (candidate 2) 19201 576 625916 := join (a:=19201) (n:=192) (m:=384) (z:=191801) (w:=434115) s100_101 s101_103
private theorem s103_104 : Sum (candidate 2) 19777 192 119838 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 2) 19969 192 105950 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 2) 20161 192 63064 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 2) 19969 384 169014 := join (a:=19969) (n:=192) (m:=192) (z:=105950) (w:=63064) s104_105 s105_106
private theorem s103_106 : Sum (candidate 2) 19777 576 288852 := join (a:=19777) (n:=192) (m:=384) (z:=119838) (w:=169014) s103_104 s104_106
private theorem s100_106 : Sum (candidate 2) 19201 1152 914768 := join (a:=19201) (n:=576) (m:=576) (z:=625916) (w:=288852) s100_103 s103_106
private theorem s95_106 : Sum (candidate 2) 18241 2112 1432147 := join (a:=18241) (n:=960) (m:=1152) (z:=517379) (w:=914768) s95_100 s100_106
private theorem s85_106 : Sum (candidate 2) 16321 4032 654437 := join (a:=16321) (n:=1920) (m:=2112) (z:=(-777710)) (w:=1432147) s85_95 s95_106
private theorem s106_107 : Sum (candidate 2) 20353 192 14406 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 2) 20545 192 94765 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 2) 20353 384 109171 := join (a:=20353) (n:=192) (m:=192) (z:=14406) (w:=94765) s106_107 s107_108
private theorem s108_109 : Sum (candidate 2) 20737 192 133361 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 2) 20929 192 118894 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 2) 21121 192 65790 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 2) 20929 384 184684 := join (a:=20929) (n:=192) (m:=192) (z:=118894) (w:=65790) s109_110 s110_111
private theorem s108_111 : Sum (candidate 2) 20737 576 318045 := join (a:=20737) (n:=192) (m:=384) (z:=133361) (w:=184684) s108_109 s109_111
private theorem s106_111 : Sum (candidate 2) 20353 960 427216 := join (a:=20353) (n:=384) (m:=576) (z:=109171) (w:=318045) s106_108 s108_111
private theorem s111_112 : Sum (candidate 2) 21313 192 36582 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 2) 21505 192 57870 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 2) 21697 192 21727 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 2) 21505 384 79597 := join (a:=21505) (n:=192) (m:=192) (z:=57870) (w:=21727) s112_113 s113_114
private theorem s111_114 : Sum (candidate 2) 21313 576 116179 := join (a:=21313) (n:=192) (m:=384) (z:=36582) (w:=79597) s111_112 s112_114
private theorem s114_115 : Sum (candidate 2) 21889 192 41241 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 2) 22081 192 99753 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 2) 22273 192 107969 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 2) 22081 384 207722 := join (a:=22081) (n:=192) (m:=192) (z:=99753) (w:=107969) s115_116 s116_117
private theorem s114_117 : Sum (candidate 2) 21889 576 248963 := join (a:=21889) (n:=192) (m:=384) (z:=41241) (w:=207722) s114_115 s115_117
private theorem s111_117 : Sum (candidate 2) 21313 1152 365142 := join (a:=21313) (n:=576) (m:=576) (z:=116179) (w:=248963) s111_114 s114_117
private theorem s106_117 : Sum (candidate 2) 20353 2112 792358 := join (a:=20353) (n:=960) (m:=1152) (z:=427216) (w:=365142) s106_111 s111_117
private theorem s117_118 : Sum (candidate 2) 22465 192 36840 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 2) 22657 192 (-52242) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 2) 22465 384 (-15402) := join (a:=22465) (n:=192) (m:=192) (z:=36840) (w:=(-52242)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 2) 22849 192 (-29212) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 2) 23041 192 13691 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 2) 23233 192 49632 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 2) 23041 384 63323 := join (a:=23041) (n:=192) (m:=192) (z:=13691) (w:=49632) s120_121 s121_122
private theorem s119_122 : Sum (candidate 2) 22849 576 34111 := join (a:=22849) (n:=192) (m:=384) (z:=(-29212)) (w:=63323) s119_120 s120_122
private theorem s117_122 : Sum (candidate 2) 22465 960 18709 := join (a:=22465) (n:=384) (m:=576) (z:=(-15402)) (w:=34111) s117_119 s119_122
private theorem s122_123 : Sum (candidate 2) 23425 192 60881 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 2) 23617 192 (-32602) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 2) 23809 192 (-59475) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 2) 23617 384 (-92077) := join (a:=23617) (n:=192) (m:=192) (z:=(-32602)) (w:=(-59475)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 2) 23425 576 (-31196) := join (a:=23425) (n:=192) (m:=384) (z:=60881) (w:=(-92077)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 2) 24001 192 (-148165) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 2) 24193 192 (-125966) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 2) 24385 192 (-149543) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 2) 24193 384 (-275509) := join (a:=24193) (n:=192) (m:=192) (z:=(-125966)) (w:=(-149543)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 2) 24001 576 (-423674) := join (a:=24001) (n:=192) (m:=384) (z:=(-148165)) (w:=(-275509)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 2) 23425 1152 (-454870) := join (a:=23425) (n:=576) (m:=576) (z:=(-31196)) (w:=(-423674)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 2) 22465 2112 (-436161) := join (a:=22465) (n:=960) (m:=1152) (z:=18709) (w:=(-454870)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 2) 20353 4224 356197 := join (a:=20353) (n:=2112) (m:=2112) (z:=792358) (w:=(-436161)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 2) 16321 8256 1010634 := join (a:=16321) (n:=4032) (m:=4224) (z:=654437) (w:=356197) s85_106 s106_128
private theorem s128_129 : Sum (candidate 2) 24577 192 (-138962) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 2) 24769 192 (-196517) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 2) 24577 384 (-335479) := join (a:=24577) (n:=192) (m:=192) (z:=(-138962)) (w:=(-196517)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 2) 24961 192 (-152840) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 2) 25153 192 (-99361) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 2) 25345 192 (-105150) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 2) 25153 384 (-204511) := join (a:=25153) (n:=192) (m:=192) (z:=(-99361)) (w:=(-105150)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 2) 24961 576 (-357351) := join (a:=24961) (n:=192) (m:=384) (z:=(-152840)) (w:=(-204511)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 2) 24577 960 (-692830) := join (a:=24577) (n:=384) (m:=576) (z:=(-335479)) (w:=(-357351)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 2) 25537 192 (-136003) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 2) 25729 192 (-119417) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 2) 25537 384 (-255420) := join (a:=25537) (n:=192) (m:=192) (z:=(-136003)) (w:=(-119417)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 2) 25921 192 (-81076) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 2) 26113 192 (-68052) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 2) 26305 192 (-60308) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 2) 26113 384 (-128360) := join (a:=26113) (n:=192) (m:=192) (z:=(-68052)) (w:=(-60308)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 2) 25921 576 (-209436) := join (a:=25921) (n:=192) (m:=384) (z:=(-81076)) (w:=(-128360)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 2) 25537 960 (-464856) := join (a:=25537) (n:=384) (m:=576) (z:=(-255420)) (w:=(-209436)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 2) 24577 1920 (-1157686) := join (a:=24577) (n:=960) (m:=960) (z:=(-692830)) (w:=(-464856)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 2) 26497 192 (-63126) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 2) 26689 192 (-32602) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 2) 26497 384 (-95728) := join (a:=26497) (n:=192) (m:=192) (z:=(-63126)) (w:=(-32602)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 2) 26881 192 (-31698) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 2) 27073 192 (-87278) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 2) 27265 192 (-107937) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 2) 27073 384 (-195215) := join (a:=27073) (n:=192) (m:=192) (z:=(-87278)) (w:=(-107937)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 2) 26881 576 (-226913) := join (a:=26881) (n:=192) (m:=384) (z:=(-31698)) (w:=(-195215)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 2) 26497 960 (-322641) := join (a:=26497) (n:=384) (m:=576) (z:=(-95728)) (w:=(-226913)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 2) 27457 192 (-74145) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 2) 27649 192 (-112325) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 2) 27841 192 (-74784) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 2) 27649 384 (-187109) := join (a:=27649) (n:=192) (m:=192) (z:=(-112325)) (w:=(-74784)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 2) 27457 576 (-261254) := join (a:=27457) (n:=192) (m:=384) (z:=(-74145)) (w:=(-187109)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 2) 28033 192 (-104424) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 2) 28225 192 (-105827) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 2) 28417 192 (-110007) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 2) 28225 384 (-215834) := join (a:=28225) (n:=192) (m:=192) (z:=(-105827)) (w:=(-110007)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 2) 28033 576 (-320258) := join (a:=28033) (n:=192) (m:=384) (z:=(-104424)) (w:=(-215834)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 2) 27457 1152 (-581512) := join (a:=27457) (n:=576) (m:=576) (z:=(-261254)) (w:=(-320258)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 2) 26497 2112 (-904153) := join (a:=26497) (n:=960) (m:=1152) (z:=(-322641)) (w:=(-581512)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 2) 24577 4032 (-2061839) := join (a:=24577) (n:=1920) (m:=2112) (z:=(-1157686)) (w:=(-904153)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 2) 28609 192 (-36732) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 2) 28801 192 11256 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 2) 28609 384 (-25476) := join (a:=28609) (n:=192) (m:=192) (z:=(-36732)) (w:=11256) s149_150 s150_151
private theorem s151_152 : Sum (candidate 2) 28993 192 7856 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 2) 29185 192 (-75230) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 2) 29377 192 (-50684) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 2) 29185 384 (-125914) := join (a:=29185) (n:=192) (m:=192) (z:=(-75230)) (w:=(-50684)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 2) 28993 576 (-118058) := join (a:=28993) (n:=192) (m:=384) (z:=7856) (w:=(-125914)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 2) 28609 960 (-143534) := join (a:=28609) (n:=384) (m:=576) (z:=(-25476)) (w:=(-118058)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 2) 29569 192 3190 := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 2) 29761 192 73373 := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 2) 29953 192 101779 := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 2) 29761 384 175152 := join (a:=29761) (n:=192) (m:=192) (z:=73373) (w:=101779) s155_156 s156_157
private theorem s154_157 : Sum (candidate 2) 29569 576 178342 := join (a:=29569) (n:=192) (m:=384) (z:=3190) (w:=175152) s154_155 s155_157
private theorem s157_158 : Sum (candidate 2) 30145 192 151426 := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 2) 30337 192 171144 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 2) 30529 192 112088 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 2) 30337 384 283232 := join (a:=30337) (n:=192) (m:=192) (z:=171144) (w:=112088) s158_159 s159_160
private theorem s157_160 : Sum (candidate 2) 30145 576 434658 := join (a:=30145) (n:=192) (m:=384) (z:=151426) (w:=283232) s157_158 s158_160
private theorem s154_160 : Sum (candidate 2) 29569 1152 613000 := join (a:=29569) (n:=576) (m:=576) (z:=178342) (w:=434658) s154_157 s157_160
private theorem s149_160 : Sum (candidate 2) 28609 2112 469466 := join (a:=28609) (n:=960) (m:=1152) (z:=(-143534)) (w:=613000) s149_154 s154_160
private theorem s160_161 : Sum (candidate 2) 30721 192 133044 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 2) 30913 192 162995 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 2) 30721 384 296039 := join (a:=30721) (n:=192) (m:=192) (z:=133044) (w:=162995) s160_161 s161_162
private theorem s162_163 : Sum (candidate 2) 31105 192 151891 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 2) 31297 192 129919 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 2) 31489 192 150401 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 2) 31297 384 280320 := join (a:=31297) (n:=192) (m:=192) (z:=129919) (w:=150401) s163_164 s164_165
private theorem s162_165 : Sum (candidate 2) 31105 576 432211 := join (a:=31105) (n:=192) (m:=384) (z:=151891) (w:=280320) s162_163 s163_165
private theorem s160_165 : Sum (candidate 2) 30721 960 728250 := join (a:=30721) (n:=384) (m:=576) (z:=296039) (w:=432211) s160_162 s162_165
private theorem s165_166 : Sum (candidate 2) 31681 192 124654 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 2) 31873 192 67828 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 2) 32065 192 81537 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 2) 31873 384 149365 := join (a:=31873) (n:=192) (m:=192) (z:=67828) (w:=81537) s166_167 s167_168
private theorem s165_168 : Sum (candidate 2) 31681 576 274019 := join (a:=31681) (n:=192) (m:=384) (z:=124654) (w:=149365) s165_166 s166_168
private theorem s168_169 : Sum (candidate 2) 32257 192 169869 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 2) 32449 192 117752 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 2) 32641 128 69243 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 2) 32449 320 186995 := join (a:=32449) (n:=192) (m:=128) (z:=117752) (w:=69243) s169_170 s170_171
private theorem s168_171 : Sum (candidate 2) 32257 512 356864 := join (a:=32257) (n:=192) (m:=320) (z:=169869) (w:=186995) s168_169 s169_171
private theorem s165_171 : Sum (candidate 2) 31681 1088 630883 := join (a:=31681) (n:=576) (m:=512) (z:=274019) (w:=356864) s165_168 s168_171
private theorem s160_171 : Sum (candidate 2) 30721 2048 1359133 := join (a:=30721) (n:=960) (m:=1088) (z:=728250) (w:=630883) s160_165 s165_171
private theorem s149_171 : Sum (candidate 2) 28609 4160 1828599 := join (a:=28609) (n:=2112) (m:=2048) (z:=469466) (w:=1359133) s149_160 s160_171
private theorem s128_171 : Sum (candidate 2) 24577 8192 (-233240) := join (a:=24577) (n:=4032) (m:=4160) (z:=(-2061839)) (w:=1828599) s128_149 s149_171
private theorem s85_171 : Sum (candidate 2) 16321 16448 777394 := join (a:=16321) (n:=8256) (m:=8192) (z:=1010634) (w:=(-233240)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 2) 1 32768 345958 := join (a:=1) (n:=16320) (m:=16448) (z:=(-431436)) (w:=777394) s0_85 s85_171
public theorem bound : Sum (candidate 2) 1 32768 345958 := s0_171
end ButheNumeric.Rect.RectHead2Part00
