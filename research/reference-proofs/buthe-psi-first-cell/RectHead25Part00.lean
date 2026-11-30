module
public import RectOps
namespace ButheNumeric.Rect.RectHead25Part00
private theorem s0_1 : Sum (candidate 25) 1 192 39489 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 25) 193 192 (-105475) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 25) 1 384 (-65986) := join (a:=1) (n:=192) (m:=192) (z:=39489) (w:=(-105475)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 25) 385 192 (-11620) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 25) 577 192 123529 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 25) 769 192 (-95487) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 25) 577 384 28042 := join (a:=577) (n:=192) (m:=192) (z:=123529) (w:=(-95487)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 25) 385 576 16422 := join (a:=385) (n:=192) (m:=384) (z:=(-11620)) (w:=28042) s2_3 s3_5
private theorem s0_5 : Sum (candidate 25) 1 960 (-49564) := join (a:=1) (n:=384) (m:=576) (z:=(-65986)) (w:=16422) s0_2 s2_5
private theorem s5_6 : Sum (candidate 25) 961 192 191691 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 25) 1153 192 (-227734) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 25) 961 384 (-36043) := join (a:=961) (n:=192) (m:=192) (z:=191691) (w:=(-227734)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 25) 1345 192 30465 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 25) 1537 192 113438 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 25) 1729 192 21754 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 25) 1537 384 135192 := join (a:=1537) (n:=192) (m:=192) (z:=113438) (w:=21754) s8_9 s9_10
private theorem s7_10 : Sum (candidate 25) 1345 576 165657 := join (a:=1345) (n:=192) (m:=384) (z:=30465) (w:=135192) s7_8 s8_10
private theorem s5_10 : Sum (candidate 25) 961 960 129614 := join (a:=961) (n:=384) (m:=576) (z:=(-36043)) (w:=165657) s5_7 s7_10
private theorem s0_10 : Sum (candidate 25) 1 1920 80050 := join (a:=1) (n:=960) (m:=960) (z:=(-49564)) (w:=129614) s0_5 s5_10
private theorem s10_11 : Sum (candidate 25) 1921 192 (-123427) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 25) 2113 192 (-77819) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 25) 1921 384 (-201246) := join (a:=1921) (n:=192) (m:=192) (z:=(-123427)) (w:=(-77819)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 25) 2305 192 71357 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 25) 2497 192 118034 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 25) 2689 192 83420 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 25) 2497 384 201454 := join (a:=2497) (n:=192) (m:=192) (z:=118034) (w:=83420) s13_14 s14_15
private theorem s12_15 : Sum (candidate 25) 2305 576 272811 := join (a:=2305) (n:=192) (m:=384) (z:=71357) (w:=201454) s12_13 s13_15
private theorem s10_15 : Sum (candidate 25) 1921 960 71565 := join (a:=1921) (n:=384) (m:=576) (z:=(-201246)) (w:=272811) s10_12 s12_15
private theorem s15_16 : Sum (candidate 25) 2881 192 (-49053) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 25) 3073 192 (-177540) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 25) 3265 192 (-105540) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 25) 3073 384 (-283080) := join (a:=3073) (n:=192) (m:=192) (z:=(-177540)) (w:=(-105540)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 25) 2881 576 (-332133) := join (a:=2881) (n:=192) (m:=384) (z:=(-49053)) (w:=(-283080)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 25) 3457 192 (-6834) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 25) 3649 192 112673 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 25) 3841 192 190919 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 25) 3649 384 303592 := join (a:=3649) (n:=192) (m:=192) (z:=112673) (w:=190919) s19_20 s20_21
private theorem s18_21 : Sum (candidate 25) 3457 576 296758 := join (a:=3457) (n:=192) (m:=384) (z:=(-6834)) (w:=303592) s18_19 s19_21
private theorem s15_21 : Sum (candidate 25) 2881 1152 (-35375) := join (a:=2881) (n:=576) (m:=576) (z:=(-332133)) (w:=296758) s15_18 s18_21
private theorem s10_21 : Sum (candidate 25) 1921 2112 36190 := join (a:=1921) (n:=960) (m:=1152) (z:=71565) (w:=(-35375)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 25) 1 4032 116240 := join (a:=1) (n:=1920) (m:=2112) (z:=80050) (w:=36190) s0_10 s10_21
private theorem s21_22 : Sum (candidate 25) 4033 192 58021 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 25) 4225 192 (-58290) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 25) 4033 384 (-269) := join (a:=4033) (n:=192) (m:=192) (z:=58021) (w:=(-58290)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 25) 4417 192 (-106468) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 25) 4609 192 (-2943) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 25) 4801 192 2985 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 25) 4609 384 42 := join (a:=4609) (n:=192) (m:=192) (z:=(-2943)) (w:=2985) s24_25 s25_26
private theorem s23_26 : Sum (candidate 25) 4417 576 (-106426) := join (a:=4417) (n:=192) (m:=384) (z:=(-106468)) (w:=42) s23_24 s24_26
private theorem s21_26 : Sum (candidate 25) 4033 960 (-106695) := join (a:=4033) (n:=384) (m:=576) (z:=(-269)) (w:=(-106426)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 25) 4993 192 (-24876) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 25) 5185 192 (-42156) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 25) 4993 384 (-67032) := join (a:=4993) (n:=192) (m:=192) (z:=(-24876)) (w:=(-42156)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 25) 5377 192 (-113443) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 25) 5569 192 (-105829) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 25) 5761 192 74595 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 25) 5569 384 (-31234) := join (a:=5569) (n:=192) (m:=192) (z:=(-105829)) (w:=74595) s29_30 s30_31
private theorem s28_31 : Sum (candidate 25) 5377 576 (-144677) := join (a:=5377) (n:=192) (m:=384) (z:=(-113443)) (w:=(-31234)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 25) 4993 960 (-211709) := join (a:=4993) (n:=384) (m:=576) (z:=(-67032)) (w:=(-144677)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 25) 4033 1920 (-318404) := join (a:=4033) (n:=960) (m:=960) (z:=(-106695)) (w:=(-211709)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 25) 5953 192 137615 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 25) 6145 192 124752 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 25) 5953 384 262367 := join (a:=5953) (n:=192) (m:=192) (z:=137615) (w:=124752) s31_32 s32_33
private theorem s33_34 : Sum (candidate 25) 6337 192 46100 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 25) 6529 192 39942 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 25) 6721 192 78054 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 25) 6529 384 117996 := join (a:=6529) (n:=192) (m:=192) (z:=39942) (w:=78054) s34_35 s35_36
private theorem s33_36 : Sum (candidate 25) 6337 576 164096 := join (a:=6337) (n:=192) (m:=384) (z:=46100) (w:=117996) s33_34 s34_36
private theorem s31_36 : Sum (candidate 25) 5953 960 426463 := join (a:=5953) (n:=384) (m:=576) (z:=262367) (w:=164096) s31_33 s33_36
private theorem s36_37 : Sum (candidate 25) 6913 192 58835 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 25) 7105 192 (-50305) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 25) 7297 192 (-116455) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 25) 7105 384 (-166760) := join (a:=7105) (n:=192) (m:=192) (z:=(-50305)) (w:=(-116455)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 25) 6913 576 (-107925) := join (a:=6913) (n:=192) (m:=384) (z:=58835) (w:=(-166760)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 25) 7489 192 (-126214) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 25) 7681 192 (-85728) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 25) 7873 192 (-122237) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 25) 7681 384 (-207965) := join (a:=7681) (n:=192) (m:=192) (z:=(-85728)) (w:=(-122237)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 25) 7489 576 (-334179) := join (a:=7489) (n:=192) (m:=384) (z:=(-126214)) (w:=(-207965)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 25) 6913 1152 (-442104) := join (a:=6913) (n:=576) (m:=576) (z:=(-107925)) (w:=(-334179)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 25) 5953 2112 (-15641) := join (a:=5953) (n:=960) (m:=1152) (z:=426463) (w:=(-442104)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 25) 4033 4032 (-334045) := join (a:=4033) (n:=1920) (m:=2112) (z:=(-318404)) (w:=(-15641)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 25) 1 8064 (-217805) := join (a:=1) (n:=4032) (m:=4032) (z:=116240) (w:=(-334045)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 25) 8065 192 (-74003) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 25) 8257 192 (-21894) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 25) 8065 384 (-95897) := join (a:=8065) (n:=192) (m:=192) (z:=(-74003)) (w:=(-21894)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 25) 8449 192 15859 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 25) 8641 192 69704 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 25) 8833 192 47872 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 25) 8641 384 117576 := join (a:=8641) (n:=192) (m:=192) (z:=69704) (w:=47872) s45_46 s46_47
private theorem s44_47 : Sum (candidate 25) 8449 576 133435 := join (a:=8449) (n:=192) (m:=384) (z:=15859) (w:=117576) s44_45 s45_47
private theorem s42_47 : Sum (candidate 25) 8065 960 37538 := join (a:=8065) (n:=384) (m:=576) (z:=(-95897)) (w:=133435) s42_44 s44_47
private theorem s47_48 : Sum (candidate 25) 9025 192 97463 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 25) 9217 192 64693 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 25) 9025 384 162156 := join (a:=9025) (n:=192) (m:=192) (z:=97463) (w:=64693) s47_48 s48_49
private theorem s49_50 : Sum (candidate 25) 9409 192 48956 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 25) 9601 192 36145 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 25) 9793 192 37169 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 25) 9601 384 73314 := join (a:=9601) (n:=192) (m:=192) (z:=36145) (w:=37169) s50_51 s51_52
private theorem s49_52 : Sum (candidate 25) 9409 576 122270 := join (a:=9409) (n:=192) (m:=384) (z:=48956) (w:=73314) s49_50 s50_52
private theorem s47_52 : Sum (candidate 25) 9025 960 284426 := join (a:=9025) (n:=384) (m:=576) (z:=162156) (w:=122270) s47_49 s49_52
private theorem s42_52 : Sum (candidate 25) 8065 1920 321964 := join (a:=8065) (n:=960) (m:=960) (z:=37538) (w:=284426) s42_47 s47_52
private theorem s52_53 : Sum (candidate 25) 9985 192 13083 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 25) 10177 192 33060 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 25) 9985 384 46143 := join (a:=9985) (n:=192) (m:=192) (z:=13083) (w:=33060) s52_53 s53_54
private theorem s54_55 : Sum (candidate 25) 10369 192 24435 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 25) 10561 192 (-5187) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 25) 10753 192 12726 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 25) 10561 384 7539 := join (a:=10561) (n:=192) (m:=192) (z:=(-5187)) (w:=12726) s55_56 s56_57
private theorem s54_57 : Sum (candidate 25) 10369 576 31974 := join (a:=10369) (n:=192) (m:=384) (z:=24435) (w:=7539) s54_55 s55_57
private theorem s52_57 : Sum (candidate 25) 9985 960 78117 := join (a:=9985) (n:=384) (m:=576) (z:=46143) (w:=31974) s52_54 s54_57
private theorem s57_58 : Sum (candidate 25) 10945 192 14387 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 25) 11137 192 31151 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 25) 11329 192 (-35953) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 25) 11137 384 (-4802) := join (a:=11137) (n:=192) (m:=192) (z:=31151) (w:=(-35953)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 25) 10945 576 9585 := join (a:=10945) (n:=192) (m:=384) (z:=14387) (w:=(-4802)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 25) 11521 192 (-87531) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 25) 11713 192 (-59034) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 25) 11905 192 (-76084) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 25) 11713 384 (-135118) := join (a:=11713) (n:=192) (m:=192) (z:=(-59034)) (w:=(-76084)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 25) 11521 576 (-222649) := join (a:=11521) (n:=192) (m:=384) (z:=(-87531)) (w:=(-135118)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 25) 10945 1152 (-213064) := join (a:=10945) (n:=576) (m:=576) (z:=9585) (w:=(-222649)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 25) 9985 2112 (-134947) := join (a:=9985) (n:=960) (m:=1152) (z:=78117) (w:=(-213064)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 25) 8065 4032 187017 := join (a:=8065) (n:=1920) (m:=2112) (z:=321964) (w:=(-134947)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 25) 12097 192 (-111729) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 25) 12289 192 (-115066) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 25) 12097 384 (-226795) := join (a:=12097) (n:=192) (m:=192) (z:=(-111729)) (w:=(-115066)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 25) 12481 192 (-50967) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 25) 12673 192 2842 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 25) 12865 192 47019 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 25) 12673 384 49861 := join (a:=12673) (n:=192) (m:=192) (z:=2842) (w:=47019) s66_67 s67_68
private theorem s65_68 : Sum (candidate 25) 12481 576 (-1106) := join (a:=12481) (n:=192) (m:=384) (z:=(-50967)) (w:=49861) s65_66 s66_68
private theorem s63_68 : Sum (candidate 25) 12097 960 (-227901) := join (a:=12097) (n:=384) (m:=576) (z:=(-226795)) (w:=(-1106)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 25) 13057 192 62674 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 25) 13249 192 24534 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 25) 13441 192 3431 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 25) 13249 384 27965 := join (a:=13249) (n:=192) (m:=192) (z:=24534) (w:=3431) s69_70 s70_71
private theorem s68_71 : Sum (candidate 25) 13057 576 90639 := join (a:=13057) (n:=192) (m:=384) (z:=62674) (w:=27965) s68_69 s69_71
private theorem s71_72 : Sum (candidate 25) 13633 192 (-3887) := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 25) 13825 192 (-30798) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 25) 14017 192 (-22128) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 25) 13825 384 (-52926) := join (a:=13825) (n:=192) (m:=192) (z:=(-30798)) (w:=(-22128)) s72_73 s73_74
private theorem s71_74 : Sum (candidate 25) 13633 576 (-56813) := join (a:=13633) (n:=192) (m:=384) (z:=(-3887)) (w:=(-52926)) s71_72 s72_74
private theorem s68_74 : Sum (candidate 25) 13057 1152 33826 := join (a:=13057) (n:=576) (m:=576) (z:=90639) (w:=(-56813)) s68_71 s71_74
private theorem s63_74 : Sum (candidate 25) 12097 2112 (-194075) := join (a:=12097) (n:=960) (m:=1152) (z:=(-227901)) (w:=33826) s63_68 s68_74
private theorem s74_75 : Sum (candidate 25) 14209 192 33667 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 25) 14401 192 24331 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 25) 14209 384 57998 := join (a:=14209) (n:=192) (m:=192) (z:=33667) (w:=24331) s74_75 s75_76
private theorem s76_77 : Sum (candidate 25) 14593 192 (-1567) := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 25) 14785 192 18307 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 25) 14977 192 19506 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 25) 14785 384 37813 := join (a:=14785) (n:=192) (m:=192) (z:=18307) (w:=19506) s77_78 s78_79
private theorem s76_79 : Sum (candidate 25) 14593 576 36246 := join (a:=14593) (n:=192) (m:=384) (z:=(-1567)) (w:=37813) s76_77 s77_79
private theorem s74_79 : Sum (candidate 25) 14209 960 94244 := join (a:=14209) (n:=384) (m:=576) (z:=57998) (w:=36246) s74_76 s76_79
private theorem s79_80 : Sum (candidate 25) 15169 192 37679 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 25) 15361 192 40524 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 25) 15553 192 65452 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 25) 15361 384 105976 := join (a:=15361) (n:=192) (m:=192) (z:=40524) (w:=65452) s80_81 s81_82
private theorem s79_82 : Sum (candidate 25) 15169 576 143655 := join (a:=15169) (n:=192) (m:=384) (z:=37679) (w:=105976) s79_80 s80_82
private theorem s82_83 : Sum (candidate 25) 15745 192 68772 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 25) 15937 192 64208 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 25) 16129 192 61050 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 25) 15937 384 125258 := join (a:=15937) (n:=192) (m:=192) (z:=64208) (w:=61050) s83_84 s84_85
private theorem s82_85 : Sum (candidate 25) 15745 576 194030 := join (a:=15745) (n:=192) (m:=384) (z:=68772) (w:=125258) s82_83 s83_85
private theorem s79_85 : Sum (candidate 25) 15169 1152 337685 := join (a:=15169) (n:=576) (m:=576) (z:=143655) (w:=194030) s79_82 s82_85
private theorem s74_85 : Sum (candidate 25) 14209 2112 431929 := join (a:=14209) (n:=960) (m:=1152) (z:=94244) (w:=337685) s74_79 s79_85
private theorem s63_85 : Sum (candidate 25) 12097 4224 237854 := join (a:=12097) (n:=2112) (m:=2112) (z:=(-194075)) (w:=431929) s63_74 s74_85
private theorem s42_85 : Sum (candidate 25) 8065 8256 424871 := join (a:=8065) (n:=4032) (m:=4224) (z:=187017) (w:=237854) s42_63 s63_85
private theorem s0_85 : Sum (candidate 25) 1 16320 207066 := join (a:=1) (n:=8064) (m:=8256) (z:=(-217805)) (w:=424871) s0_42 s42_85
private theorem s85_86 : Sum (candidate 25) 16321 192 61513 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 25) 16513 192 57869 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 25) 16321 384 119382 := join (a:=16321) (n:=192) (m:=192) (z:=61513) (w:=57869) s85_86 s86_87
private theorem s87_88 : Sum (candidate 25) 16705 192 57534 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 25) 16897 192 29042 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 25) 17089 192 (-3724) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 25) 16897 384 25318 := join (a:=16897) (n:=192) (m:=192) (z:=29042) (w:=(-3724)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 25) 16705 576 82852 := join (a:=16705) (n:=192) (m:=384) (z:=57534) (w:=25318) s87_88 s88_90
private theorem s85_90 : Sum (candidate 25) 16321 960 202234 := join (a:=16321) (n:=384) (m:=576) (z:=119382) (w:=82852) s85_87 s87_90
private theorem s90_91 : Sum (candidate 25) 17281 192 (-39689) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 25) 17473 192 (-42144) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 25) 17281 384 (-81833) := join (a:=17281) (n:=192) (m:=192) (z:=(-39689)) (w:=(-42144)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 25) 17665 192 (-36872) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 25) 17857 192 (-17011) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 25) 18049 192 (-48250) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 25) 17857 384 (-65261) := join (a:=17857) (n:=192) (m:=192) (z:=(-17011)) (w:=(-48250)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 25) 17665 576 (-102133) := join (a:=17665) (n:=192) (m:=384) (z:=(-36872)) (w:=(-65261)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 25) 17281 960 (-183966) := join (a:=17281) (n:=384) (m:=576) (z:=(-81833)) (w:=(-102133)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 25) 16321 1920 18268 := join (a:=16321) (n:=960) (m:=960) (z:=202234) (w:=(-183966)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 25) 18241 192 (-59816) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 25) 18433 192 (-79236) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 25) 18241 384 (-139052) := join (a:=18241) (n:=192) (m:=192) (z:=(-59816)) (w:=(-79236)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 25) 18625 192 (-79240) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 25) 18817 192 (-82358) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 25) 19009 192 (-68740) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 25) 18817 384 (-151098) := join (a:=18817) (n:=192) (m:=192) (z:=(-82358)) (w:=(-68740)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 25) 18625 576 (-230338) := join (a:=18625) (n:=192) (m:=384) (z:=(-79240)) (w:=(-151098)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 25) 18241 960 (-369390) := join (a:=18241) (n:=384) (m:=576) (z:=(-139052)) (w:=(-230338)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 25) 19201 192 (-60007) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 25) 19393 192 (-52982) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 25) 19585 192 (-68096) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 25) 19393 384 (-121078) := join (a:=19393) (n:=192) (m:=192) (z:=(-52982)) (w:=(-68096)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 25) 19201 576 (-181085) := join (a:=19201) (n:=192) (m:=384) (z:=(-60007)) (w:=(-121078)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 25) 19777 192 (-61437) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 25) 19969 192 (-48855) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 25) 20161 192 (-41322) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 25) 19969 384 (-90177) := join (a:=19969) (n:=192) (m:=192) (z:=(-48855)) (w:=(-41322)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 25) 19777 576 (-151614) := join (a:=19777) (n:=192) (m:=384) (z:=(-61437)) (w:=(-90177)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 25) 19201 1152 (-332699) := join (a:=19201) (n:=576) (m:=576) (z:=(-181085)) (w:=(-151614)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 25) 18241 2112 (-702089) := join (a:=18241) (n:=960) (m:=1152) (z:=(-369390)) (w:=(-332699)) s95_100 s100_106
private theorem s85_106 : Sum (candidate 25) 16321 4032 (-683821) := join (a:=16321) (n:=1920) (m:=2112) (z:=18268) (w:=(-702089)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 25) 20353 192 (-51797) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 25) 20545 192 (-41321) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 25) 20353 384 (-93118) := join (a:=20353) (n:=192) (m:=192) (z:=(-51797)) (w:=(-41321)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 25) 20737 192 (-25883) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 25) 20929 192 5073 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 25) 21121 192 17272 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 25) 20929 384 22345 := join (a:=20929) (n:=192) (m:=192) (z:=5073) (w:=17272) s109_110 s110_111
private theorem s108_111 : Sum (candidate 25) 20737 576 (-3538) := join (a:=20737) (n:=192) (m:=384) (z:=(-25883)) (w:=22345) s108_109 s109_111
private theorem s106_111 : Sum (candidate 25) 20353 960 (-96656) := join (a:=20353) (n:=384) (m:=576) (z:=(-93118)) (w:=(-3538)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 25) 21313 192 30304 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 25) 21505 192 59714 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 25) 21697 192 57613 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 25) 21505 384 117327 := join (a:=21505) (n:=192) (m:=192) (z:=59714) (w:=57613) s112_113 s113_114
private theorem s111_114 : Sum (candidate 25) 21313 576 147631 := join (a:=21313) (n:=192) (m:=384) (z:=30304) (w:=117327) s111_112 s112_114
private theorem s114_115 : Sum (candidate 25) 21889 192 70328 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 25) 22081 192 80474 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 25) 22273 192 93205 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 25) 22081 384 173679 := join (a:=22081) (n:=192) (m:=192) (z:=80474) (w:=93205) s115_116 s116_117
private theorem s114_117 : Sum (candidate 25) 21889 576 244007 := join (a:=21889) (n:=192) (m:=384) (z:=70328) (w:=173679) s114_115 s115_117
private theorem s111_117 : Sum (candidate 25) 21313 1152 391638 := join (a:=21313) (n:=576) (m:=576) (z:=147631) (w:=244007) s111_114 s114_117
private theorem s106_117 : Sum (candidate 25) 20353 2112 294982 := join (a:=20353) (n:=960) (m:=1152) (z:=(-96656)) (w:=391638) s106_111 s111_117
private theorem s117_118 : Sum (candidate 25) 22465 192 86431 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 25) 22657 192 66630 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 25) 22465 384 153061 := join (a:=22465) (n:=192) (m:=192) (z:=86431) (w:=66630) s117_118 s118_119
private theorem s119_120 : Sum (candidate 25) 22849 192 62900 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 25) 23041 192 45642 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 25) 23233 192 18721 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 25) 23041 384 64363 := join (a:=23041) (n:=192) (m:=192) (z:=45642) (w:=18721) s120_121 s121_122
private theorem s119_122 : Sum (candidate 25) 22849 576 127263 := join (a:=22849) (n:=192) (m:=384) (z:=62900) (w:=64363) s119_120 s120_122
private theorem s117_122 : Sum (candidate 25) 22465 960 280324 := join (a:=22465) (n:=384) (m:=576) (z:=153061) (w:=127263) s117_119 s119_122
private theorem s122_123 : Sum (candidate 25) 23425 192 23347 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 25) 23617 192 33663 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 25) 23809 192 23398 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 25) 23617 384 57061 := join (a:=23617) (n:=192) (m:=192) (z:=33663) (w:=23398) s123_124 s124_125
private theorem s122_125 : Sum (candidate 25) 23425 576 80408 := join (a:=23425) (n:=192) (m:=384) (z:=23347) (w:=57061) s122_123 s123_125
private theorem s125_126 : Sum (candidate 25) 24001 192 33247 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 25) 24193 192 36782 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 25) 24385 192 19310 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 25) 24193 384 56092 := join (a:=24193) (n:=192) (m:=192) (z:=36782) (w:=19310) s126_127 s127_128
private theorem s125_128 : Sum (candidate 25) 24001 576 89339 := join (a:=24001) (n:=192) (m:=384) (z:=33247) (w:=56092) s125_126 s126_128
private theorem s122_128 : Sum (candidate 25) 23425 1152 169747 := join (a:=23425) (n:=576) (m:=576) (z:=80408) (w:=89339) s122_125 s125_128
private theorem s117_128 : Sum (candidate 25) 22465 2112 450071 := join (a:=22465) (n:=960) (m:=1152) (z:=280324) (w:=169747) s117_122 s122_128
private theorem s106_128 : Sum (candidate 25) 20353 4224 745053 := join (a:=20353) (n:=2112) (m:=2112) (z:=294982) (w:=450071) s106_117 s117_128
private theorem s85_128 : Sum (candidate 25) 16321 8256 61232 := join (a:=16321) (n:=4032) (m:=4224) (z:=(-683821)) (w:=745053) s85_106 s106_128
private theorem s128_129 : Sum (candidate 25) 24577 192 37127 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 25) 24769 192 29999 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 25) 24577 384 67126 := join (a:=24577) (n:=192) (m:=192) (z:=37127) (w:=29999) s128_129 s129_130
private theorem s130_131 : Sum (candidate 25) 24961 192 32090 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 25) 25153 192 18054 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 25) 25345 192 1017 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 25) 25153 384 19071 := join (a:=25153) (n:=192) (m:=192) (z:=18054) (w:=1017) s131_132 s132_133
private theorem s130_133 : Sum (candidate 25) 24961 576 51161 := join (a:=24961) (n:=192) (m:=384) (z:=32090) (w:=19071) s130_131 s131_133
private theorem s128_133 : Sum (candidate 25) 24577 960 118287 := join (a:=24577) (n:=384) (m:=576) (z:=67126) (w:=51161) s128_130 s130_133
private theorem s133_134 : Sum (candidate 25) 25537 192 (-7127) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 25) 25729 192 (-20525) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 25) 25537 384 (-27652) := join (a:=25537) (n:=192) (m:=192) (z:=(-7127)) (w:=(-20525)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 25) 25921 192 (-31732) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 25) 26113 192 (-47739) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 25) 26305 192 (-61513) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 25) 26113 384 (-109252) := join (a:=26113) (n:=192) (m:=192) (z:=(-47739)) (w:=(-61513)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 25) 25921 576 (-140984) := join (a:=25921) (n:=192) (m:=384) (z:=(-31732)) (w:=(-109252)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 25) 25537 960 (-168636) := join (a:=25537) (n:=384) (m:=576) (z:=(-27652)) (w:=(-140984)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 25) 24577 1920 (-50349) := join (a:=24577) (n:=960) (m:=960) (z:=118287) (w:=(-168636)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 25) 26497 192 (-59687) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 25) 26689 192 (-55895) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 25) 26497 384 (-115582) := join (a:=26497) (n:=192) (m:=192) (z:=(-59687)) (w:=(-55895)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 25) 26881 192 (-20973) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 25) 27073 192 (-9201) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 25) 27265 192 (-15506) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 25) 27073 384 (-24707) := join (a:=27073) (n:=192) (m:=192) (z:=(-9201)) (w:=(-15506)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 25) 26881 576 (-45680) := join (a:=26881) (n:=192) (m:=384) (z:=(-20973)) (w:=(-24707)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 25) 26497 960 (-161262) := join (a:=26497) (n:=384) (m:=576) (z:=(-115582)) (w:=(-45680)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 25) 27457 192 (-7377) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 25) 27649 192 (-14308) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 25) 27841 192 (-1466) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 25) 27649 384 (-15774) := join (a:=27649) (n:=192) (m:=192) (z:=(-14308)) (w:=(-1466)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 25) 27457 576 (-23151) := join (a:=27457) (n:=192) (m:=384) (z:=(-7377)) (w:=(-15774)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 25) 28033 192 4040 := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 25) 28225 192 (-19757) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 25) 28417 192 (-37520) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 25) 28225 384 (-57277) := join (a:=28225) (n:=192) (m:=192) (z:=(-19757)) (w:=(-37520)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 25) 28033 576 (-53237) := join (a:=28033) (n:=192) (m:=384) (z:=4040) (w:=(-57277)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 25) 27457 1152 (-76388) := join (a:=27457) (n:=576) (m:=576) (z:=(-23151)) (w:=(-53237)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 25) 26497 2112 (-237650) := join (a:=26497) (n:=960) (m:=1152) (z:=(-161262)) (w:=(-76388)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 25) 24577 4032 (-287999) := join (a:=24577) (n:=1920) (m:=2112) (z:=(-50349)) (w:=(-237650)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 25) 28609 192 (-20768) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 25) 28801 192 (-20753) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 25) 28609 384 (-41521) := join (a:=28609) (n:=192) (m:=192) (z:=(-20768)) (w:=(-20753)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 25) 28993 192 (-7185) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 25) 29185 192 785 := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 25) 29377 192 (-1582) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 25) 29185 384 (-797) := join (a:=29185) (n:=192) (m:=192) (z:=785) (w:=(-1582)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 25) 28993 576 (-7982) := join (a:=28993) (n:=192) (m:=384) (z:=(-7185)) (w:=(-797)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 25) 28609 960 (-49503) := join (a:=28609) (n:=384) (m:=576) (z:=(-41521)) (w:=(-7982)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 25) 29569 192 (-12539) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 25) 29761 192 (-11842) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 25) 29953 192 (-7535) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 25) 29761 384 (-19377) := join (a:=29761) (n:=192) (m:=192) (z:=(-11842)) (w:=(-7535)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 25) 29569 576 (-31916) := join (a:=29569) (n:=192) (m:=384) (z:=(-12539)) (w:=(-19377)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 25) 30145 192 (-22770) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 25) 30337 192 (-20415) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 25) 30529 192 (-19418) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 25) 30337 384 (-39833) := join (a:=30337) (n:=192) (m:=192) (z:=(-20415)) (w:=(-19418)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 25) 30145 576 (-62603) := join (a:=30145) (n:=192) (m:=384) (z:=(-22770)) (w:=(-39833)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 25) 29569 1152 (-94519) := join (a:=29569) (n:=576) (m:=576) (z:=(-31916)) (w:=(-62603)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 25) 28609 2112 (-144022) := join (a:=28609) (n:=960) (m:=1152) (z:=(-49503)) (w:=(-94519)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 25) 30721 192 (-21760) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 25) 30913 192 (-35482) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 25) 30721 384 (-57242) := join (a:=30721) (n:=192) (m:=192) (z:=(-21760)) (w:=(-35482)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 25) 31105 192 (-31823) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 25) 31297 192 (-27921) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 25) 31489 192 (-33521) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 25) 31297 384 (-61442) := join (a:=31297) (n:=192) (m:=192) (z:=(-27921)) (w:=(-33521)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 25) 31105 576 (-93265) := join (a:=31105) (n:=192) (m:=384) (z:=(-31823)) (w:=(-61442)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 25) 30721 960 (-150507) := join (a:=30721) (n:=384) (m:=576) (z:=(-57242)) (w:=(-93265)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 25) 31681 192 (-19334) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 25) 31873 192 (-4981) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 25) 32065 192 7649 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 25) 31873 384 2668 := join (a:=31873) (n:=192) (m:=192) (z:=(-4981)) (w:=7649) s166_167 s167_168
private theorem s165_168 : Sum (candidate 25) 31681 576 (-16666) := join (a:=31681) (n:=192) (m:=384) (z:=(-19334)) (w:=2668) s165_166 s166_168
private theorem s168_169 : Sum (candidate 25) 32257 192 6508 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 25) 32449 192 (-14284) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 25) 32641 128 (-8914) := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 25) 32449 320 (-23198) := join (a:=32449) (n:=192) (m:=128) (z:=(-14284)) (w:=(-8914)) s169_170 s170_171
private theorem s168_171 : Sum (candidate 25) 32257 512 (-16690) := join (a:=32257) (n:=192) (m:=320) (z:=6508) (w:=(-23198)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 25) 31681 1088 (-33356) := join (a:=31681) (n:=576) (m:=512) (z:=(-16666)) (w:=(-16690)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 25) 30721 2048 (-183863) := join (a:=30721) (n:=960) (m:=1088) (z:=(-150507)) (w:=(-33356)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 25) 28609 4160 (-327885) := join (a:=28609) (n:=2112) (m:=2048) (z:=(-144022)) (w:=(-183863)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 25) 24577 8192 (-615884) := join (a:=24577) (n:=4032) (m:=4160) (z:=(-287999)) (w:=(-327885)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 25) 16321 16448 (-554652) := join (a:=16321) (n:=8256) (m:=8192) (z:=61232) (w:=(-615884)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 25) 1 32768 (-347586) := join (a:=1) (n:=16320) (m:=16448) (z:=207066) (w:=(-554652)) s0_85 s85_171
public theorem bound : Sum (candidate 25) 1 32768 (-347586) := s0_171
end ButheNumeric.Rect.RectHead25Part00
