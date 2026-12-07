module
public import RectOps
namespace ButheNumeric.Rect.RectHead27Part00
private theorem s0_1 : Sum (candidate 27) 1 192 35276 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 27) 193 192 (-67860) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 27) 1 384 (-32584) := join (a:=1) (n:=192) (m:=192) (z:=35276) (w:=(-67860)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 27) 385 192 (-14818) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 27) 577 192 59530 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 27) 769 192 (-80368) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 27) 577 384 (-20838) := join (a:=577) (n:=192) (m:=192) (z:=59530) (w:=(-80368)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 27) 385 576 (-35656) := join (a:=385) (n:=192) (m:=384) (z:=(-14818)) (w:=(-20838)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 27) 1 960 (-68240) := join (a:=1) (n:=384) (m:=576) (z:=(-32584)) (w:=(-35656)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 27) 961 192 120720 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 27) 1153 192 (-144847) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 27) 961 384 (-24127) := join (a:=961) (n:=192) (m:=192) (z:=120720) (w:=(-144847)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 27) 1345 192 115656 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 27) 1537 192 50483 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 27) 1729 192 (-101976) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 27) 1537 384 (-51493) := join (a:=1537) (n:=192) (m:=192) (z:=50483) (w:=(-101976)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 27) 1345 576 64163 := join (a:=1345) (n:=192) (m:=384) (z:=115656) (w:=(-51493)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 27) 961 960 40036 := join (a:=961) (n:=384) (m:=576) (z:=(-24127)) (w:=64163) s5_7 s7_10
private theorem s0_10 : Sum (candidate 27) 1 1920 (-28204) := join (a:=1) (n:=960) (m:=960) (z:=(-68240)) (w:=40036) s0_5 s5_10
private theorem s10_11 : Sum (candidate 27) 1921 192 (-78163) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 27) 2113 192 53447 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 27) 1921 384 (-24716) := join (a:=1921) (n:=192) (m:=192) (z:=(-78163)) (w:=53447) s10_11 s11_12
private theorem s12_13 : Sum (candidate 27) 2305 192 118482 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 27) 2497 192 73742 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 27) 2689 192 (-86628) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 27) 2497 384 (-12886) := join (a:=2497) (n:=192) (m:=192) (z:=73742) (w:=(-86628)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 27) 2305 576 105596 := join (a:=2305) (n:=192) (m:=384) (z:=118482) (w:=(-12886)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 27) 1921 960 80880 := join (a:=1921) (n:=384) (m:=576) (z:=(-24716)) (w:=105596) s10_12 s12_15
private theorem s15_16 : Sum (candidate 27) 2881 192 (-152151) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 27) 3073 192 (-73926) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 27) 3265 192 30880 := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 27) 3073 384 (-43046) := join (a:=3073) (n:=192) (m:=192) (z:=(-73926)) (w:=30880) s16_17 s17_18
private theorem s15_18 : Sum (candidate 27) 2881 576 (-195197) := join (a:=2881) (n:=192) (m:=384) (z:=(-152151)) (w:=(-43046)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 27) 3457 192 171580 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 27) 3649 192 127466 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 27) 3841 192 (-30148) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 27) 3649 384 97318 := join (a:=3649) (n:=192) (m:=192) (z:=127466) (w:=(-30148)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 27) 3457 576 268898 := join (a:=3457) (n:=192) (m:=384) (z:=171580) (w:=97318) s18_19 s19_21
private theorem s15_21 : Sum (candidate 27) 2881 1152 73701 := join (a:=2881) (n:=576) (m:=576) (z:=(-195197)) (w:=268898) s15_18 s18_21
private theorem s10_21 : Sum (candidate 27) 1921 2112 154581 := join (a:=1921) (n:=960) (m:=1152) (z:=80880) (w:=73701) s10_15 s15_21
private theorem s0_21 : Sum (candidate 27) 1 4032 126377 := join (a:=1) (n:=1920) (m:=2112) (z:=(-28204)) (w:=154581) s0_10 s10_21
private theorem s21_22 : Sum (candidate 27) 4033 192 (-88037) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 27) 4225 192 (-30921) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 27) 4033 384 (-118958) := join (a:=4033) (n:=192) (m:=192) (z:=(-88037)) (w:=(-30921)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 27) 4417 192 4529 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 27) 4609 192 (-25460) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 27) 4801 192 (-45000) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 27) 4609 384 (-70460) := join (a:=4609) (n:=192) (m:=192) (z:=(-25460)) (w:=(-45000)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 27) 4417 576 (-65931) := join (a:=4417) (n:=192) (m:=384) (z:=4529) (w:=(-70460)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 27) 4033 960 (-184889) := join (a:=4033) (n:=384) (m:=576) (z:=(-118958)) (w:=(-65931)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 27) 4993 192 (-120530) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 27) 5185 192 (-66925) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 27) 4993 384 (-187455) := join (a:=4993) (n:=192) (m:=192) (z:=(-120530)) (w:=(-66925)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 27) 5377 192 90588 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 27) 5569 192 162987 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 27) 5761 192 74635 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 27) 5569 384 237622 := join (a:=5569) (n:=192) (m:=192) (z:=162987) (w:=74635) s29_30 s30_31
private theorem s28_31 : Sum (candidate 27) 5377 576 328210 := join (a:=5377) (n:=192) (m:=384) (z:=90588) (w:=237622) s28_29 s29_31
private theorem s26_31 : Sum (candidate 27) 4993 960 140755 := join (a:=4993) (n:=384) (m:=576) (z:=(-187455)) (w:=328210) s26_28 s28_31
private theorem s21_31 : Sum (candidate 27) 4033 1920 (-44134) := join (a:=4033) (n:=960) (m:=960) (z:=(-184889)) (w:=140755) s21_26 s26_31
private theorem s31_32 : Sum (candidate 27) 5953 192 37572 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 27) 6145 192 56177 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 27) 5953 384 93749 := join (a:=5953) (n:=192) (m:=192) (z:=37572) (w:=56177) s31_32 s32_33
private theorem s33_34 : Sum (candidate 27) 6337 192 77733 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 27) 6529 192 (-21236) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 27) 6721 192 (-108960) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 27) 6529 384 (-130196) := join (a:=6529) (n:=192) (m:=192) (z:=(-21236)) (w:=(-108960)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 27) 6337 576 (-52463) := join (a:=6337) (n:=192) (m:=384) (z:=77733) (w:=(-130196)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 27) 5953 960 41286 := join (a:=5953) (n:=384) (m:=576) (z:=93749) (w:=(-52463)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 27) 6913 192 (-128756) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 27) 7105 192 (-87400) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 27) 7297 192 (-122487) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 27) 7105 384 (-209887) := join (a:=7105) (n:=192) (m:=192) (z:=(-87400)) (w:=(-122487)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 27) 6913 576 (-338643) := join (a:=6913) (n:=192) (m:=384) (z:=(-128756)) (w:=(-209887)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 27) 7489 192 (-61523) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 27) 7681 192 (-15212) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 27) 7873 192 32812 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 27) 7681 384 17600 := join (a:=7681) (n:=192) (m:=192) (z:=(-15212)) (w:=32812) s40_41 s41_42
private theorem s39_42 : Sum (candidate 27) 7489 576 (-43923) := join (a:=7489) (n:=192) (m:=384) (z:=(-61523)) (w:=17600) s39_40 s40_42
private theorem s36_42 : Sum (candidate 27) 6913 1152 (-382566) := join (a:=6913) (n:=576) (m:=576) (z:=(-338643)) (w:=(-43923)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 27) 5953 2112 (-341280) := join (a:=5953) (n:=960) (m:=1152) (z:=41286) (w:=(-382566)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 27) 4033 4032 (-385414) := join (a:=4033) (n:=1920) (m:=2112) (z:=(-44134)) (w:=(-341280)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 27) 1 8064 (-259037) := join (a:=1) (n:=4032) (m:=4032) (z:=126377) (w:=(-385414)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 27) 8065 192 68316 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 27) 8257 192 68389 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 27) 8065 384 136705 := join (a:=8065) (n:=192) (m:=192) (z:=68316) (w:=68389) s42_43 s43_44
private theorem s44_45 : Sum (candidate 27) 8449 192 93409 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 27) 8641 192 45307 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 27) 8833 192 43215 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 27) 8641 384 88522 := join (a:=8641) (n:=192) (m:=192) (z:=45307) (w:=43215) s45_46 s46_47
private theorem s44_47 : Sum (candidate 27) 8449 576 181931 := join (a:=8449) (n:=192) (m:=384) (z:=93409) (w:=88522) s44_45 s45_47
private theorem s42_47 : Sum (candidate 27) 8065 960 318636 := join (a:=8065) (n:=384) (m:=576) (z:=136705) (w:=181931) s42_44 s44_47
private theorem s47_48 : Sum (candidate 27) 9025 192 30755 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 27) 9217 192 17330 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 27) 9025 384 48085 := join (a:=9025) (n:=192) (m:=192) (z:=30755) (w:=17330) s47_48 s48_49
private theorem s49_50 : Sum (candidate 27) 9409 192 31752 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 27) 9601 192 24960 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 27) 9793 192 (-7752) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 27) 9601 384 17208 := join (a:=9601) (n:=192) (m:=192) (z:=24960) (w:=(-7752)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 27) 9409 576 48960 := join (a:=9409) (n:=192) (m:=384) (z:=31752) (w:=17208) s49_50 s50_52
private theorem s47_52 : Sum (candidate 27) 9025 960 97045 := join (a:=9025) (n:=384) (m:=576) (z:=48085) (w:=48960) s47_49 s49_52
private theorem s42_52 : Sum (candidate 27) 8065 1920 415681 := join (a:=8065) (n:=960) (m:=960) (z:=318636) (w:=97045) s42_47 s47_52
private theorem s52_53 : Sum (candidate 27) 9985 192 15919 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 27) 10177 192 19997 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 27) 9985 384 35916 := join (a:=9985) (n:=192) (m:=192) (z:=15919) (w:=19997) s52_53 s53_54
private theorem s54_55 : Sum (candidate 27) 10369 192 13024 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 27) 10561 192 (-71329) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 27) 10753 192 (-70501) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 27) 10561 384 (-141830) := join (a:=10561) (n:=192) (m:=192) (z:=(-71329)) (w:=(-70501)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 27) 10369 576 (-128806) := join (a:=10369) (n:=192) (m:=384) (z:=13024) (w:=(-141830)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 27) 9985 960 (-92890) := join (a:=9985) (n:=384) (m:=576) (z:=35916) (w:=(-128806)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 27) 10945 192 (-61033) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 27) 11137 192 (-104974) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 27) 11329 192 (-118438) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 27) 11137 384 (-223412) := join (a:=11137) (n:=192) (m:=192) (z:=(-104974)) (w:=(-118438)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 27) 10945 576 (-284445) := join (a:=10945) (n:=192) (m:=384) (z:=(-61033)) (w:=(-223412)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 27) 11521 192 (-62310) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 27) 11713 192 (-959) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 27) 11905 192 47071 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 27) 11713 384 46112 := join (a:=11713) (n:=192) (m:=192) (z:=(-959)) (w:=47071) s61_62 s62_63
private theorem s60_63 : Sum (candidate 27) 11521 576 (-16198) := join (a:=11521) (n:=192) (m:=384) (z:=(-62310)) (w:=46112) s60_61 s61_63
private theorem s57_63 : Sum (candidate 27) 10945 1152 (-300643) := join (a:=10945) (n:=576) (m:=576) (z:=(-284445)) (w:=(-16198)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 27) 9985 2112 (-393533) := join (a:=9985) (n:=960) (m:=1152) (z:=(-92890)) (w:=(-300643)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 27) 8065 4032 22148 := join (a:=8065) (n:=1920) (m:=2112) (z:=415681) (w:=(-393533)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 27) 12097 192 59579 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 27) 12289 192 19698 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 27) 12097 384 79277 := join (a:=12097) (n:=192) (m:=192) (z:=59579) (w:=19698) s63_64 s64_65
private theorem s65_66 : Sum (candidate 27) 12481 192 2845 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 27) 12673 192 (-10442) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 27) 12865 192 (-40692) := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 27) 12673 384 (-51134) := join (a:=12673) (n:=192) (m:=192) (z:=(-10442)) (w:=(-40692)) s66_67 s67_68
private theorem s65_68 : Sum (candidate 27) 12481 576 (-48289) := join (a:=12481) (n:=192) (m:=384) (z:=2845) (w:=(-51134)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 27) 12097 960 30988 := join (a:=12097) (n:=384) (m:=576) (z:=79277) (w:=(-48289)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 27) 13057 192 16243 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 27) 13249 192 29519 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 27) 13441 192 6705 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 27) 13249 384 36224 := join (a:=13249) (n:=192) (m:=192) (z:=29519) (w:=6705) s69_70 s70_71
private theorem s68_71 : Sum (candidate 27) 13057 576 52467 := join (a:=13057) (n:=192) (m:=384) (z:=16243) (w:=36224) s68_69 s69_71
private theorem s71_72 : Sum (candidate 27) 13633 192 11156 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 27) 13825 192 15749 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 27) 14017 192 37975 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 27) 13825 384 53724 := join (a:=13825) (n:=192) (m:=192) (z:=15749) (w:=37975) s72_73 s73_74
private theorem s71_74 : Sum (candidate 27) 13633 576 64880 := join (a:=13633) (n:=192) (m:=384) (z:=11156) (w:=53724) s71_72 s72_74
private theorem s68_74 : Sum (candidate 27) 13057 1152 117347 := join (a:=13057) (n:=576) (m:=576) (z:=52467) (w:=64880) s68_71 s71_74
private theorem s63_74 : Sum (candidate 27) 12097 2112 148335 := join (a:=12097) (n:=960) (m:=1152) (z:=30988) (w:=117347) s63_68 s68_74
private theorem s74_75 : Sum (candidate 27) 14209 192 40048 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 27) 14401 192 66313 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 27) 14209 384 106361 := join (a:=14209) (n:=192) (m:=192) (z:=40048) (w:=66313) s74_75 s75_76
private theorem s76_77 : Sum (candidate 27) 14593 192 67423 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 27) 14785 192 63584 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 27) 14977 192 62419 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 27) 14785 384 126003 := join (a:=14785) (n:=192) (m:=192) (z:=63584) (w:=62419) s77_78 s78_79
private theorem s76_79 : Sum (candidate 27) 14593 576 193426 := join (a:=14593) (n:=192) (m:=384) (z:=67423) (w:=126003) s76_77 s77_79
private theorem s74_79 : Sum (candidate 27) 14209 960 299787 := join (a:=14209) (n:=384) (m:=576) (z:=106361) (w:=193426) s74_76 s76_79
private theorem s79_80 : Sum (candidate 27) 15169 192 58330 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 27) 15361 192 59654 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 27) 15553 192 45436 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 27) 15361 384 105090 := join (a:=15361) (n:=192) (m:=192) (z:=59654) (w:=45436) s80_81 s81_82
private theorem s79_82 : Sum (candidate 27) 15169 576 163420 := join (a:=15169) (n:=192) (m:=384) (z:=58330) (w:=105090) s79_80 s80_82
private theorem s82_83 : Sum (candidate 27) 15745 192 12449 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 27) 15937 192 (-34069) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 27) 16129 192 (-43289) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 27) 15937 384 (-77358) := join (a:=15937) (n:=192) (m:=192) (z:=(-34069)) (w:=(-43289)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 27) 15745 576 (-64909) := join (a:=15745) (n:=192) (m:=384) (z:=12449) (w:=(-77358)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 27) 15169 1152 98511 := join (a:=15169) (n:=576) (m:=576) (z:=163420) (w:=(-64909)) s79_82 s82_85
private theorem s74_85 : Sum (candidate 27) 14209 2112 398298 := join (a:=14209) (n:=960) (m:=1152) (z:=299787) (w:=98511) s74_79 s79_85
private theorem s63_85 : Sum (candidate 27) 12097 4224 546633 := join (a:=12097) (n:=2112) (m:=2112) (z:=148335) (w:=398298) s63_74 s74_85
private theorem s42_85 : Sum (candidate 27) 8065 8256 568781 := join (a:=8065) (n:=4032) (m:=4224) (z:=22148) (w:=546633) s42_63 s63_85
private theorem s0_85 : Sum (candidate 27) 1 16320 309744 := join (a:=1) (n:=8064) (m:=8256) (z:=(-259037)) (w:=568781) s0_42 s42_85
private theorem s85_86 : Sum (candidate 27) 16321 192 (-36544) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 27) 16513 192 (-18640) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 27) 16321 384 (-55184) := join (a:=16321) (n:=192) (m:=192) (z:=(-36544)) (w:=(-18640)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 27) 16705 192 (-47744) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 27) 16897 192 (-60824) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 27) 17089 192 (-80833) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 27) 16897 384 (-141657) := join (a:=16897) (n:=192) (m:=192) (z:=(-60824)) (w:=(-80833)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 27) 16705 576 (-189401) := join (a:=16705) (n:=192) (m:=384) (z:=(-47744)) (w:=(-141657)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 27) 16321 960 (-244585) := join (a:=16321) (n:=384) (m:=576) (z:=(-55184)) (w:=(-189401)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 27) 17281 192 (-78371) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 27) 17473 192 (-80653) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 27) 17281 384 (-159024) := join (a:=17281) (n:=192) (m:=192) (z:=(-78371)) (w:=(-80653)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 27) 17665 192 (-63289) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 27) 17857 192 (-56937) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 27) 18049 192 (-63444) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 27) 17857 384 (-120381) := join (a:=17857) (n:=192) (m:=192) (z:=(-56937)) (w:=(-63444)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 27) 17665 576 (-183670) := join (a:=17665) (n:=192) (m:=384) (z:=(-63289)) (w:=(-120381)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 27) 17281 960 (-342694) := join (a:=17281) (n:=384) (m:=576) (z:=(-159024)) (w:=(-183670)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 27) 16321 1920 (-587279) := join (a:=16321) (n:=960) (m:=960) (z:=(-244585)) (w:=(-342694)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 27) 18241 192 (-63971) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 27) 18433 192 (-49635) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 27) 18241 384 (-113606) := join (a:=18241) (n:=192) (m:=192) (z:=(-63971)) (w:=(-49635)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 27) 18625 192 (-42418) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 27) 18817 192 (-52247) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 27) 19009 192 (-41846) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 27) 18817 384 (-94093) := join (a:=18817) (n:=192) (m:=192) (z:=(-52247)) (w:=(-41846)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 27) 18625 576 (-136511) := join (a:=18625) (n:=192) (m:=384) (z:=(-42418)) (w:=(-94093)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 27) 18241 960 (-250117) := join (a:=18241) (n:=384) (m:=576) (z:=(-113606)) (w:=(-136511)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 27) 19201 192 (-23828) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 27) 19393 192 6190 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 27) 19585 192 21692 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 27) 19393 384 27882 := join (a:=19393) (n:=192) (m:=192) (z:=6190) (w:=21692) s101_102 s102_103
private theorem s100_103 : Sum (candidate 27) 19201 576 4054 := join (a:=19201) (n:=192) (m:=384) (z:=(-23828)) (w:=27882) s100_101 s101_103
private theorem s103_104 : Sum (candidate 27) 19777 192 33916 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 27) 19969 192 66083 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 27) 20161 192 60356 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 27) 19969 384 126439 := join (a:=19969) (n:=192) (m:=192) (z:=66083) (w:=60356) s104_105 s105_106
private theorem s103_106 : Sum (candidate 27) 19777 576 160355 := join (a:=19777) (n:=192) (m:=384) (z:=33916) (w:=126439) s103_104 s104_106
private theorem s100_106 : Sum (candidate 27) 19201 1152 164409 := join (a:=19201) (n:=576) (m:=576) (z:=4054) (w:=160355) s100_103 s103_106
private theorem s95_106 : Sum (candidate 27) 18241 2112 (-85708) := join (a:=18241) (n:=960) (m:=1152) (z:=(-250117)) (w:=164409) s95_100 s100_106
private theorem s85_106 : Sum (candidate 27) 16321 4032 (-672987) := join (a:=16321) (n:=1920) (m:=2112) (z:=(-587279)) (w:=(-85708)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 27) 20353 192 72930 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 27) 20545 192 93868 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 27) 20353 384 166798 := join (a:=20353) (n:=192) (m:=192) (z:=72930) (w:=93868) s106_107 s107_108
private theorem s108_109 : Sum (candidate 27) 20737 192 86590 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 27) 20929 192 73005 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 27) 21121 192 61015 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 27) 20929 384 134020 := join (a:=20929) (n:=192) (m:=192) (z:=73005) (w:=61015) s109_110 s110_111
private theorem s108_111 : Sum (candidate 27) 20737 576 220610 := join (a:=20737) (n:=192) (m:=384) (z:=86590) (w:=134020) s108_109 s109_111
private theorem s106_111 : Sum (candidate 27) 20353 960 387408 := join (a:=20353) (n:=384) (m:=576) (z:=166798) (w:=220610) s106_108 s108_111
private theorem s111_112 : Sum (candidate 27) 21313 192 48462 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 27) 21505 192 18839 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 27) 21697 192 25843 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 27) 21505 384 44682 := join (a:=21505) (n:=192) (m:=192) (z:=18839) (w:=25843) s112_113 s113_114
private theorem s111_114 : Sum (candidate 27) 21313 576 93144 := join (a:=21313) (n:=192) (m:=384) (z:=48462) (w:=44682) s111_112 s112_114
private theorem s114_115 : Sum (candidate 27) 21889 192 30059 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 27) 22081 192 26784 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 27) 22273 192 35770 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 27) 22081 384 62554 := join (a:=22081) (n:=192) (m:=192) (z:=26784) (w:=35770) s115_116 s116_117
private theorem s114_117 : Sum (candidate 27) 21889 576 92613 := join (a:=21889) (n:=192) (m:=384) (z:=30059) (w:=62554) s114_115 s115_117
private theorem s111_117 : Sum (candidate 27) 21313 1152 185757 := join (a:=21313) (n:=576) (m:=576) (z:=93144) (w:=92613) s111_114 s114_117
private theorem s106_117 : Sum (candidate 27) 20353 2112 573165 := join (a:=20353) (n:=960) (m:=1152) (z:=387408) (w:=185757) s106_111 s111_117
private theorem s117_118 : Sum (candidate 27) 22465 192 26275 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 27) 22657 192 30461 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 27) 22465 384 56736 := join (a:=22465) (n:=192) (m:=192) (z:=26275) (w:=30461) s117_118 s118_119
private theorem s119_120 : Sum (candidate 27) 22849 192 33874 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 27) 23041 192 30047 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 27) 23233 192 23269 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 27) 23041 384 53316 := join (a:=23041) (n:=192) (m:=192) (z:=30047) (w:=23269) s120_121 s121_122
private theorem s119_122 : Sum (candidate 27) 22849 576 87190 := join (a:=22849) (n:=192) (m:=384) (z:=33874) (w:=53316) s119_120 s120_122
private theorem s117_122 : Sum (candidate 27) 22465 960 143926 := join (a:=22465) (n:=384) (m:=576) (z:=56736) (w:=87190) s117_119 s119_122
private theorem s122_123 : Sum (candidate 27) 23425 192 4452 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 27) 23617 192 (-6310) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 27) 23809 192 (-19823) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 27) 23617 384 (-26133) := join (a:=23617) (n:=192) (m:=192) (z:=(-6310)) (w:=(-19823)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 27) 23425 576 (-21681) := join (a:=23425) (n:=192) (m:=384) (z:=4452) (w:=(-26133)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 27) 24001 192 (-32284) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 27) 24193 192 (-49437) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 27) 24385 192 (-62230) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 27) 24193 384 (-111667) := join (a:=24193) (n:=192) (m:=192) (z:=(-49437)) (w:=(-62230)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 27) 24001 576 (-143951) := join (a:=24001) (n:=192) (m:=384) (z:=(-32284)) (w:=(-111667)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 27) 23425 1152 (-165632) := join (a:=23425) (n:=576) (m:=576) (z:=(-21681)) (w:=(-143951)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 27) 22465 2112 (-21706) := join (a:=22465) (n:=960) (m:=1152) (z:=143926) (w:=(-165632)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 27) 20353 4224 551459 := join (a:=20353) (n:=2112) (m:=2112) (z:=573165) (w:=(-21706)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 27) 16321 8256 (-121528) := join (a:=16321) (n:=4032) (m:=4224) (z:=(-672987)) (w:=551459) s85_106 s106_128
private theorem s128_129 : Sum (candidate 27) 24577 192 (-61884) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 27) 24769 192 (-40475) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 27) 24577 384 (-102359) := join (a:=24577) (n:=192) (m:=192) (z:=(-61884)) (w:=(-40475)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 27) 24961 192 (-14615) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 27) 25153 192 (-12224) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 27) 25345 192 (-11667) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 27) 25153 384 (-23891) := join (a:=25153) (n:=192) (m:=192) (z:=(-12224)) (w:=(-11667)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 27) 24961 576 (-38506) := join (a:=24961) (n:=192) (m:=384) (z:=(-14615)) (w:=(-23891)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 27) 24577 960 (-140865) := join (a:=24577) (n:=384) (m:=576) (z:=(-102359)) (w:=(-38506)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 27) 25537 192 (-11251) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 27) 25729 192 (-6884) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 27) 25537 384 (-18135) := join (a:=25537) (n:=192) (m:=192) (z:=(-11251)) (w:=(-6884)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 27) 25921 192 6408 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 27) 26113 192 (-17905) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 27) 26305 192 (-37429) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 27) 26113 384 (-55334) := join (a:=26113) (n:=192) (m:=192) (z:=(-17905)) (w:=(-37429)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 27) 25921 576 (-48926) := join (a:=25921) (n:=192) (m:=384) (z:=6408) (w:=(-55334)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 27) 25537 960 (-67061) := join (a:=25537) (n:=384) (m:=576) (z:=(-18135)) (w:=(-48926)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 27) 24577 1920 (-207926) := join (a:=24577) (n:=960) (m:=960) (z:=(-140865)) (w:=(-67061)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 27) 26497 192 (-20145) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 27) 26689 192 (-19607) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 27) 26497 384 (-39752) := join (a:=26497) (n:=192) (m:=192) (z:=(-20145)) (w:=(-19607)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 27) 26881 192 (-4611) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 27) 27073 192 1301 := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 27) 27265 192 (-4145) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 27) 27073 384 (-2844) := join (a:=27073) (n:=192) (m:=192) (z:=1301) (w:=(-4145)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 27) 26881 576 (-7455) := join (a:=26881) (n:=192) (m:=384) (z:=(-4611)) (w:=(-2844)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 27) 26497 960 (-47207) := join (a:=26497) (n:=384) (m:=576) (z:=(-39752)) (w:=(-7455)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 27) 27457 192 (-17514) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 27) 27649 192 (-4002) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 27) 27841 192 (-20586) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 27) 27649 384 (-24588) := join (a:=27649) (n:=192) (m:=192) (z:=(-4002)) (w:=(-20586)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 27) 27457 576 (-42102) := join (a:=27457) (n:=192) (m:=384) (z:=(-17514)) (w:=(-24588)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 27) 28033 192 (-20820) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 27) 28225 192 (-19021) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 27) 28417 192 (-21152) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 27) 28225 384 (-40173) := join (a:=28225) (n:=192) (m:=192) (z:=(-19021)) (w:=(-21152)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 27) 28033 576 (-60993) := join (a:=28033) (n:=192) (m:=384) (z:=(-20820)) (w:=(-40173)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 27) 27457 1152 (-103095) := join (a:=27457) (n:=576) (m:=576) (z:=(-42102)) (w:=(-60993)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 27) 26497 2112 (-150302) := join (a:=26497) (n:=960) (m:=1152) (z:=(-47207)) (w:=(-103095)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 27) 24577 4032 (-358228) := join (a:=24577) (n:=1920) (m:=2112) (z:=(-207926)) (w:=(-150302)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 27) 28609 192 (-34773) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 27) 28801 192 (-31205) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 27) 28609 384 (-65978) := join (a:=28609) (n:=192) (m:=192) (z:=(-34773)) (w:=(-31205)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 27) 28993 192 (-29515) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 27) 29185 192 (-32061) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 27) 29377 192 (-14387) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 27) 29185 384 (-46448) := join (a:=29185) (n:=192) (m:=192) (z:=(-32061)) (w:=(-14387)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 27) 28993 576 (-75963) := join (a:=28993) (n:=192) (m:=384) (z:=(-29515)) (w:=(-46448)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 27) 28609 960 (-141941) := join (a:=28609) (n:=384) (m:=576) (z:=(-65978)) (w:=(-75963)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 27) 29569 192 345 := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 27) 29761 192 10091 := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 27) 29953 192 (-6426) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 27) 29761 384 3665 := join (a:=29761) (n:=192) (m:=192) (z:=10091) (w:=(-6426)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 27) 29569 576 4010 := join (a:=29569) (n:=192) (m:=384) (z:=345) (w:=3665) s154_155 s155_157
private theorem s157_158 : Sum (candidate 27) 30145 192 (-13547) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 27) 30337 192 (-18064) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 27) 30529 192 (-6553) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 27) 30337 384 (-24617) := join (a:=30337) (n:=192) (m:=192) (z:=(-18064)) (w:=(-6553)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 27) 30145 576 (-38164) := join (a:=30145) (n:=192) (m:=384) (z:=(-13547)) (w:=(-24617)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 27) 29569 1152 (-34154) := join (a:=29569) (n:=576) (m:=576) (z:=4010) (w:=(-38164)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 27) 28609 2112 (-176095) := join (a:=28609) (n:=960) (m:=1152) (z:=(-141941)) (w:=(-34154)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 27) 30721 192 (-23442) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 27) 30913 192 (-29772) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 27) 30721 384 (-53214) := join (a:=30721) (n:=192) (m:=192) (z:=(-23442)) (w:=(-29772)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 27) 31105 192 (-29842) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 27) 31297 192 (-10356) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 27) 31489 192 (-3935) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 27) 31297 384 (-14291) := join (a:=31297) (n:=192) (m:=192) (z:=(-10356)) (w:=(-3935)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 27) 31105 576 (-44133) := join (a:=31105) (n:=192) (m:=384) (z:=(-29842)) (w:=(-14291)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 27) 30721 960 (-97347) := join (a:=30721) (n:=384) (m:=576) (z:=(-53214)) (w:=(-44133)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 27) 31681 192 (-9421) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 27) 31873 192 10152 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 27) 32065 192 12762 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 27) 31873 384 22914 := join (a:=31873) (n:=192) (m:=192) (z:=10152) (w:=12762) s166_167 s167_168
private theorem s165_168 : Sum (candidate 27) 31681 576 13493 := join (a:=31681) (n:=192) (m:=384) (z:=(-9421)) (w:=22914) s165_166 s166_168
private theorem s168_169 : Sum (candidate 27) 32257 192 3754 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 27) 32449 192 (-6486) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 27) 32641 128 2232 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 27) 32449 320 (-4254) := join (a:=32449) (n:=192) (m:=128) (z:=(-6486)) (w:=2232) s169_170 s170_171
private theorem s168_171 : Sum (candidate 27) 32257 512 (-500) := join (a:=32257) (n:=192) (m:=320) (z:=3754) (w:=(-4254)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 27) 31681 1088 12993 := join (a:=31681) (n:=576) (m:=512) (z:=13493) (w:=(-500)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 27) 30721 2048 (-84354) := join (a:=30721) (n:=960) (m:=1088) (z:=(-97347)) (w:=12993) s160_165 s165_171
private theorem s149_171 : Sum (candidate 27) 28609 4160 (-260449) := join (a:=28609) (n:=2112) (m:=2048) (z:=(-176095)) (w:=(-84354)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 27) 24577 8192 (-618677) := join (a:=24577) (n:=4032) (m:=4160) (z:=(-358228)) (w:=(-260449)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 27) 16321 16448 (-740205) := join (a:=16321) (n:=8256) (m:=8192) (z:=(-121528)) (w:=(-618677)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 27) 1 32768 (-430461) := join (a:=1) (n:=16320) (m:=16448) (z:=309744) (w:=(-740205)) s0_85 s85_171
public theorem bound : Sum (candidate 27) 1 32768 (-430461) := s0_171
end ButheNumeric.Rect.RectHead27Part00
