module
public import RectOps
namespace ButheNumeric.Rect.RectHead9Part01
private theorem s0_1 : Sum (candidate 9) 32769 192 (-64861) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 9) 32961 192 (-49017) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 9) 32769 384 (-113878) := join (a:=32769) (n:=192) (m:=192) (z:=(-64861)) (w:=(-49017)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 9) 33153 192 (-66925) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 9) 33345 192 (-85604) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 9) 33537 192 (-107394) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 9) 33345 384 (-192998) := join (a:=33345) (n:=192) (m:=192) (z:=(-85604)) (w:=(-107394)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 9) 33153 576 (-259923) := join (a:=33153) (n:=192) (m:=384) (z:=(-66925)) (w:=(-192998)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 9) 32769 960 (-373801) := join (a:=32769) (n:=384) (m:=576) (z:=(-113878)) (w:=(-259923)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 9) 33729 192 (-113468) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 9) 33921 192 (-111398) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 9) 33729 384 (-224866) := join (a:=33729) (n:=192) (m:=192) (z:=(-113468)) (w:=(-111398)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 9) 34113 192 (-122173) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 9) 34305 192 (-119382) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 9) 34497 192 (-101870) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 9) 34305 384 (-221252) := join (a:=34305) (n:=192) (m:=192) (z:=(-119382)) (w:=(-101870)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 9) 34113 576 (-343425) := join (a:=34113) (n:=192) (m:=384) (z:=(-122173)) (w:=(-221252)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 9) 33729 960 (-568291) := join (a:=33729) (n:=384) (m:=576) (z:=(-224866)) (w:=(-343425)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 9) 32769 1920 (-942092) := join (a:=32769) (n:=960) (m:=960) (z:=(-373801)) (w:=(-568291)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 9) 34689 192 (-70482) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 9) 34881 192 (-44243) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 9) 34689 384 (-114725) := join (a:=34689) (n:=192) (m:=192) (z:=(-70482)) (w:=(-44243)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 9) 35073 192 (-22217) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 9) 35265 192 (-6653) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 9) 35457 192 8980 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 9) 35265 384 2327 := join (a:=35265) (n:=192) (m:=192) (z:=(-6653)) (w:=8980) s13_14 s14_15
private theorem s12_15 : Sum (candidate 9) 35073 576 (-19890) := join (a:=35073) (n:=192) (m:=384) (z:=(-22217)) (w:=2327) s12_13 s13_15
private theorem s10_15 : Sum (candidate 9) 34689 960 (-134615) := join (a:=34689) (n:=384) (m:=576) (z:=(-114725)) (w:=(-19890)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 9) 35649 192 30744 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 9) 35841 192 38634 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 9) 36033 192 55307 := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 9) 35841 384 93941 := join (a:=35841) (n:=192) (m:=192) (z:=38634) (w:=55307) s16_17 s17_18
private theorem s15_18 : Sum (candidate 9) 35649 576 124685 := join (a:=35649) (n:=192) (m:=384) (z:=30744) (w:=93941) s15_16 s16_18
private theorem s18_19 : Sum (candidate 9) 36225 192 74649 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 9) 36417 192 63284 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 9) 36609 192 53047 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 9) 36417 384 116331 := join (a:=36417) (n:=192) (m:=192) (z:=63284) (w:=53047) s19_20 s20_21
private theorem s18_21 : Sum (candidate 9) 36225 576 190980 := join (a:=36225) (n:=192) (m:=384) (z:=74649) (w:=116331) s18_19 s19_21
private theorem s15_21 : Sum (candidate 9) 35649 1152 315665 := join (a:=35649) (n:=576) (m:=576) (z:=124685) (w:=190980) s15_18 s18_21
private theorem s10_21 : Sum (candidate 9) 34689 2112 181050 := join (a:=34689) (n:=960) (m:=1152) (z:=(-134615)) (w:=315665) s10_15 s15_21
private theorem s0_21 : Sum (candidate 9) 32769 4032 (-761042) := join (a:=32769) (n:=1920) (m:=2112) (z:=(-942092)) (w:=181050) s0_10 s10_21
private theorem s21_22 : Sum (candidate 9) 36801 192 32665 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 9) 36993 192 27860 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 9) 36801 384 60525 := join (a:=36801) (n:=192) (m:=192) (z:=32665) (w:=27860) s21_22 s22_23
private theorem s23_24 : Sum (candidate 9) 37185 192 9620 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 9) 37377 192 6370 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 9) 37569 192 330 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 9) 37377 384 6700 := join (a:=37377) (n:=192) (m:=192) (z:=6370) (w:=330) s24_25 s25_26
private theorem s23_26 : Sum (candidate 9) 37185 576 16320 := join (a:=37185) (n:=192) (m:=384) (z:=9620) (w:=6700) s23_24 s24_26
private theorem s21_26 : Sum (candidate 9) 36801 960 76845 := join (a:=36801) (n:=384) (m:=576) (z:=60525) (w:=16320) s21_23 s23_26
private theorem s26_27 : Sum (candidate 9) 37761 192 4397 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 9) 37953 192 2303 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 9) 37761 384 6700 := join (a:=37761) (n:=192) (m:=192) (z:=4397) (w:=2303) s26_27 s27_28
private theorem s28_29 : Sum (candidate 9) 38145 192 (-12433) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 9) 38337 192 (-14857) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 9) 38529 192 (-30286) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 9) 38337 384 (-45143) := join (a:=38337) (n:=192) (m:=192) (z:=(-14857)) (w:=(-30286)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 9) 38145 576 (-57576) := join (a:=38145) (n:=192) (m:=384) (z:=(-12433)) (w:=(-45143)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 9) 37761 960 (-50876) := join (a:=37761) (n:=384) (m:=576) (z:=6700) (w:=(-57576)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 9) 36801 1920 25969 := join (a:=36801) (n:=960) (m:=960) (z:=76845) (w:=(-50876)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 9) 38721 192 (-38857) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 9) 38913 192 (-48412) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 9) 38721 384 (-87269) := join (a:=38721) (n:=192) (m:=192) (z:=(-38857)) (w:=(-48412)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 9) 39105 192 (-19439) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 9) 39297 192 2528 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 9) 39489 192 36819 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 9) 39297 384 39347 := join (a:=39297) (n:=192) (m:=192) (z:=2528) (w:=36819) s34_35 s35_36
private theorem s33_36 : Sum (candidate 9) 39105 576 19908 := join (a:=39105) (n:=192) (m:=384) (z:=(-19439)) (w:=39347) s33_34 s34_36
private theorem s31_36 : Sum (candidate 9) 38721 960 (-67361) := join (a:=38721) (n:=384) (m:=576) (z:=(-87269)) (w:=19908) s31_33 s33_36
private theorem s36_37 : Sum (candidate 9) 39681 192 35152 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 9) 39873 192 31231 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 9) 40065 192 28962 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 9) 39873 384 60193 := join (a:=39873) (n:=192) (m:=192) (z:=31231) (w:=28962) s37_38 s38_39
private theorem s36_39 : Sum (candidate 9) 39681 576 95345 := join (a:=39681) (n:=192) (m:=384) (z:=35152) (w:=60193) s36_37 s37_39
private theorem s39_40 : Sum (candidate 9) 40257 192 23618 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 9) 40449 192 11527 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 9) 40641 192 1012 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 9) 40449 384 12539 := join (a:=40449) (n:=192) (m:=192) (z:=11527) (w:=1012) s40_41 s41_42
private theorem s39_42 : Sum (candidate 9) 40257 576 36157 := join (a:=40257) (n:=192) (m:=384) (z:=23618) (w:=12539) s39_40 s40_42
private theorem s36_42 : Sum (candidate 9) 39681 1152 131502 := join (a:=39681) (n:=576) (m:=576) (z:=95345) (w:=36157) s36_39 s39_42
private theorem s31_42 : Sum (candidate 9) 38721 2112 64141 := join (a:=38721) (n:=960) (m:=1152) (z:=(-67361)) (w:=131502) s31_36 s36_42
private theorem s21_42 : Sum (candidate 9) 36801 4032 90110 := join (a:=36801) (n:=1920) (m:=2112) (z:=25969) (w:=64141) s21_31 s31_42
private theorem s0_42 : Sum (candidate 9) 32769 8064 (-670932) := join (a:=32769) (n:=4032) (m:=4032) (z:=(-761042)) (w:=90110) s0_21 s21_42
private theorem s42_43 : Sum (candidate 9) 40833 192 (-12609) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 9) 41025 192 8406 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 9) 40833 384 (-4203) := join (a:=40833) (n:=192) (m:=192) (z:=(-12609)) (w:=8406) s42_43 s43_44
private theorem s44_45 : Sum (candidate 9) 41217 192 25752 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 9) 41409 192 16332 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 9) 41601 192 2039 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 9) 41409 384 18371 := join (a:=41409) (n:=192) (m:=192) (z:=16332) (w:=2039) s45_46 s46_47
private theorem s44_47 : Sum (candidate 9) 41217 576 44123 := join (a:=41217) (n:=192) (m:=384) (z:=25752) (w:=18371) s44_45 s45_47
private theorem s42_47 : Sum (candidate 9) 40833 960 39920 := join (a:=40833) (n:=384) (m:=576) (z:=(-4203)) (w:=44123) s42_44 s44_47
private theorem s47_48 : Sum (candidate 9) 41793 192 22810 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 9) 41985 192 38666 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 9) 41793 384 61476 := join (a:=41793) (n:=192) (m:=192) (z:=22810) (w:=38666) s47_48 s48_49
private theorem s49_50 : Sum (candidate 9) 42177 192 39223 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 9) 42369 192 33470 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 9) 42561 192 37187 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 9) 42369 384 70657 := join (a:=42369) (n:=192) (m:=192) (z:=33470) (w:=37187) s50_51 s51_52
private theorem s49_52 : Sum (candidate 9) 42177 576 109880 := join (a:=42177) (n:=192) (m:=384) (z:=39223) (w:=70657) s49_50 s50_52
private theorem s47_52 : Sum (candidate 9) 41793 960 171356 := join (a:=41793) (n:=384) (m:=576) (z:=61476) (w:=109880) s47_49 s49_52
private theorem s42_52 : Sum (candidate 9) 40833 1920 211276 := join (a:=40833) (n:=960) (m:=960) (z:=39920) (w:=171356) s42_47 s47_52
private theorem s52_53 : Sum (candidate 9) 42753 192 37694 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 9) 42945 192 42763 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 9) 42753 384 80457 := join (a:=42753) (n:=192) (m:=192) (z:=37694) (w:=42763) s52_53 s53_54
private theorem s54_55 : Sum (candidate 9) 43137 192 54064 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 9) 43329 192 60216 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 9) 43521 192 76078 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 9) 43329 384 136294 := join (a:=43329) (n:=192) (m:=192) (z:=60216) (w:=76078) s55_56 s56_57
private theorem s54_57 : Sum (candidate 9) 43137 576 190358 := join (a:=43137) (n:=192) (m:=384) (z:=54064) (w:=136294) s54_55 s55_57
private theorem s52_57 : Sum (candidate 9) 42753 960 270815 := join (a:=42753) (n:=384) (m:=576) (z:=80457) (w:=190358) s52_54 s54_57
private theorem s57_58 : Sum (candidate 9) 43713 192 80009 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 9) 43905 192 65211 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 9) 44097 192 62086 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 9) 43905 384 127297 := join (a:=43905) (n:=192) (m:=192) (z:=65211) (w:=62086) s58_59 s59_60
private theorem s57_60 : Sum (candidate 9) 43713 576 207306 := join (a:=43713) (n:=192) (m:=384) (z:=80009) (w:=127297) s57_58 s58_60
private theorem s60_61 : Sum (candidate 9) 44289 192 67530 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 9) 44481 192 56714 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 9) 44673 192 69766 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 9) 44481 384 126480 := join (a:=44481) (n:=192) (m:=192) (z:=56714) (w:=69766) s61_62 s62_63
private theorem s60_63 : Sum (candidate 9) 44289 576 194010 := join (a:=44289) (n:=192) (m:=384) (z:=67530) (w:=126480) s60_61 s61_63
private theorem s57_63 : Sum (candidate 9) 43713 1152 401316 := join (a:=43713) (n:=576) (m:=576) (z:=207306) (w:=194010) s57_60 s60_63
private theorem s52_63 : Sum (candidate 9) 42753 2112 672131 := join (a:=42753) (n:=960) (m:=1152) (z:=270815) (w:=401316) s52_57 s57_63
private theorem s42_63 : Sum (candidate 9) 40833 4032 883407 := join (a:=40833) (n:=1920) (m:=2112) (z:=211276) (w:=672131) s42_52 s52_63
private theorem s63_64 : Sum (candidate 9) 44865 192 55655 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 9) 45057 192 61312 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 9) 44865 384 116967 := join (a:=44865) (n:=192) (m:=192) (z:=55655) (w:=61312) s63_64 s64_65
private theorem s65_66 : Sum (candidate 9) 45249 192 64511 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 9) 45441 192 71866 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 9) 45633 192 53205 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 9) 45441 384 125071 := join (a:=45441) (n:=192) (m:=192) (z:=71866) (w:=53205) s66_67 s67_68
private theorem s65_68 : Sum (candidate 9) 45249 576 189582 := join (a:=45249) (n:=192) (m:=384) (z:=64511) (w:=125071) s65_66 s66_68
private theorem s63_68 : Sum (candidate 9) 44865 960 306549 := join (a:=44865) (n:=384) (m:=576) (z:=116967) (w:=189582) s63_65 s65_68
private theorem s68_69 : Sum (candidate 9) 45825 192 53441 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 9) 46017 192 60341 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 9) 46209 192 57873 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 9) 46017 384 118214 := join (a:=46017) (n:=192) (m:=192) (z:=60341) (w:=57873) s69_70 s70_71
private theorem s68_71 : Sum (candidate 9) 45825 576 171655 := join (a:=45825) (n:=192) (m:=384) (z:=53441) (w:=118214) s68_69 s69_71
private theorem s71_72 : Sum (candidate 9) 46401 192 61444 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 9) 46593 192 58486 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 9) 46785 192 49882 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 9) 46593 384 108368 := join (a:=46593) (n:=192) (m:=192) (z:=58486) (w:=49882) s72_73 s73_74
private theorem s71_74 : Sum (candidate 9) 46401 576 169812 := join (a:=46401) (n:=192) (m:=384) (z:=61444) (w:=108368) s71_72 s72_74
private theorem s68_74 : Sum (candidate 9) 45825 1152 341467 := join (a:=45825) (n:=576) (m:=576) (z:=171655) (w:=169812) s68_71 s71_74
private theorem s63_74 : Sum (candidate 9) 44865 2112 648016 := join (a:=44865) (n:=960) (m:=1152) (z:=306549) (w:=341467) s63_68 s68_74
private theorem s74_75 : Sum (candidate 9) 46977 192 37092 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 9) 47169 192 26356 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 9) 46977 384 63448 := join (a:=46977) (n:=192) (m:=192) (z:=37092) (w:=26356) s74_75 s75_76
private theorem s76_77 : Sum (candidate 9) 47361 192 15599 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 9) 47553 192 5661 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 9) 47745 192 (-13277) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 9) 47553 384 (-7616) := join (a:=47553) (n:=192) (m:=192) (z:=5661) (w:=(-13277)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 9) 47361 576 7983 := join (a:=47361) (n:=192) (m:=384) (z:=15599) (w:=(-7616)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 9) 46977 960 71431 := join (a:=46977) (n:=384) (m:=576) (z:=63448) (w:=7983) s74_76 s76_79
private theorem s79_80 : Sum (candidate 9) 47937 192 (-35838) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 9) 48129 192 (-42054) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 9) 48321 192 (-37659) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 9) 48129 384 (-79713) := join (a:=48129) (n:=192) (m:=192) (z:=(-42054)) (w:=(-37659)) s80_81 s81_82
private theorem s79_82 : Sum (candidate 9) 47937 576 (-115551) := join (a:=47937) (n:=192) (m:=384) (z:=(-35838)) (w:=(-79713)) s79_80 s80_82
private theorem s82_83 : Sum (candidate 9) 48513 192 (-38279) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 9) 48705 192 (-50760) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 9) 48897 192 (-36401) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 9) 48705 384 (-87161) := join (a:=48705) (n:=192) (m:=192) (z:=(-50760)) (w:=(-36401)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 9) 48513 576 (-125440) := join (a:=48513) (n:=192) (m:=384) (z:=(-38279)) (w:=(-87161)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 9) 47937 1152 (-240991) := join (a:=47937) (n:=576) (m:=576) (z:=(-115551)) (w:=(-125440)) s79_82 s82_85
private theorem s74_85 : Sum (candidate 9) 46977 2112 (-169560) := join (a:=46977) (n:=960) (m:=1152) (z:=71431) (w:=(-240991)) s74_79 s79_85
private theorem s63_85 : Sum (candidate 9) 44865 4224 478456 := join (a:=44865) (n:=2112) (m:=2112) (z:=648016) (w:=(-169560)) s63_74 s74_85
private theorem s42_85 : Sum (candidate 9) 40833 8256 1361863 := join (a:=40833) (n:=4032) (m:=4224) (z:=883407) (w:=478456) s42_63 s63_85
private theorem s0_85 : Sum (candidate 9) 32769 16320 690931 := join (a:=32769) (n:=8064) (m:=8256) (z:=(-670932)) (w:=1361863) s0_42 s42_85
private theorem s85_86 : Sum (candidate 9) 49089 192 (-32980) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 9) 49281 192 (-41507) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 9) 49089 384 (-74487) := join (a:=49089) (n:=192) (m:=192) (z:=(-32980)) (w:=(-41507)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 9) 49473 192 (-36167) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 9) 49665 192 (-19240) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 9) 49857 192 (-7997) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 9) 49665 384 (-27237) := join (a:=49665) (n:=192) (m:=192) (z:=(-19240)) (w:=(-7997)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 9) 49473 576 (-63404) := join (a:=49473) (n:=192) (m:=384) (z:=(-36167)) (w:=(-27237)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 9) 49089 960 (-137891) := join (a:=49089) (n:=384) (m:=576) (z:=(-74487)) (w:=(-63404)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 9) 50049 192 (-30613) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 9) 50241 192 (-45356) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 9) 50049 384 (-75969) := join (a:=50049) (n:=192) (m:=192) (z:=(-30613)) (w:=(-45356)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 9) 50433 192 (-52678) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 9) 50625 192 (-53967) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 9) 50817 192 (-61241) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 9) 50625 384 (-115208) := join (a:=50625) (n:=192) (m:=192) (z:=(-53967)) (w:=(-61241)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 9) 50433 576 (-167886) := join (a:=50433) (n:=192) (m:=384) (z:=(-52678)) (w:=(-115208)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 9) 50049 960 (-243855) := join (a:=50049) (n:=384) (m:=576) (z:=(-75969)) (w:=(-167886)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 9) 49089 1920 (-381746) := join (a:=49089) (n:=960) (m:=960) (z:=(-137891)) (w:=(-243855)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 9) 51009 192 (-64275) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 9) 51201 192 (-71545) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 9) 51009 384 (-135820) := join (a:=51009) (n:=192) (m:=192) (z:=(-64275)) (w:=(-71545)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 9) 51393 192 (-89293) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 9) 51585 192 (-77461) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 9) 51777 192 (-74012) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 9) 51585 384 (-151473) := join (a:=51585) (n:=192) (m:=192) (z:=(-77461)) (w:=(-74012)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 9) 51393 576 (-240766) := join (a:=51393) (n:=192) (m:=384) (z:=(-89293)) (w:=(-151473)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 9) 51009 960 (-376586) := join (a:=51009) (n:=384) (m:=576) (z:=(-135820)) (w:=(-240766)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 9) 51969 192 (-82679) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 9) 52161 192 (-80706) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 9) 52353 192 (-76307) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 9) 52161 384 (-157013) := join (a:=52161) (n:=192) (m:=192) (z:=(-80706)) (w:=(-76307)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 9) 51969 576 (-239692) := join (a:=51969) (n:=192) (m:=384) (z:=(-82679)) (w:=(-157013)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 9) 52545 192 (-88255) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 9) 52737 192 (-79019) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 9) 52929 192 (-68617) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 9) 52737 384 (-147636) := join (a:=52737) (n:=192) (m:=192) (z:=(-79019)) (w:=(-68617)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 9) 52545 576 (-235891) := join (a:=52545) (n:=192) (m:=384) (z:=(-88255)) (w:=(-147636)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 9) 51969 1152 (-475583) := join (a:=51969) (n:=576) (m:=576) (z:=(-239692)) (w:=(-235891)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 9) 51009 2112 (-852169) := join (a:=51009) (n:=960) (m:=1152) (z:=(-376586)) (w:=(-475583)) s95_100 s100_106
private theorem s85_106 : Sum (candidate 9) 49089 4032 (-1233915) := join (a:=49089) (n:=1920) (m:=2112) (z:=(-381746)) (w:=(-852169)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 9) 53121 192 (-64489) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 9) 53313 192 (-61098) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 9) 53121 384 (-125587) := join (a:=53121) (n:=192) (m:=192) (z:=(-64489)) (w:=(-61098)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 9) 53505 192 (-61034) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 9) 53697 192 (-57562) := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 9) 53889 192 (-52391) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 9) 53697 384 (-109953) := join (a:=53697) (n:=192) (m:=192) (z:=(-57562)) (w:=(-52391)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 9) 53505 576 (-170987) := join (a:=53505) (n:=192) (m:=384) (z:=(-61034)) (w:=(-109953)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 9) 53121 960 (-296574) := join (a:=53121) (n:=384) (m:=576) (z:=(-125587)) (w:=(-170987)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 9) 54081 192 (-52493) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 9) 54273 192 (-56717) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 9) 54465 192 (-75453) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 9) 54273 384 (-132170) := join (a:=54273) (n:=192) (m:=192) (z:=(-56717)) (w:=(-75453)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 9) 54081 576 (-184663) := join (a:=54081) (n:=192) (m:=384) (z:=(-52493)) (w:=(-132170)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 9) 54657 192 (-64408) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 9) 54849 192 (-64659) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 9) 55041 192 (-66097) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 9) 54849 384 (-130756) := join (a:=54849) (n:=192) (m:=192) (z:=(-64659)) (w:=(-66097)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 9) 54657 576 (-195164) := join (a:=54657) (n:=192) (m:=384) (z:=(-64408)) (w:=(-130756)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 9) 54081 1152 (-379827) := join (a:=54081) (n:=576) (m:=576) (z:=(-184663)) (w:=(-195164)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 9) 53121 2112 (-676401) := join (a:=53121) (n:=960) (m:=1152) (z:=(-296574)) (w:=(-379827)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 9) 55233 192 (-58221) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 9) 55425 192 (-48688) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 9) 55233 384 (-106909) := join (a:=55233) (n:=192) (m:=192) (z:=(-58221)) (w:=(-48688)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 9) 55617 192 (-44691) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 9) 55809 192 (-53770) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 9) 56001 192 (-37443) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 9) 55809 384 (-91213) := join (a:=55809) (n:=192) (m:=192) (z:=(-53770)) (w:=(-37443)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 9) 55617 576 (-135904) := join (a:=55617) (n:=192) (m:=384) (z:=(-44691)) (w:=(-91213)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 9) 55233 960 (-242813) := join (a:=55233) (n:=384) (m:=576) (z:=(-106909)) (w:=(-135904)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 9) 56193 192 (-37474) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 9) 56385 192 (-51813) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 9) 56577 192 (-55853) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 9) 56385 384 (-107666) := join (a:=56385) (n:=192) (m:=192) (z:=(-51813)) (w:=(-55853)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 9) 56193 576 (-145140) := join (a:=56193) (n:=192) (m:=384) (z:=(-37474)) (w:=(-107666)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 9) 56769 192 (-49615) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 9) 56961 192 (-41589) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 9) 57153 192 (-41035) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 9) 56961 384 (-82624) := join (a:=56961) (n:=192) (m:=192) (z:=(-41589)) (w:=(-41035)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 9) 56769 576 (-132239) := join (a:=56769) (n:=192) (m:=384) (z:=(-49615)) (w:=(-82624)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 9) 56193 1152 (-277379) := join (a:=56193) (n:=576) (m:=576) (z:=(-145140)) (w:=(-132239)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 9) 55233 2112 (-520192) := join (a:=55233) (n:=960) (m:=1152) (z:=(-242813)) (w:=(-277379)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 9) 53121 4224 (-1196593) := join (a:=53121) (n:=2112) (m:=2112) (z:=(-676401)) (w:=(-520192)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 9) 49089 8256 (-2430508) := join (a:=49089) (n:=4032) (m:=4224) (z:=(-1233915)) (w:=(-1196593)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 9) 57345 192 (-44599) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 9) 57537 192 (-36882) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 9) 57345 384 (-81481) := join (a:=57345) (n:=192) (m:=192) (z:=(-44599)) (w:=(-36882)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 9) 57729 192 (-30146) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 9) 57921 192 (-18656) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 9) 58113 192 4494 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 9) 57921 384 (-14162) := join (a:=57921) (n:=192) (m:=192) (z:=(-18656)) (w:=4494) s131_132 s132_133
private theorem s130_133 : Sum (candidate 9) 57729 576 (-44308) := join (a:=57729) (n:=192) (m:=384) (z:=(-30146)) (w:=(-14162)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 9) 57345 960 (-125789) := join (a:=57345) (n:=384) (m:=576) (z:=(-81481)) (w:=(-44308)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 9) 58305 192 3123 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 9) 58497 192 6607 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 9) 58305 384 9730 := join (a:=58305) (n:=192) (m:=192) (z:=3123) (w:=6607) s133_134 s134_135
private theorem s135_136 : Sum (candidate 9) 58689 192 13872 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 9) 58881 192 17671 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 9) 59073 192 26533 := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 9) 58881 384 44204 := join (a:=58881) (n:=192) (m:=192) (z:=17671) (w:=26533) s136_137 s137_138
private theorem s135_138 : Sum (candidate 9) 58689 576 58076 := join (a:=58689) (n:=192) (m:=384) (z:=13872) (w:=44204) s135_136 s136_138
private theorem s133_138 : Sum (candidate 9) 58305 960 67806 := join (a:=58305) (n:=384) (m:=576) (z:=9730) (w:=58076) s133_135 s135_138
private theorem s128_138 : Sum (candidate 9) 57345 1920 (-57983) := join (a:=57345) (n:=960) (m:=960) (z:=(-125789)) (w:=67806) s128_133 s133_138
private theorem s138_139 : Sum (candidate 9) 59265 192 27170 := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 9) 59457 192 30708 := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 9) 59265 384 57878 := join (a:=59265) (n:=192) (m:=192) (z:=27170) (w:=30708) s138_139 s139_140
private theorem s140_141 : Sum (candidate 9) 59649 192 36990 := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 9) 59841 192 63643 := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 9) 60033 192 65347 := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 9) 59841 384 128990 := join (a:=59841) (n:=192) (m:=192) (z:=63643) (w:=65347) s141_142 s142_143
private theorem s140_143 : Sum (candidate 9) 59649 576 165980 := join (a:=59649) (n:=192) (m:=384) (z:=36990) (w:=128990) s140_141 s141_143
private theorem s138_143 : Sum (candidate 9) 59265 960 223858 := join (a:=59265) (n:=384) (m:=576) (z:=57878) (w:=165980) s138_140 s140_143
private theorem s143_144 : Sum (candidate 9) 60225 192 65993 := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 9) 60417 192 53627 := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 9) 60609 192 55497 := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 9) 60417 384 109124 := join (a:=60417) (n:=192) (m:=192) (z:=53627) (w:=55497) s144_145 s145_146
private theorem s143_146 : Sum (candidate 9) 60225 576 175117 := join (a:=60225) (n:=192) (m:=384) (z:=65993) (w:=109124) s143_144 s144_146
private theorem s146_147 : Sum (candidate 9) 60801 192 66316 := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 9) 60993 192 73117 := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 9) 61185 192 71169 := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 9) 60993 384 144286 := join (a:=60993) (n:=192) (m:=192) (z:=73117) (w:=71169) s147_148 s148_149
private theorem s146_149 : Sum (candidate 9) 60801 576 210602 := join (a:=60801) (n:=192) (m:=384) (z:=66316) (w:=144286) s146_147 s147_149
private theorem s143_149 : Sum (candidate 9) 60225 1152 385719 := join (a:=60225) (n:=576) (m:=576) (z:=175117) (w:=210602) s143_146 s146_149
private theorem s138_149 : Sum (candidate 9) 59265 2112 609577 := join (a:=59265) (n:=960) (m:=1152) (z:=223858) (w:=385719) s138_143 s143_149
private theorem s128_149 : Sum (candidate 9) 57345 4032 551594 := join (a:=57345) (n:=1920) (m:=2112) (z:=(-57983)) (w:=609577) s128_138 s138_149
private theorem s149_150 : Sum (candidate 9) 61377 192 73616 := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 9) 61569 192 80904 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 9) 61377 384 154520 := join (a:=61377) (n:=192) (m:=192) (z:=73616) (w:=80904) s149_150 s150_151
private theorem s151_152 : Sum (candidate 9) 61761 192 98460 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 9) 61953 192 98173 := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 9) 62145 192 88045 := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 9) 61953 384 186218 := join (a:=61953) (n:=192) (m:=192) (z:=98173) (w:=88045) s152_153 s153_154
private theorem s151_154 : Sum (candidate 9) 61761 576 284678 := join (a:=61761) (n:=192) (m:=384) (z:=98460) (w:=186218) s151_152 s152_154
private theorem s149_154 : Sum (candidate 9) 61377 960 439198 := join (a:=61377) (n:=384) (m:=576) (z:=154520) (w:=284678) s149_151 s151_154
private theorem s154_155 : Sum (candidate 9) 62337 192 86683 := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 9) 62529 192 87700 := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 9) 62721 192 84102 := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 9) 62529 384 171802 := join (a:=62529) (n:=192) (m:=192) (z:=87700) (w:=84102) s155_156 s156_157
private theorem s154_157 : Sum (candidate 9) 62337 576 258485 := join (a:=62337) (n:=192) (m:=384) (z:=86683) (w:=171802) s154_155 s155_157
private theorem s157_158 : Sum (candidate 9) 62913 192 85288 := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 9) 63105 192 61179 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 9) 63297 192 53672 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 9) 63105 384 114851 := join (a:=63105) (n:=192) (m:=192) (z:=61179) (w:=53672) s158_159 s159_160
private theorem s157_160 : Sum (candidate 9) 62913 576 200139 := join (a:=62913) (n:=192) (m:=384) (z:=85288) (w:=114851) s157_158 s158_160
private theorem s154_160 : Sum (candidate 9) 62337 1152 458624 := join (a:=62337) (n:=576) (m:=576) (z:=258485) (w:=200139) s154_157 s157_160
private theorem s149_160 : Sum (candidate 9) 61377 2112 897822 := join (a:=61377) (n:=960) (m:=1152) (z:=439198) (w:=458624) s149_154 s154_160
private theorem s160_161 : Sum (candidate 9) 63489 192 60486 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 9) 63681 192 63330 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 9) 63489 384 123816 := join (a:=63489) (n:=192) (m:=192) (z:=60486) (w:=63330) s160_161 s161_162
private theorem s162_163 : Sum (candidate 9) 63873 192 65269 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 9) 64065 192 52933 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 9) 64257 192 40327 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 9) 64065 384 93260 := join (a:=64065) (n:=192) (m:=192) (z:=52933) (w:=40327) s163_164 s164_165
private theorem s162_165 : Sum (candidate 9) 63873 576 158529 := join (a:=63873) (n:=192) (m:=384) (z:=65269) (w:=93260) s162_163 s163_165
private theorem s160_165 : Sum (candidate 9) 63489 960 282345 := join (a:=63489) (n:=384) (m:=576) (z:=123816) (w:=158529) s160_162 s162_165
private theorem s165_166 : Sum (candidate 9) 64449 192 28353 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 9) 64641 192 21812 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 9) 64833 192 13362 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 9) 64641 384 35174 := join (a:=64641) (n:=192) (m:=192) (z:=21812) (w:=13362) s166_167 s167_168
private theorem s165_168 : Sum (candidate 9) 64449 576 63527 := join (a:=64449) (n:=192) (m:=384) (z:=28353) (w:=35174) s165_166 s166_168
private theorem s168_169 : Sum (candidate 9) 65025 192 14746 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 9) 65217 192 16832 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 9) 65409 128 23008 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 9) 65217 320 39840 := join (a:=65217) (n:=192) (m:=128) (z:=16832) (w:=23008) s169_170 s170_171
private theorem s168_171 : Sum (candidate 9) 65025 512 54586 := join (a:=65025) (n:=192) (m:=320) (z:=14746) (w:=39840) s168_169 s169_171
private theorem s165_171 : Sum (candidate 9) 64449 1088 118113 := join (a:=64449) (n:=576) (m:=512) (z:=63527) (w:=54586) s165_168 s168_171
private theorem s160_171 : Sum (candidate 9) 63489 2048 400458 := join (a:=63489) (n:=960) (m:=1088) (z:=282345) (w:=118113) s160_165 s165_171
private theorem s149_171 : Sum (candidate 9) 61377 4160 1298280 := join (a:=61377) (n:=2112) (m:=2048) (z:=897822) (w:=400458) s149_160 s160_171
private theorem s128_171 : Sum (candidate 9) 57345 8192 1849874 := join (a:=57345) (n:=4032) (m:=4160) (z:=551594) (w:=1298280) s128_149 s149_171
private theorem s85_171 : Sum (candidate 9) 49089 16448 (-580634) := join (a:=49089) (n:=8256) (m:=8192) (z:=(-2430508)) (w:=1849874) s85_128 s128_171
private theorem s0_171 : Sum (candidate 9) 32769 32768 110297 := join (a:=32769) (n:=16320) (m:=16448) (z:=690931) (w:=(-580634)) s0_85 s85_171
public theorem bound : Sum (candidate 9) 32769 32768 110297 := s0_171
end ButheNumeric.Rect.RectHead9Part01
