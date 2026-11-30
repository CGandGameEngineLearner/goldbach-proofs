module
public import RectOps
namespace ButheNumeric.Rect.RectHead2Part03
private theorem s0_1 : Sum (candidate 2) 98305 192 (-116714) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 2) 98497 192 (-118752) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 2) 98305 384 (-235466) := join (a:=98305) (n:=192) (m:=192) (z:=(-116714)) (w:=(-118752)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 2) 98689 192 (-113034) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 2) 98881 192 (-101558) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 2) 99073 192 (-115225) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 2) 98881 384 (-216783) := join (a:=98881) (n:=192) (m:=192) (z:=(-101558)) (w:=(-115225)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 2) 98689 576 (-329817) := join (a:=98689) (n:=192) (m:=384) (z:=(-113034)) (w:=(-216783)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 2) 98305 960 (-565283) := join (a:=98305) (n:=384) (m:=576) (z:=(-235466)) (w:=(-329817)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 2) 99265 192 (-122045) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 2) 99457 192 (-120735) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 2) 99265 384 (-242780) := join (a:=99265) (n:=192) (m:=192) (z:=(-122045)) (w:=(-120735)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 2) 99649 192 (-118072) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 2) 99841 192 (-130166) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 2) 100033 192 (-135980) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 2) 99841 384 (-266146) := join (a:=99841) (n:=192) (m:=192) (z:=(-130166)) (w:=(-135980)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 2) 99649 576 (-384218) := join (a:=99649) (n:=192) (m:=384) (z:=(-118072)) (w:=(-266146)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 2) 99265 960 (-626998) := join (a:=99265) (n:=384) (m:=576) (z:=(-242780)) (w:=(-384218)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 2) 98305 1920 (-1192281) := join (a:=98305) (n:=960) (m:=960) (z:=(-565283)) (w:=(-626998)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 2) 100225 192 (-129287) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 2) 100417 192 (-128776) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 2) 100225 384 (-258063) := join (a:=100225) (n:=192) (m:=192) (z:=(-129287)) (w:=(-128776)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 2) 100609 192 (-138280) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 2) 100801 192 (-124238) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 2) 100993 192 (-112773) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 2) 100801 384 (-237011) := join (a:=100801) (n:=192) (m:=192) (z:=(-124238)) (w:=(-112773)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 2) 100609 576 (-375291) := join (a:=100609) (n:=192) (m:=384) (z:=(-138280)) (w:=(-237011)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 2) 100225 960 (-633354) := join (a:=100225) (n:=384) (m:=576) (z:=(-258063)) (w:=(-375291)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 2) 101185 192 (-104617) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 2) 101377 192 (-96884) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 2) 101569 192 (-88172) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 2) 101377 384 (-185056) := join (a:=101377) (n:=192) (m:=192) (z:=(-96884)) (w:=(-88172)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 2) 101185 576 (-289673) := join (a:=101185) (n:=192) (m:=384) (z:=(-104617)) (w:=(-185056)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 2) 101761 192 (-76188) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 2) 101953 192 (-77990) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 2) 102145 192 (-60101) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 2) 101953 384 (-138091) := join (a:=101953) (n:=192) (m:=192) (z:=(-77990)) (w:=(-60101)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 2) 101761 576 (-214279) := join (a:=101761) (n:=192) (m:=384) (z:=(-76188)) (w:=(-138091)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 2) 101185 1152 (-503952) := join (a:=101185) (n:=576) (m:=576) (z:=(-289673)) (w:=(-214279)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 2) 100225 2112 (-1137306) := join (a:=100225) (n:=960) (m:=1152) (z:=(-633354)) (w:=(-503952)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 2) 98305 4032 (-2329587) := join (a:=98305) (n:=1920) (m:=2112) (z:=(-1192281)) (w:=(-1137306)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 2) 102337 192 (-48461) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 2) 102529 192 (-50539) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 2) 102337 384 (-99000) := join (a:=102337) (n:=192) (m:=192) (z:=(-48461)) (w:=(-50539)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 2) 102721 192 (-34134) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 2) 102913 192 (-35123) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 2) 103105 192 (-41894) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 2) 102913 384 (-77017) := join (a:=102913) (n:=192) (m:=192) (z:=(-35123)) (w:=(-41894)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 2) 102721 576 (-111151) := join (a:=102721) (n:=192) (m:=384) (z:=(-34134)) (w:=(-77017)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 2) 102337 960 (-210151) := join (a:=102337) (n:=384) (m:=576) (z:=(-99000)) (w:=(-111151)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 2) 103297 192 (-38177) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 2) 103489 192 (-27776) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 2) 103297 384 (-65953) := join (a:=103297) (n:=192) (m:=192) (z:=(-38177)) (w:=(-27776)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 2) 103681 192 (-19260) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 2) 103873 192 (-21758) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 2) 104065 192 (-9271) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 2) 103873 384 (-31029) := join (a:=103873) (n:=192) (m:=192) (z:=(-21758)) (w:=(-9271)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 2) 103681 576 (-50289) := join (a:=103681) (n:=192) (m:=384) (z:=(-19260)) (w:=(-31029)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 2) 103297 960 (-116242) := join (a:=103297) (n:=384) (m:=576) (z:=(-65953)) (w:=(-50289)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 2) 102337 1920 (-326393) := join (a:=102337) (n:=960) (m:=960) (z:=(-210151)) (w:=(-116242)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 2) 104257 192 (-21655) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 2) 104449 192 (-14992) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 2) 104257 384 (-36647) := join (a:=104257) (n:=192) (m:=192) (z:=(-21655)) (w:=(-14992)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 2) 104641 192 (-11935) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 2) 104833 192 (-20187) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 2) 105025 192 (-13652) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 2) 104833 384 (-33839) := join (a:=104833) (n:=192) (m:=192) (z:=(-20187)) (w:=(-13652)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 2) 104641 576 (-45774) := join (a:=104641) (n:=192) (m:=384) (z:=(-11935)) (w:=(-33839)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 2) 104257 960 (-82421) := join (a:=104257) (n:=384) (m:=576) (z:=(-36647)) (w:=(-45774)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 2) 105217 192 (-28113) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 2) 105409 192 (-25273) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 2) 105601 192 4388 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 2) 105409 384 (-20885) := join (a:=105409) (n:=192) (m:=192) (z:=(-25273)) (w:=4388) s37_38 s38_39
private theorem s36_39 : Sum (candidate 2) 105217 576 (-48998) := join (a:=105217) (n:=192) (m:=384) (z:=(-28113)) (w:=(-20885)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 2) 105793 192 (-3269) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 2) 105985 192 (-14443) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 2) 106177 192 (-14109) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 2) 105985 384 (-28552) := join (a:=105985) (n:=192) (m:=192) (z:=(-14443)) (w:=(-14109)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 2) 105793 576 (-31821) := join (a:=105793) (n:=192) (m:=384) (z:=(-3269)) (w:=(-28552)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 2) 105217 1152 (-80819) := join (a:=105217) (n:=576) (m:=576) (z:=(-48998)) (w:=(-31821)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 2) 104257 2112 (-163240) := join (a:=104257) (n:=960) (m:=1152) (z:=(-82421)) (w:=(-80819)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 2) 102337 4032 (-489633) := join (a:=102337) (n:=1920) (m:=2112) (z:=(-326393)) (w:=(-163240)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 2) 98305 8064 (-2819220) := join (a:=98305) (n:=4032) (m:=4032) (z:=(-2329587)) (w:=(-489633)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 2) 106369 192 (-10980) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 2) 106561 192 71 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 2) 106369 384 (-10909) := join (a:=106369) (n:=192) (m:=192) (z:=(-10980)) (w:=71) s42_43 s43_44
private theorem s44_45 : Sum (candidate 2) 106753 192 23522 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 2) 106945 192 42482 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 2) 107137 192 45627 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 2) 106945 384 88109 := join (a:=106945) (n:=192) (m:=192) (z:=42482) (w:=45627) s45_46 s46_47
private theorem s44_47 : Sum (candidate 2) 106753 576 111631 := join (a:=106753) (n:=192) (m:=384) (z:=23522) (w:=88109) s44_45 s45_47
private theorem s42_47 : Sum (candidate 2) 106369 960 100722 := join (a:=106369) (n:=384) (m:=576) (z:=(-10909)) (w:=111631) s42_44 s44_47
private theorem s47_48 : Sum (candidate 2) 107329 192 32318 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 2) 107521 192 29973 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 2) 107329 384 62291 := join (a:=107329) (n:=192) (m:=192) (z:=32318) (w:=29973) s47_48 s48_49
private theorem s49_50 : Sum (candidate 2) 107713 192 38265 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 2) 107905 192 46327 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 2) 108097 192 51927 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 2) 107905 384 98254 := join (a:=107905) (n:=192) (m:=192) (z:=46327) (w:=51927) s50_51 s51_52
private theorem s49_52 : Sum (candidate 2) 107713 576 136519 := join (a:=107713) (n:=192) (m:=384) (z:=38265) (w:=98254) s49_50 s50_52
private theorem s47_52 : Sum (candidate 2) 107329 960 198810 := join (a:=107329) (n:=384) (m:=576) (z:=62291) (w:=136519) s47_49 s49_52
private theorem s42_52 : Sum (candidate 2) 106369 1920 299532 := join (a:=106369) (n:=960) (m:=960) (z:=100722) (w:=198810) s42_47 s47_52
private theorem s52_53 : Sum (candidate 2) 108289 192 48965 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 2) 108481 192 55228 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 2) 108289 384 104193 := join (a:=108289) (n:=192) (m:=192) (z:=48965) (w:=55228) s52_53 s53_54
private theorem s54_55 : Sum (candidate 2) 108673 192 43314 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 2) 108865 192 59026 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 2) 109057 192 70484 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 2) 108865 384 129510 := join (a:=108865) (n:=192) (m:=192) (z:=59026) (w:=70484) s55_56 s56_57
private theorem s54_57 : Sum (candidate 2) 108673 576 172824 := join (a:=108673) (n:=192) (m:=384) (z:=43314) (w:=129510) s54_55 s55_57
private theorem s52_57 : Sum (candidate 2) 108289 960 277017 := join (a:=108289) (n:=384) (m:=576) (z:=104193) (w:=172824) s52_54 s54_57
private theorem s57_58 : Sum (candidate 2) 109249 192 67180 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 2) 109441 192 79516 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 2) 109633 192 98561 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 2) 109441 384 178077 := join (a:=109441) (n:=192) (m:=192) (z:=79516) (w:=98561) s58_59 s59_60
private theorem s57_60 : Sum (candidate 2) 109249 576 245257 := join (a:=109249) (n:=192) (m:=384) (z:=67180) (w:=178077) s57_58 s58_60
private theorem s60_61 : Sum (candidate 2) 109825 192 107122 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 2) 110017 192 91415 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 2) 110209 192 76382 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 2) 110017 384 167797 := join (a:=110017) (n:=192) (m:=192) (z:=91415) (w:=76382) s61_62 s62_63
private theorem s60_63 : Sum (candidate 2) 109825 576 274919 := join (a:=109825) (n:=192) (m:=384) (z:=107122) (w:=167797) s60_61 s61_63
private theorem s57_63 : Sum (candidate 2) 109249 1152 520176 := join (a:=109249) (n:=576) (m:=576) (z:=245257) (w:=274919) s57_60 s60_63
private theorem s52_63 : Sum (candidate 2) 108289 2112 797193 := join (a:=108289) (n:=960) (m:=1152) (z:=277017) (w:=520176) s52_57 s57_63
private theorem s42_63 : Sum (candidate 2) 106369 4032 1096725 := join (a:=106369) (n:=1920) (m:=2112) (z:=299532) (w:=797193) s42_52 s52_63
private theorem s63_64 : Sum (candidate 2) 110401 192 58804 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 2) 110593 192 51751 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 2) 110401 384 110555 := join (a:=110401) (n:=192) (m:=192) (z:=58804) (w:=51751) s63_64 s64_65
private theorem s65_66 : Sum (candidate 2) 110785 192 42648 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 2) 110977 192 38619 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 2) 111169 192 52045 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 2) 110977 384 90664 := join (a:=110977) (n:=192) (m:=192) (z:=38619) (w:=52045) s66_67 s67_68
private theorem s65_68 : Sum (candidate 2) 110785 576 133312 := join (a:=110785) (n:=192) (m:=384) (z:=42648) (w:=90664) s65_66 s66_68
private theorem s63_68 : Sum (candidate 2) 110401 960 243867 := join (a:=110401) (n:=384) (m:=576) (z:=110555) (w:=133312) s63_65 s65_68
private theorem s68_69 : Sum (candidate 2) 111361 192 54827 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 2) 111553 192 52092 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 2) 111745 192 54419 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 2) 111553 384 106511 := join (a:=111553) (n:=192) (m:=192) (z:=52092) (w:=54419) s69_70 s70_71
private theorem s68_71 : Sum (candidate 2) 111361 576 161338 := join (a:=111361) (n:=192) (m:=384) (z:=54827) (w:=106511) s68_69 s69_71
private theorem s71_72 : Sum (candidate 2) 111937 192 44157 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 2) 112129 192 39284 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 2) 112321 192 38331 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 2) 112129 384 77615 := join (a:=112129) (n:=192) (m:=192) (z:=39284) (w:=38331) s72_73 s73_74
private theorem s71_74 : Sum (candidate 2) 111937 576 121772 := join (a:=111937) (n:=192) (m:=384) (z:=44157) (w:=77615) s71_72 s72_74
private theorem s68_74 : Sum (candidate 2) 111361 1152 283110 := join (a:=111361) (n:=576) (m:=576) (z:=161338) (w:=121772) s68_71 s71_74
private theorem s63_74 : Sum (candidate 2) 110401 2112 526977 := join (a:=110401) (n:=960) (m:=1152) (z:=243867) (w:=283110) s63_68 s68_74
private theorem s74_75 : Sum (candidate 2) 112513 192 42325 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 2) 112705 192 57107 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 2) 112513 384 99432 := join (a:=112513) (n:=192) (m:=192) (z:=42325) (w:=57107) s74_75 s75_76
private theorem s76_77 : Sum (candidate 2) 112897 192 77085 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 2) 113089 192 79748 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 2) 113281 192 93027 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 2) 113089 384 172775 := join (a:=113089) (n:=192) (m:=192) (z:=79748) (w:=93027) s77_78 s78_79
private theorem s76_79 : Sum (candidate 2) 112897 576 249860 := join (a:=112897) (n:=192) (m:=384) (z:=77085) (w:=172775) s76_77 s77_79
private theorem s74_79 : Sum (candidate 2) 112513 960 349292 := join (a:=112513) (n:=384) (m:=576) (z:=99432) (w:=249860) s74_76 s76_79
private theorem s79_80 : Sum (candidate 2) 113473 192 104593 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 2) 113665 192 104534 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 2) 113857 192 109660 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 2) 113665 384 214194 := join (a:=113665) (n:=192) (m:=192) (z:=104534) (w:=109660) s80_81 s81_82
private theorem s79_82 : Sum (candidate 2) 113473 576 318787 := join (a:=113473) (n:=192) (m:=384) (z:=104593) (w:=214194) s79_80 s80_82
private theorem s82_83 : Sum (candidate 2) 114049 192 103495 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 2) 114241 192 103874 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 2) 114433 192 109705 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 2) 114241 384 213579 := join (a:=114241) (n:=192) (m:=192) (z:=103874) (w:=109705) s83_84 s84_85
private theorem s82_85 : Sum (candidate 2) 114049 576 317074 := join (a:=114049) (n:=192) (m:=384) (z:=103495) (w:=213579) s82_83 s83_85
private theorem s79_85 : Sum (candidate 2) 113473 1152 635861 := join (a:=113473) (n:=576) (m:=576) (z:=318787) (w:=317074) s79_82 s82_85
private theorem s74_85 : Sum (candidate 2) 112513 2112 985153 := join (a:=112513) (n:=960) (m:=1152) (z:=349292) (w:=635861) s74_79 s79_85
private theorem s63_85 : Sum (candidate 2) 110401 4224 1512130 := join (a:=110401) (n:=2112) (m:=2112) (z:=526977) (w:=985153) s63_74 s74_85
private theorem s42_85 : Sum (candidate 2) 106369 8256 2608855 := join (a:=106369) (n:=4032) (m:=4224) (z:=1096725) (w:=1512130) s42_63 s63_85
private theorem s0_85 : Sum (candidate 2) 98305 16320 (-210365) := join (a:=98305) (n:=8064) (m:=8256) (z:=(-2819220)) (w:=2608855) s0_42 s42_85
private theorem s85_86 : Sum (candidate 2) 114625 192 103468 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 2) 114817 192 102053 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 2) 114625 384 205521 := join (a:=114625) (n:=192) (m:=192) (z:=103468) (w:=102053) s85_86 s86_87
private theorem s87_88 : Sum (candidate 2) 115009 192 97605 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 2) 115201 192 95582 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 2) 115393 192 100117 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 2) 115201 384 195699 := join (a:=115201) (n:=192) (m:=192) (z:=95582) (w:=100117) s88_89 s89_90
private theorem s87_90 : Sum (candidate 2) 115009 576 293304 := join (a:=115009) (n:=192) (m:=384) (z:=97605) (w:=195699) s87_88 s88_90
private theorem s85_90 : Sum (candidate 2) 114625 960 498825 := join (a:=114625) (n:=384) (m:=576) (z:=205521) (w:=293304) s85_87 s87_90
private theorem s90_91 : Sum (candidate 2) 115585 192 105553 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 2) 115777 192 93050 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 2) 115585 384 198603 := join (a:=115585) (n:=192) (m:=192) (z:=105553) (w:=93050) s90_91 s91_92
private theorem s92_93 : Sum (candidate 2) 115969 192 78965 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 2) 116161 192 72431 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 2) 116353 192 67971 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 2) 116161 384 140402 := join (a:=116161) (n:=192) (m:=192) (z:=72431) (w:=67971) s93_94 s94_95
private theorem s92_95 : Sum (candidate 2) 115969 576 219367 := join (a:=115969) (n:=192) (m:=384) (z:=78965) (w:=140402) s92_93 s93_95
private theorem s90_95 : Sum (candidate 2) 115585 960 417970 := join (a:=115585) (n:=384) (m:=576) (z:=198603) (w:=219367) s90_92 s92_95
private theorem s85_95 : Sum (candidate 2) 114625 1920 916795 := join (a:=114625) (n:=960) (m:=960) (z:=498825) (w:=417970) s85_90 s90_95
private theorem s95_96 : Sum (candidate 2) 116545 192 53113 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 2) 116737 192 36362 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 2) 116545 384 89475 := join (a:=116545) (n:=192) (m:=192) (z:=53113) (w:=36362) s95_96 s96_97
private theorem s97_98 : Sum (candidate 2) 116929 192 27226 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 2) 117121 192 33125 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 2) 117313 192 29286 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 2) 117121 384 62411 := join (a:=117121) (n:=192) (m:=192) (z:=33125) (w:=29286) s98_99 s99_100
private theorem s97_100 : Sum (candidate 2) 116929 576 89637 := join (a:=116929) (n:=192) (m:=384) (z:=27226) (w:=62411) s97_98 s98_100
private theorem s95_100 : Sum (candidate 2) 116545 960 179112 := join (a:=116545) (n:=384) (m:=576) (z:=89475) (w:=89637) s95_97 s97_100
private theorem s100_101 : Sum (candidate 2) 117505 192 37257 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 2) 117697 192 46245 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 2) 117889 192 59895 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 2) 117697 384 106140 := join (a:=117697) (n:=192) (m:=192) (z:=46245) (w:=59895) s101_102 s102_103
private theorem s100_103 : Sum (candidate 2) 117505 576 143397 := join (a:=117505) (n:=192) (m:=384) (z:=37257) (w:=106140) s100_101 s101_103
private theorem s103_104 : Sum (candidate 2) 118081 192 55166 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 2) 118273 192 67487 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 2) 118465 192 54912 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 2) 118273 384 122399 := join (a:=118273) (n:=192) (m:=192) (z:=67487) (w:=54912) s104_105 s105_106
private theorem s103_106 : Sum (candidate 2) 118081 576 177565 := join (a:=118081) (n:=192) (m:=384) (z:=55166) (w:=122399) s103_104 s104_106
private theorem s100_106 : Sum (candidate 2) 117505 1152 320962 := join (a:=117505) (n:=576) (m:=576) (z:=143397) (w:=177565) s100_103 s103_106
private theorem s95_106 : Sum (candidate 2) 116545 2112 500074 := join (a:=116545) (n:=960) (m:=1152) (z:=179112) (w:=320962) s95_100 s100_106
private theorem s85_106 : Sum (candidate 2) 114625 4032 1416869 := join (a:=114625) (n:=1920) (m:=2112) (z:=916795) (w:=500074) s85_95 s95_106
private theorem s106_107 : Sum (candidate 2) 118657 192 44641 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 2) 118849 192 47721 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 2) 118657 384 92362 := join (a:=118657) (n:=192) (m:=192) (z:=44641) (w:=47721) s106_107 s107_108
private theorem s108_109 : Sum (candidate 2) 119041 192 49116 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 2) 119233 192 39412 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 2) 119425 192 41519 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 2) 119233 384 80931 := join (a:=119233) (n:=192) (m:=192) (z:=39412) (w:=41519) s109_110 s110_111
private theorem s108_111 : Sum (candidate 2) 119041 576 130047 := join (a:=119041) (n:=192) (m:=384) (z:=49116) (w:=80931) s108_109 s109_111
private theorem s106_111 : Sum (candidate 2) 118657 960 222409 := join (a:=118657) (n:=384) (m:=576) (z:=92362) (w:=130047) s106_108 s108_111
private theorem s111_112 : Sum (candidate 2) 119617 192 40766 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 2) 119809 192 46453 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 2) 120001 192 44265 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 2) 119809 384 90718 := join (a:=119809) (n:=192) (m:=192) (z:=46453) (w:=44265) s112_113 s113_114
private theorem s111_114 : Sum (candidate 2) 119617 576 131484 := join (a:=119617) (n:=192) (m:=384) (z:=40766) (w:=90718) s111_112 s112_114
private theorem s114_115 : Sum (candidate 2) 120193 192 38995 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 2) 120385 192 47631 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 2) 120577 192 66662 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 2) 120385 384 114293 := join (a:=120385) (n:=192) (m:=192) (z:=47631) (w:=66662) s115_116 s116_117
private theorem s114_117 : Sum (candidate 2) 120193 576 153288 := join (a:=120193) (n:=192) (m:=384) (z:=38995) (w:=114293) s114_115 s115_117
private theorem s111_117 : Sum (candidate 2) 119617 1152 284772 := join (a:=119617) (n:=576) (m:=576) (z:=131484) (w:=153288) s111_114 s114_117
private theorem s106_117 : Sum (candidate 2) 118657 2112 507181 := join (a:=118657) (n:=960) (m:=1152) (z:=222409) (w:=284772) s106_111 s111_117
private theorem s117_118 : Sum (candidate 2) 120769 192 69862 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 2) 120961 192 49796 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 2) 120769 384 119658 := join (a:=120769) (n:=192) (m:=192) (z:=69862) (w:=49796) s117_118 s118_119
private theorem s119_120 : Sum (candidate 2) 121153 192 40728 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 2) 121345 192 30148 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 2) 121537 192 19287 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 2) 121345 384 49435 := join (a:=121345) (n:=192) (m:=192) (z:=30148) (w:=19287) s120_121 s121_122
private theorem s119_122 : Sum (candidate 2) 121153 576 90163 := join (a:=121153) (n:=192) (m:=384) (z:=40728) (w:=49435) s119_120 s120_122
private theorem s117_122 : Sum (candidate 2) 120769 960 209821 := join (a:=120769) (n:=384) (m:=576) (z:=119658) (w:=90163) s117_119 s119_122
private theorem s122_123 : Sum (candidate 2) 121729 192 14041 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 2) 121921 192 1192 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 2) 122113 192 16665 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 2) 121921 384 17857 := join (a:=121921) (n:=192) (m:=192) (z:=1192) (w:=16665) s123_124 s124_125
private theorem s122_125 : Sum (candidate 2) 121729 576 31898 := join (a:=121729) (n:=192) (m:=384) (z:=14041) (w:=17857) s122_123 s123_125
private theorem s125_126 : Sum (candidate 2) 122305 192 24472 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 2) 122497 192 20118 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 2) 122689 192 39466 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 2) 122497 384 59584 := join (a:=122497) (n:=192) (m:=192) (z:=20118) (w:=39466) s126_127 s127_128
private theorem s125_128 : Sum (candidate 2) 122305 576 84056 := join (a:=122305) (n:=192) (m:=384) (z:=24472) (w:=59584) s125_126 s126_128
private theorem s122_128 : Sum (candidate 2) 121729 1152 115954 := join (a:=121729) (n:=576) (m:=576) (z:=31898) (w:=84056) s122_125 s125_128
private theorem s117_128 : Sum (candidate 2) 120769 2112 325775 := join (a:=120769) (n:=960) (m:=1152) (z:=209821) (w:=115954) s117_122 s122_128
private theorem s106_128 : Sum (candidate 2) 118657 4224 832956 := join (a:=118657) (n:=2112) (m:=2112) (z:=507181) (w:=325775) s106_117 s117_128
private theorem s85_128 : Sum (candidate 2) 114625 8256 2249825 := join (a:=114625) (n:=4032) (m:=4224) (z:=1416869) (w:=832956) s85_106 s106_128
private theorem s128_129 : Sum (candidate 2) 122881 192 32589 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 2) 123073 192 26935 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 2) 122881 384 59524 := join (a:=122881) (n:=192) (m:=192) (z:=32589) (w:=26935) s128_129 s129_130
private theorem s130_131 : Sum (candidate 2) 123265 192 21900 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 2) 123457 192 24661 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 2) 123649 192 32036 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 2) 123457 384 56697 := join (a:=123457) (n:=192) (m:=192) (z:=24661) (w:=32036) s131_132 s132_133
private theorem s130_133 : Sum (candidate 2) 123265 576 78597 := join (a:=123265) (n:=192) (m:=384) (z:=21900) (w:=56697) s130_131 s131_133
private theorem s128_133 : Sum (candidate 2) 122881 960 138121 := join (a:=122881) (n:=384) (m:=576) (z:=59524) (w:=78597) s128_130 s130_133
private theorem s133_134 : Sum (candidate 2) 123841 192 56589 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 2) 124033 192 60982 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 2) 123841 384 117571 := join (a:=123841) (n:=192) (m:=192) (z:=56589) (w:=60982) s133_134 s134_135
private theorem s135_136 : Sum (candidate 2) 124225 192 50381 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 2) 124417 192 44938 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 2) 124609 192 42167 := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 2) 124417 384 87105 := join (a:=124417) (n:=192) (m:=192) (z:=44938) (w:=42167) s136_137 s137_138
private theorem s135_138 : Sum (candidate 2) 124225 576 137486 := join (a:=124225) (n:=192) (m:=384) (z:=50381) (w:=87105) s135_136 s136_138
private theorem s133_138 : Sum (candidate 2) 123841 960 255057 := join (a:=123841) (n:=384) (m:=576) (z:=117571) (w:=137486) s133_135 s135_138
private theorem s128_138 : Sum (candidate 2) 122881 1920 393178 := join (a:=122881) (n:=960) (m:=960) (z:=138121) (w:=255057) s128_133 s133_138
private theorem s138_139 : Sum (candidate 2) 124801 192 37129 := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 2) 124993 192 34669 := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 2) 124801 384 71798 := join (a:=124801) (n:=192) (m:=192) (z:=37129) (w:=34669) s138_139 s139_140
private theorem s140_141 : Sum (candidate 2) 125185 192 22948 := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 2) 125377 192 17941 := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 2) 125569 192 18949 := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 2) 125377 384 36890 := join (a:=125377) (n:=192) (m:=192) (z:=17941) (w:=18949) s141_142 s142_143
private theorem s140_143 : Sum (candidate 2) 125185 576 59838 := join (a:=125185) (n:=192) (m:=384) (z:=22948) (w:=36890) s140_141 s141_143
private theorem s138_143 : Sum (candidate 2) 124801 960 131636 := join (a:=124801) (n:=384) (m:=576) (z:=71798) (w:=59838) s138_140 s140_143
private theorem s143_144 : Sum (candidate 2) 125761 192 19175 := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 2) 125953 192 7285 := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 2) 126145 192 (-6542) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 2) 125953 384 743 := join (a:=125953) (n:=192) (m:=192) (z:=7285) (w:=(-6542)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 2) 125761 576 19918 := join (a:=125761) (n:=192) (m:=384) (z:=19175) (w:=743) s143_144 s144_146
private theorem s146_147 : Sum (candidate 2) 126337 192 (-4666) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 2) 126529 192 (-3298) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 2) 126721 192 (-1986) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 2) 126529 384 (-5284) := join (a:=126529) (n:=192) (m:=192) (z:=(-3298)) (w:=(-1986)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 2) 126337 576 (-9950) := join (a:=126337) (n:=192) (m:=384) (z:=(-4666)) (w:=(-5284)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 2) 125761 1152 9968 := join (a:=125761) (n:=576) (m:=576) (z:=19918) (w:=(-9950)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 2) 124801 2112 141604 := join (a:=124801) (n:=960) (m:=1152) (z:=131636) (w:=9968) s138_143 s143_149
private theorem s128_149 : Sum (candidate 2) 122881 4032 534782 := join (a:=122881) (n:=1920) (m:=2112) (z:=393178) (w:=141604) s128_138 s138_149
private theorem s149_150 : Sum (candidate 2) 126913 192 15566 := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 2) 127105 192 21155 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 2) 126913 384 36721 := join (a:=126913) (n:=192) (m:=192) (z:=15566) (w:=21155) s149_150 s150_151
private theorem s151_152 : Sum (candidate 2) 127297 192 35829 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 2) 127489 192 37037 := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 2) 127681 192 38343 := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 2) 127489 384 75380 := join (a:=127489) (n:=192) (m:=192) (z:=37037) (w:=38343) s152_153 s153_154
private theorem s151_154 : Sum (candidate 2) 127297 576 111209 := join (a:=127297) (n:=192) (m:=384) (z:=35829) (w:=75380) s151_152 s152_154
private theorem s149_154 : Sum (candidate 2) 126913 960 147930 := join (a:=126913) (n:=384) (m:=576) (z:=36721) (w:=111209) s149_151 s151_154
private theorem s154_155 : Sum (candidate 2) 127873 192 31991 := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 2) 128065 192 28593 := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 2) 128257 192 28048 := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 2) 128065 384 56641 := join (a:=128065) (n:=192) (m:=192) (z:=28593) (w:=28048) s155_156 s156_157
private theorem s154_157 : Sum (candidate 2) 127873 576 88632 := join (a:=127873) (n:=192) (m:=384) (z:=31991) (w:=56641) s154_155 s155_157
private theorem s157_158 : Sum (candidate 2) 128449 192 20029 := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 2) 128641 192 27795 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 2) 128833 192 37879 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 2) 128641 384 65674 := join (a:=128641) (n:=192) (m:=192) (z:=27795) (w:=37879) s158_159 s159_160
private theorem s157_160 : Sum (candidate 2) 128449 576 85703 := join (a:=128449) (n:=192) (m:=384) (z:=20029) (w:=65674) s157_158 s158_160
private theorem s154_160 : Sum (candidate 2) 127873 1152 174335 := join (a:=127873) (n:=576) (m:=576) (z:=88632) (w:=85703) s154_157 s157_160
private theorem s149_160 : Sum (candidate 2) 126913 2112 322265 := join (a:=126913) (n:=960) (m:=1152) (z:=147930) (w:=174335) s149_154 s154_160
private theorem s160_161 : Sum (candidate 2) 129025 192 37191 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 2) 129217 192 37316 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 2) 129025 384 74507 := join (a:=129025) (n:=192) (m:=192) (z:=37191) (w:=37316) s160_161 s161_162
private theorem s162_163 : Sum (candidate 2) 129409 192 40069 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 2) 129601 192 33650 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 2) 129793 192 16330 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 2) 129601 384 49980 := join (a:=129601) (n:=192) (m:=192) (z:=33650) (w:=16330) s163_164 s164_165
private theorem s162_165 : Sum (candidate 2) 129409 576 90049 := join (a:=129409) (n:=192) (m:=384) (z:=40069) (w:=49980) s162_163 s163_165
private theorem s160_165 : Sum (candidate 2) 129025 960 164556 := join (a:=129025) (n:=384) (m:=576) (z:=74507) (w:=90049) s160_162 s162_165
private theorem s165_166 : Sum (candidate 2) 129985 192 15953 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 2) 130177 192 22996 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 2) 130369 192 17229 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 2) 130177 384 40225 := join (a:=130177) (n:=192) (m:=192) (z:=22996) (w:=17229) s166_167 s167_168
private theorem s165_168 : Sum (candidate 2) 129985 576 56178 := join (a:=129985) (n:=192) (m:=384) (z:=15953) (w:=40225) s165_166 s166_168
private theorem s168_169 : Sum (candidate 2) 130561 192 13204 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 2) 130753 192 14266 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 2) 130945 128 12070 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 2) 130753 320 26336 := join (a:=130753) (n:=192) (m:=128) (z:=14266) (w:=12070) s169_170 s170_171
private theorem s168_171 : Sum (candidate 2) 130561 512 39540 := join (a:=130561) (n:=192) (m:=320) (z:=13204) (w:=26336) s168_169 s169_171
private theorem s165_171 : Sum (candidate 2) 129985 1088 95718 := join (a:=129985) (n:=576) (m:=512) (z:=56178) (w:=39540) s165_168 s168_171
private theorem s160_171 : Sum (candidate 2) 129025 2048 260274 := join (a:=129025) (n:=960) (m:=1088) (z:=164556) (w:=95718) s160_165 s165_171
private theorem s149_171 : Sum (candidate 2) 126913 4160 582539 := join (a:=126913) (n:=2112) (m:=2048) (z:=322265) (w:=260274) s149_160 s160_171
private theorem s128_171 : Sum (candidate 2) 122881 8192 1117321 := join (a:=122881) (n:=4032) (m:=4160) (z:=534782) (w:=582539) s128_149 s149_171
private theorem s85_171 : Sum (candidate 2) 114625 16448 3367146 := join (a:=114625) (n:=8256) (m:=8192) (z:=2249825) (w:=1117321) s85_128 s128_171
private theorem s0_171 : Sum (candidate 2) 98305 32768 3156781 := join (a:=98305) (n:=16320) (m:=16448) (z:=(-210365)) (w:=3367146) s0_85 s85_171
public theorem bound : Sum (candidate 2) 98305 32768 3156781 := s0_171
end ButheNumeric.Rect.RectHead2Part03
