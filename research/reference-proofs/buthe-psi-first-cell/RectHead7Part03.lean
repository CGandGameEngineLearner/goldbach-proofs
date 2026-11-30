module
public import RectOps
namespace ButheNumeric.Rect.RectHead7Part03
private theorem s0_1 : Sum (candidate 7) 98305 192 (-3817) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 7) 98497 192 (-3964) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 7) 98305 384 (-7781) := join (a:=98305) (n:=192) (m:=192) (z:=(-3817)) (w:=(-3964)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 7) 98689 192 (-10981) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 7) 98881 192 (-12023) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 7) 99073 192 (-19116) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 7) 98881 384 (-31139) := join (a:=98881) (n:=192) (m:=192) (z:=(-12023)) (w:=(-19116)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 7) 98689 576 (-42120) := join (a:=98689) (n:=192) (m:=384) (z:=(-10981)) (w:=(-31139)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 7) 98305 960 (-49901) := join (a:=98305) (n:=384) (m:=576) (z:=(-7781)) (w:=(-42120)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 7) 99265 192 (-13372) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 7) 99457 192 (-8615) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 7) 99265 384 (-21987) := join (a:=99265) (n:=192) (m:=192) (z:=(-13372)) (w:=(-8615)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 7) 99649 192 (-5013) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 7) 99841 192 5992 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 7) 100033 192 10262 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 7) 99841 384 16254 := join (a:=99841) (n:=192) (m:=192) (z:=5992) (w:=10262) s8_9 s9_10
private theorem s7_10 : Sum (candidate 7) 99649 576 11241 := join (a:=99649) (n:=192) (m:=384) (z:=(-5013)) (w:=16254) s7_8 s8_10
private theorem s5_10 : Sum (candidate 7) 99265 960 (-10746) := join (a:=99265) (n:=384) (m:=576) (z:=(-21987)) (w:=11241) s5_7 s7_10
private theorem s0_10 : Sum (candidate 7) 98305 1920 (-60647) := join (a:=98305) (n:=960) (m:=960) (z:=(-49901)) (w:=(-10746)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 7) 100225 192 11053 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 7) 100417 192 2887 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 7) 100225 384 13940 := join (a:=100225) (n:=192) (m:=192) (z:=11053) (w:=2887) s10_11 s11_12
private theorem s12_13 : Sum (candidate 7) 100609 192 (-5584) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 7) 100801 192 (-5465) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 7) 100993 192 (-20795) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 7) 100801 384 (-26260) := join (a:=100801) (n:=192) (m:=192) (z:=(-5465)) (w:=(-20795)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 7) 100609 576 (-31844) := join (a:=100609) (n:=192) (m:=384) (z:=(-5584)) (w:=(-26260)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 7) 100225 960 (-17904) := join (a:=100225) (n:=384) (m:=576) (z:=13940) (w:=(-31844)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 7) 101185 192 (-26252) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 7) 101377 192 (-31472) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 7) 101569 192 (-35755) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 7) 101377 384 (-67227) := join (a:=101377) (n:=192) (m:=192) (z:=(-31472)) (w:=(-35755)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 7) 101185 576 (-93479) := join (a:=101185) (n:=192) (m:=384) (z:=(-26252)) (w:=(-67227)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 7) 101761 192 (-37396) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 7) 101953 192 (-42262) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 7) 102145 192 (-28676) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 7) 101953 384 (-70938) := join (a:=101953) (n:=192) (m:=192) (z:=(-42262)) (w:=(-28676)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 7) 101761 576 (-108334) := join (a:=101761) (n:=192) (m:=384) (z:=(-37396)) (w:=(-70938)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 7) 101185 1152 (-201813) := join (a:=101185) (n:=576) (m:=576) (z:=(-93479)) (w:=(-108334)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 7) 100225 2112 (-219717) := join (a:=100225) (n:=960) (m:=1152) (z:=(-17904)) (w:=(-201813)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 7) 98305 4032 (-280364) := join (a:=98305) (n:=1920) (m:=2112) (z:=(-60647)) (w:=(-219717)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 7) 102337 192 (-17150) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 7) 102529 192 (-17754) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 7) 102337 384 (-34904) := join (a:=102337) (n:=192) (m:=192) (z:=(-17150)) (w:=(-17754)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 7) 102721 192 (-21978) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 7) 102913 192 (-22884) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 7) 103105 192 (-15634) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 7) 102913 384 (-38518) := join (a:=102913) (n:=192) (m:=192) (z:=(-22884)) (w:=(-15634)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 7) 102721 576 (-60496) := join (a:=102721) (n:=192) (m:=384) (z:=(-21978)) (w:=(-38518)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 7) 102337 960 (-95400) := join (a:=102337) (n:=384) (m:=576) (z:=(-34904)) (w:=(-60496)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 7) 103297 192 (-23995) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 7) 103489 192 (-15878) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 7) 103297 384 (-39873) := join (a:=103297) (n:=192) (m:=192) (z:=(-23995)) (w:=(-15878)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 7) 103681 192 (-5834) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 7) 103873 192 (-6835) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 7) 104065 192 (-3097) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 7) 103873 384 (-9932) := join (a:=103873) (n:=192) (m:=192) (z:=(-6835)) (w:=(-3097)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 7) 103681 576 (-15766) := join (a:=103681) (n:=192) (m:=384) (z:=(-5834)) (w:=(-9932)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 7) 103297 960 (-55639) := join (a:=103297) (n:=384) (m:=576) (z:=(-39873)) (w:=(-15766)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 7) 102337 1920 (-151039) := join (a:=102337) (n:=960) (m:=960) (z:=(-95400)) (w:=(-55639)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 7) 104257 192 (-1457) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 7) 104449 192 2871 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 7) 104257 384 1414 := join (a:=104257) (n:=192) (m:=192) (z:=(-1457)) (w:=2871) s31_32 s32_33
private theorem s33_34 : Sum (candidate 7) 104641 192 462 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 7) 104833 192 696 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 7) 105025 192 647 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 7) 104833 384 1343 := join (a:=104833) (n:=192) (m:=192) (z:=696) (w:=647) s34_35 s35_36
private theorem s33_36 : Sum (candidate 7) 104641 576 1805 := join (a:=104641) (n:=192) (m:=384) (z:=462) (w:=1343) s33_34 s34_36
private theorem s31_36 : Sum (candidate 7) 104257 960 3219 := join (a:=104257) (n:=384) (m:=576) (z:=1414) (w:=1805) s31_33 s33_36
private theorem s36_37 : Sum (candidate 7) 105217 192 (-4992) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 7) 105409 192 (-828) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 7) 105601 192 (-4447) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 7) 105409 384 (-5275) := join (a:=105409) (n:=192) (m:=192) (z:=(-828)) (w:=(-4447)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 7) 105217 576 (-10267) := join (a:=105217) (n:=192) (m:=384) (z:=(-4992)) (w:=(-5275)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 7) 105793 192 (-11260) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 7) 105985 192 (-17771) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 7) 106177 192 (-21969) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 7) 105985 384 (-39740) := join (a:=105985) (n:=192) (m:=192) (z:=(-17771)) (w:=(-21969)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 7) 105793 576 (-51000) := join (a:=105793) (n:=192) (m:=384) (z:=(-11260)) (w:=(-39740)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 7) 105217 1152 (-61267) := join (a:=105217) (n:=576) (m:=576) (z:=(-10267)) (w:=(-51000)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 7) 104257 2112 (-58048) := join (a:=104257) (n:=960) (m:=1152) (z:=3219) (w:=(-61267)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 7) 102337 4032 (-209087) := join (a:=102337) (n:=1920) (m:=2112) (z:=(-151039)) (w:=(-58048)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 7) 98305 8064 (-489451) := join (a:=98305) (n:=4032) (m:=4032) (z:=(-280364)) (w:=(-209087)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 7) 106369 192 (-17527) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 7) 106561 192 (-8002) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 7) 106369 384 (-25529) := join (a:=106369) (n:=192) (m:=192) (z:=(-17527)) (w:=(-8002)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 7) 106753 192 (-6049) := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 7) 106945 192 (-5037) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 7) 107137 192 (-928) := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 7) 106945 384 (-5965) := join (a:=106945) (n:=192) (m:=192) (z:=(-5037)) (w:=(-928)) s45_46 s46_47
private theorem s44_47 : Sum (candidate 7) 106753 576 (-12014) := join (a:=106753) (n:=192) (m:=384) (z:=(-6049)) (w:=(-5965)) s44_45 s45_47
private theorem s42_47 : Sum (candidate 7) 106369 960 (-37543) := join (a:=106369) (n:=384) (m:=576) (z:=(-25529)) (w:=(-12014)) s42_44 s44_47
private theorem s47_48 : Sum (candidate 7) 107329 192 (-7994) := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 7) 107521 192 (-19986) := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 7) 107329 384 (-27980) := join (a:=107329) (n:=192) (m:=192) (z:=(-7994)) (w:=(-19986)) s47_48 s48_49
private theorem s49_50 : Sum (candidate 7) 107713 192 (-26751) := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 7) 107905 192 (-22834) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 7) 108097 192 (-17741) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 7) 107905 384 (-40575) := join (a:=107905) (n:=192) (m:=192) (z:=(-22834)) (w:=(-17741)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 7) 107713 576 (-67326) := join (a:=107713) (n:=192) (m:=384) (z:=(-26751)) (w:=(-40575)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 7) 107329 960 (-95306) := join (a:=107329) (n:=384) (m:=576) (z:=(-27980)) (w:=(-67326)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 7) 106369 1920 (-132849) := join (a:=106369) (n:=960) (m:=960) (z:=(-37543)) (w:=(-95306)) s42_47 s47_52
private theorem s52_53 : Sum (candidate 7) 108289 192 (-26930) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 7) 108481 192 (-22669) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 7) 108289 384 (-49599) := join (a:=108289) (n:=192) (m:=192) (z:=(-26930)) (w:=(-22669)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 7) 108673 192 (-15124) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 7) 108865 192 (-17648) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 7) 109057 192 (-15543) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 7) 108865 384 (-33191) := join (a:=108865) (n:=192) (m:=192) (z:=(-17648)) (w:=(-15543)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 7) 108673 576 (-48315) := join (a:=108673) (n:=192) (m:=384) (z:=(-15124)) (w:=(-33191)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 7) 108289 960 (-97914) := join (a:=108289) (n:=384) (m:=576) (z:=(-49599)) (w:=(-48315)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 7) 109249 192 (-19393) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 7) 109441 192 (-23920) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 7) 109633 192 (-18559) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 7) 109441 384 (-42479) := join (a:=109441) (n:=192) (m:=192) (z:=(-23920)) (w:=(-18559)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 7) 109249 576 (-61872) := join (a:=109249) (n:=192) (m:=384) (z:=(-19393)) (w:=(-42479)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 7) 109825 192 (-19286) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 7) 110017 192 (-23397) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 7) 110209 192 (-24512) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 7) 110017 384 (-47909) := join (a:=110017) (n:=192) (m:=192) (z:=(-23397)) (w:=(-24512)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 7) 109825 576 (-67195) := join (a:=109825) (n:=192) (m:=384) (z:=(-19286)) (w:=(-47909)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 7) 109249 1152 (-129067) := join (a:=109249) (n:=576) (m:=576) (z:=(-61872)) (w:=(-67195)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 7) 108289 2112 (-226981) := join (a:=108289) (n:=960) (m:=1152) (z:=(-97914)) (w:=(-129067)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 7) 106369 4032 (-359830) := join (a:=106369) (n:=1920) (m:=2112) (z:=(-132849)) (w:=(-226981)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 7) 110401 192 (-32935) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 7) 110593 192 (-33209) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 7) 110401 384 (-66144) := join (a:=110401) (n:=192) (m:=192) (z:=(-32935)) (w:=(-33209)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 7) 110785 192 (-37843) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 7) 110977 192 (-39901) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 7) 111169 192 (-32364) := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 7) 110977 384 (-72265) := join (a:=110977) (n:=192) (m:=192) (z:=(-39901)) (w:=(-32364)) s66_67 s67_68
private theorem s65_68 : Sum (candidate 7) 110785 576 (-110108) := join (a:=110785) (n:=192) (m:=384) (z:=(-37843)) (w:=(-72265)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 7) 110401 960 (-176252) := join (a:=110401) (n:=384) (m:=576) (z:=(-66144)) (w:=(-110108)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 7) 111361 192 (-30788) := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 7) 111553 192 (-29834) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 7) 111745 192 (-22746) := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 7) 111553 384 (-52580) := join (a:=111553) (n:=192) (m:=192) (z:=(-29834)) (w:=(-22746)) s69_70 s70_71
private theorem s68_71 : Sum (candidate 7) 111361 576 (-83368) := join (a:=111361) (n:=192) (m:=384) (z:=(-30788)) (w:=(-52580)) s68_69 s69_71
private theorem s71_72 : Sum (candidate 7) 111937 192 (-23622) := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 7) 112129 192 (-31123) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 7) 112321 192 (-35935) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 7) 112129 384 (-67058) := join (a:=112129) (n:=192) (m:=192) (z:=(-31123)) (w:=(-35935)) s72_73 s73_74
private theorem s71_74 : Sum (candidate 7) 111937 576 (-90680) := join (a:=111937) (n:=192) (m:=384) (z:=(-23622)) (w:=(-67058)) s71_72 s72_74
private theorem s68_74 : Sum (candidate 7) 111361 1152 (-174048) := join (a:=111361) (n:=576) (m:=576) (z:=(-83368)) (w:=(-90680)) s68_71 s71_74
private theorem s63_74 : Sum (candidate 7) 110401 2112 (-350300) := join (a:=110401) (n:=960) (m:=1152) (z:=(-176252)) (w:=(-174048)) s63_68 s68_74
private theorem s74_75 : Sum (candidate 7) 112513 192 (-40361) := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 7) 112705 192 (-35339) := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 7) 112513 384 (-75700) := join (a:=112513) (n:=192) (m:=192) (z:=(-40361)) (w:=(-35339)) s74_75 s75_76
private theorem s76_77 : Sum (candidate 7) 112897 192 (-25513) := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 7) 113089 192 (-29431) := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 7) 113281 192 (-20963) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 7) 113089 384 (-50394) := join (a:=113089) (n:=192) (m:=192) (z:=(-29431)) (w:=(-20963)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 7) 112897 576 (-75907) := join (a:=112897) (n:=192) (m:=384) (z:=(-25513)) (w:=(-50394)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 7) 112513 960 (-151607) := join (a:=112513) (n:=384) (m:=576) (z:=(-75700)) (w:=(-75907)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 7) 113473 192 (-16444) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 7) 113665 192 (-12201) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 7) 113857 192 (-9742) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 7) 113665 384 (-21943) := join (a:=113665) (n:=192) (m:=192) (z:=(-12201)) (w:=(-9742)) s80_81 s81_82
private theorem s79_82 : Sum (candidate 7) 113473 576 (-38387) := join (a:=113473) (n:=192) (m:=384) (z:=(-16444)) (w:=(-21943)) s79_80 s80_82
private theorem s82_83 : Sum (candidate 7) 114049 192 (-5676) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 7) 114241 192 (-1306) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 7) 114433 192 522 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 7) 114241 384 (-784) := join (a:=114241) (n:=192) (m:=192) (z:=(-1306)) (w:=522) s83_84 s84_85
private theorem s82_85 : Sum (candidate 7) 114049 576 (-6460) := join (a:=114049) (n:=192) (m:=384) (z:=(-5676)) (w:=(-784)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 7) 113473 1152 (-44847) := join (a:=113473) (n:=576) (m:=576) (z:=(-38387)) (w:=(-6460)) s79_82 s82_85
private theorem s74_85 : Sum (candidate 7) 112513 2112 (-196454) := join (a:=112513) (n:=960) (m:=1152) (z:=(-151607)) (w:=(-44847)) s74_79 s79_85
private theorem s63_85 : Sum (candidate 7) 110401 4224 (-546754) := join (a:=110401) (n:=2112) (m:=2112) (z:=(-350300)) (w:=(-196454)) s63_74 s74_85
private theorem s42_85 : Sum (candidate 7) 106369 8256 (-906584) := join (a:=106369) (n:=4032) (m:=4224) (z:=(-359830)) (w:=(-546754)) s42_63 s63_85
private theorem s0_85 : Sum (candidate 7) 98305 16320 (-1396035) := join (a:=98305) (n:=8064) (m:=8256) (z:=(-489451)) (w:=(-906584)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 7) 114625 192 9110 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 7) 114817 192 10146 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 7) 114625 384 19256 := join (a:=114625) (n:=192) (m:=192) (z:=9110) (w:=10146) s85_86 s86_87
private theorem s87_88 : Sum (candidate 7) 115009 192 7745 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 7) 115201 192 9791 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 7) 115393 192 13732 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 7) 115201 384 23523 := join (a:=115201) (n:=192) (m:=192) (z:=9791) (w:=13732) s88_89 s89_90
private theorem s87_90 : Sum (candidate 7) 115009 576 31268 := join (a:=115009) (n:=192) (m:=384) (z:=7745) (w:=23523) s87_88 s88_90
private theorem s85_90 : Sum (candidate 7) 114625 960 50524 := join (a:=114625) (n:=384) (m:=576) (z:=19256) (w:=31268) s85_87 s87_90
private theorem s90_91 : Sum (candidate 7) 115585 192 6013 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 7) 115777 192 (-13700) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 7) 115585 384 (-7687) := join (a:=115585) (n:=192) (m:=192) (z:=6013) (w:=(-13700)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 7) 115969 192 (-13913) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 7) 116161 192 (-10554) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 7) 116353 192 (-17046) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 7) 116161 384 (-27600) := join (a:=116161) (n:=192) (m:=192) (z:=(-10554)) (w:=(-17046)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 7) 115969 576 (-41513) := join (a:=115969) (n:=192) (m:=384) (z:=(-13913)) (w:=(-27600)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 7) 115585 960 (-49200) := join (a:=115585) (n:=384) (m:=576) (z:=(-7687)) (w:=(-41513)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 7) 114625 1920 1324 := join (a:=114625) (n:=960) (m:=960) (z:=50524) (w:=(-49200)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 7) 116545 192 (-8977) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 7) 116737 192 (-13450) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 7) 116545 384 (-22427) := join (a:=116545) (n:=192) (m:=192) (z:=(-8977)) (w:=(-13450)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 7) 116929 192 (-21882) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 7) 117121 192 (-19014) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 7) 117313 192 (-19356) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 7) 117121 384 (-38370) := join (a:=117121) (n:=192) (m:=192) (z:=(-19014)) (w:=(-19356)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 7) 116929 576 (-60252) := join (a:=116929) (n:=192) (m:=384) (z:=(-21882)) (w:=(-38370)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 7) 116545 960 (-82679) := join (a:=116545) (n:=384) (m:=576) (z:=(-22427)) (w:=(-60252)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 7) 117505 192 (-15989) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 7) 117697 192 (-10392) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 7) 117889 192 (-5330) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 7) 117697 384 (-15722) := join (a:=117697) (n:=192) (m:=192) (z:=(-10392)) (w:=(-5330)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 7) 117505 576 (-31711) := join (a:=117505) (n:=192) (m:=384) (z:=(-15989)) (w:=(-15722)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 7) 118081 192 (-1941) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 7) 118273 192 (-8399) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 7) 118465 192 (-16007) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 7) 118273 384 (-24406) := join (a:=118273) (n:=192) (m:=192) (z:=(-8399)) (w:=(-16007)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 7) 118081 576 (-26347) := join (a:=118081) (n:=192) (m:=384) (z:=(-1941)) (w:=(-24406)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 7) 117505 1152 (-58058) := join (a:=117505) (n:=576) (m:=576) (z:=(-31711)) (w:=(-26347)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 7) 116545 2112 (-140737) := join (a:=116545) (n:=960) (m:=1152) (z:=(-82679)) (w:=(-58058)) s95_100 s100_106
private theorem s85_106 : Sum (candidate 7) 114625 4032 (-139413) := join (a:=114625) (n:=1920) (m:=2112) (z:=1324) (w:=(-140737)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 7) 118657 192 (-23126) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 7) 118849 192 (-23181) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 7) 118657 384 (-46307) := join (a:=118657) (n:=192) (m:=192) (z:=(-23126)) (w:=(-23181)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 7) 119041 192 (-29792) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 7) 119233 192 (-26600) := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 7) 119425 192 (-29841) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 7) 119233 384 (-56441) := join (a:=119233) (n:=192) (m:=192) (z:=(-26600)) (w:=(-29841)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 7) 119041 576 (-86233) := join (a:=119041) (n:=192) (m:=384) (z:=(-29792)) (w:=(-56441)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 7) 118657 960 (-132540) := join (a:=118657) (n:=384) (m:=576) (z:=(-46307)) (w:=(-86233)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 7) 119617 192 (-31893) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 7) 119809 192 (-30199) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 7) 120001 192 (-31384) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 7) 119809 384 (-61583) := join (a:=119809) (n:=192) (m:=192) (z:=(-30199)) (w:=(-31384)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 7) 119617 576 (-93476) := join (a:=119617) (n:=192) (m:=384) (z:=(-31893)) (w:=(-61583)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 7) 120193 192 (-28553) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 7) 120385 192 (-27977) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 7) 120577 192 (-31745) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 7) 120385 384 (-59722) := join (a:=120385) (n:=192) (m:=192) (z:=(-27977)) (w:=(-31745)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 7) 120193 576 (-88275) := join (a:=120193) (n:=192) (m:=384) (z:=(-28553)) (w:=(-59722)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 7) 119617 1152 (-181751) := join (a:=119617) (n:=576) (m:=576) (z:=(-93476)) (w:=(-88275)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 7) 118657 2112 (-314291) := join (a:=118657) (n:=960) (m:=1152) (z:=(-132540)) (w:=(-181751)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 7) 120769 192 (-19990) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 7) 120961 192 (-11400) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 7) 120769 384 (-31390) := join (a:=120769) (n:=192) (m:=192) (z:=(-19990)) (w:=(-11400)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 7) 121153 192 (-1029) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 7) 121345 192 1697 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 7) 121537 192 3583 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 7) 121345 384 5280 := join (a:=121345) (n:=192) (m:=192) (z:=1697) (w:=3583) s120_121 s121_122
private theorem s119_122 : Sum (candidate 7) 121153 576 4251 := join (a:=121153) (n:=192) (m:=384) (z:=(-1029)) (w:=5280) s119_120 s120_122
private theorem s117_122 : Sum (candidate 7) 120769 960 (-27139) := join (a:=120769) (n:=384) (m:=576) (z:=(-31390)) (w:=4251) s117_119 s119_122
private theorem s122_123 : Sum (candidate 7) 121729 192 (-4642) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 7) 121921 192 (-9898) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 7) 122113 192 (-10939) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 7) 121921 384 (-20837) := join (a:=121921) (n:=192) (m:=192) (z:=(-9898)) (w:=(-10939)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 7) 121729 576 (-25479) := join (a:=121729) (n:=192) (m:=384) (z:=(-4642)) (w:=(-20837)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 7) 122305 192 (-11180) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 7) 122497 192 (-11567) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 7) 122689 192 (-7241) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 7) 122497 384 (-18808) := join (a:=122497) (n:=192) (m:=192) (z:=(-11567)) (w:=(-7241)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 7) 122305 576 (-29988) := join (a:=122305) (n:=192) (m:=384) (z:=(-11180)) (w:=(-18808)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 7) 121729 1152 (-55467) := join (a:=121729) (n:=576) (m:=576) (z:=(-25479)) (w:=(-29988)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 7) 120769 2112 (-82606) := join (a:=120769) (n:=960) (m:=1152) (z:=(-27139)) (w:=(-55467)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 7) 118657 4224 (-396897) := join (a:=118657) (n:=2112) (m:=2112) (z:=(-314291)) (w:=(-82606)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 7) 114625 8256 (-536310) := join (a:=114625) (n:=4032) (m:=4224) (z:=(-139413)) (w:=(-396897)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 7) 122881 192 (-225) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 7) 123073 192 9635 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 7) 122881 384 9410 := join (a:=122881) (n:=192) (m:=192) (z:=(-225)) (w:=9635) s128_129 s129_130
private theorem s130_131 : Sum (candidate 7) 123265 192 11749 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 7) 123457 192 14167 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 7) 123649 192 15896 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 7) 123457 384 30063 := join (a:=123457) (n:=192) (m:=192) (z:=14167) (w:=15896) s131_132 s132_133
private theorem s130_133 : Sum (candidate 7) 123265 576 41812 := join (a:=123265) (n:=192) (m:=384) (z:=11749) (w:=30063) s130_131 s131_133
private theorem s128_133 : Sum (candidate 7) 122881 960 51222 := join (a:=122881) (n:=384) (m:=576) (z:=9410) (w:=41812) s128_130 s130_133
private theorem s133_134 : Sum (candidate 7) 123841 192 14446 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 7) 124033 192 9604 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 7) 123841 384 24050 := join (a:=123841) (n:=192) (m:=192) (z:=14446) (w:=9604) s133_134 s134_135
private theorem s135_136 : Sum (candidate 7) 124225 192 11973 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 7) 124417 192 6850 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 7) 124609 192 9257 := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 7) 124417 384 16107 := join (a:=124417) (n:=192) (m:=192) (z:=6850) (w:=9257) s136_137 s137_138
private theorem s135_138 : Sum (candidate 7) 124225 576 28080 := join (a:=124225) (n:=192) (m:=384) (z:=11973) (w:=16107) s135_136 s136_138
private theorem s133_138 : Sum (candidate 7) 123841 960 52130 := join (a:=123841) (n:=384) (m:=576) (z:=24050) (w:=28080) s133_135 s135_138
private theorem s128_138 : Sum (candidate 7) 122881 1920 103352 := join (a:=122881) (n:=960) (m:=960) (z:=51222) (w:=52130) s128_133 s133_138
private theorem s138_139 : Sum (candidate 7) 124801 192 (-141) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 7) 124993 192 (-1268) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 7) 124801 384 (-1409) := join (a:=124801) (n:=192) (m:=192) (z:=(-141)) (w:=(-1268)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 7) 125185 192 (-3171) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 7) 125377 192 (-7406) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 7) 125569 192 (-9054) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 7) 125377 384 (-16460) := join (a:=125377) (n:=192) (m:=192) (z:=(-7406)) (w:=(-9054)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 7) 125185 576 (-19631) := join (a:=125185) (n:=192) (m:=384) (z:=(-3171)) (w:=(-16460)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 7) 124801 960 (-21040) := join (a:=124801) (n:=384) (m:=576) (z:=(-1409)) (w:=(-19631)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 7) 125761 192 (-6474) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 7) 125953 192 (-87) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 7) 126145 192 7579 := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 7) 125953 384 7492 := join (a:=125953) (n:=192) (m:=192) (z:=(-87)) (w:=7579) s144_145 s145_146
private theorem s143_146 : Sum (candidate 7) 125761 576 1018 := join (a:=125761) (n:=192) (m:=384) (z:=(-6474)) (w:=7492) s143_144 s144_146
private theorem s146_147 : Sum (candidate 7) 126337 192 10119 := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 7) 126529 192 12885 := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 7) 126721 192 12606 := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 7) 126529 384 25491 := join (a:=126529) (n:=192) (m:=192) (z:=12885) (w:=12606) s147_148 s148_149
private theorem s146_149 : Sum (candidate 7) 126337 576 35610 := join (a:=126337) (n:=192) (m:=384) (z:=10119) (w:=25491) s146_147 s147_149
private theorem s143_149 : Sum (candidate 7) 125761 1152 36628 := join (a:=125761) (n:=576) (m:=576) (z:=1018) (w:=35610) s143_146 s146_149
private theorem s138_149 : Sum (candidate 7) 124801 2112 15588 := join (a:=124801) (n:=960) (m:=1152) (z:=(-21040)) (w:=36628) s138_143 s143_149
private theorem s128_149 : Sum (candidate 7) 122881 4032 118940 := join (a:=122881) (n:=1920) (m:=2112) (z:=103352) (w:=15588) s128_138 s138_149
private theorem s149_150 : Sum (candidate 7) 126913 192 8154 := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 7) 127105 192 9156 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 7) 126913 384 17310 := join (a:=126913) (n:=192) (m:=192) (z:=8154) (w:=9156) s149_150 s150_151
private theorem s151_152 : Sum (candidate 7) 127297 192 7398 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 7) 127489 192 7343 := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 7) 127681 192 (-1815) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 7) 127489 384 5528 := join (a:=127489) (n:=192) (m:=192) (z:=7343) (w:=(-1815)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 7) 127297 576 12926 := join (a:=127297) (n:=192) (m:=384) (z:=7398) (w:=5528) s151_152 s152_154
private theorem s149_154 : Sum (candidate 7) 126913 960 30236 := join (a:=126913) (n:=384) (m:=576) (z:=17310) (w:=12926) s149_151 s151_154
private theorem s154_155 : Sum (candidate 7) 127873 192 (-4760) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 7) 128065 192 (-1172) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 7) 128257 192 4415 := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 7) 128065 384 3243 := join (a:=128065) (n:=192) (m:=192) (z:=(-1172)) (w:=4415) s155_156 s156_157
private theorem s154_157 : Sum (candidate 7) 127873 576 (-1517) := join (a:=127873) (n:=192) (m:=384) (z:=(-4760)) (w:=3243) s154_155 s155_157
private theorem s157_158 : Sum (candidate 7) 128449 192 12644 := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 7) 128641 192 18903 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 7) 128833 192 26977 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 7) 128641 384 45880 := join (a:=128641) (n:=192) (m:=192) (z:=18903) (w:=26977) s158_159 s159_160
private theorem s157_160 : Sum (candidate 7) 128449 576 58524 := join (a:=128449) (n:=192) (m:=384) (z:=12644) (w:=45880) s157_158 s158_160
private theorem s154_160 : Sum (candidate 7) 127873 1152 57007 := join (a:=127873) (n:=576) (m:=576) (z:=(-1517)) (w:=58524) s154_157 s157_160
private theorem s149_160 : Sum (candidate 7) 126913 2112 87243 := join (a:=126913) (n:=960) (m:=1152) (z:=30236) (w:=57007) s149_154 s154_160
private theorem s160_161 : Sum (candidate 7) 129025 192 27689 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 7) 129217 192 31465 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 7) 129025 384 59154 := join (a:=129025) (n:=192) (m:=192) (z:=27689) (w:=31465) s160_161 s161_162
private theorem s162_163 : Sum (candidate 7) 129409 192 37244 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 7) 129601 192 38815 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 7) 129793 192 40837 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 7) 129601 384 79652 := join (a:=129601) (n:=192) (m:=192) (z:=38815) (w:=40837) s163_164 s164_165
private theorem s162_165 : Sum (candidate 7) 129409 576 116896 := join (a:=129409) (n:=192) (m:=384) (z:=37244) (w:=79652) s162_163 s163_165
private theorem s160_165 : Sum (candidate 7) 129025 960 176050 := join (a:=129025) (n:=384) (m:=576) (z:=59154) (w:=116896) s160_162 s162_165
private theorem s165_166 : Sum (candidate 7) 129985 192 36649 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 7) 130177 192 26585 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 7) 130369 192 28783 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 7) 130177 384 55368 := join (a:=130177) (n:=192) (m:=192) (z:=26585) (w:=28783) s166_167 s167_168
private theorem s165_168 : Sum (candidate 7) 129985 576 92017 := join (a:=129985) (n:=192) (m:=384) (z:=36649) (w:=55368) s165_166 s166_168
private theorem s168_169 : Sum (candidate 7) 130561 192 36550 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 7) 130753 192 45683 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 7) 130945 128 34685 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 7) 130753 320 80368 := join (a:=130753) (n:=192) (m:=128) (z:=45683) (w:=34685) s169_170 s170_171
private theorem s168_171 : Sum (candidate 7) 130561 512 116918 := join (a:=130561) (n:=192) (m:=320) (z:=36550) (w:=80368) s168_169 s169_171
private theorem s165_171 : Sum (candidate 7) 129985 1088 208935 := join (a:=129985) (n:=576) (m:=512) (z:=92017) (w:=116918) s165_168 s168_171
private theorem s160_171 : Sum (candidate 7) 129025 2048 384985 := join (a:=129025) (n:=960) (m:=1088) (z:=176050) (w:=208935) s160_165 s165_171
private theorem s149_171 : Sum (candidate 7) 126913 4160 472228 := join (a:=126913) (n:=2112) (m:=2048) (z:=87243) (w:=384985) s149_160 s160_171
private theorem s128_171 : Sum (candidate 7) 122881 8192 591168 := join (a:=122881) (n:=4032) (m:=4160) (z:=118940) (w:=472228) s128_149 s149_171
private theorem s85_171 : Sum (candidate 7) 114625 16448 54858 := join (a:=114625) (n:=8256) (m:=8192) (z:=(-536310)) (w:=591168) s85_128 s128_171
private theorem s0_171 : Sum (candidate 7) 98305 32768 (-1341177) := join (a:=98305) (n:=16320) (m:=16448) (z:=(-1396035)) (w:=54858) s0_85 s85_171
public theorem bound : Sum (candidate 7) 98305 32768 (-1341177) := s0_171
end ButheNumeric.Rect.RectHead7Part03
