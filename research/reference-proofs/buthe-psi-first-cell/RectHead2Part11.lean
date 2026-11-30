module
public import RectOps
namespace ButheNumeric.Rect.RectHead2Part11
private theorem s0_1 : Sum (candidate 2) 360449 192 (-24946) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 2) 360641 192 (-23990) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 2) 360449 384 (-48936) := join (a:=360449) (n:=192) (m:=192) (z:=(-24946)) (w:=(-23990)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 2) 360833 192 (-18783) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 2) 361025 192 (-13312) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 2) 361217 192 (-14334) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 2) 361025 384 (-27646) := join (a:=361025) (n:=192) (m:=192) (z:=(-13312)) (w:=(-14334)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 2) 360833 576 (-46429) := join (a:=360833) (n:=192) (m:=384) (z:=(-18783)) (w:=(-27646)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 2) 360449 960 (-95365) := join (a:=360449) (n:=384) (m:=576) (z:=(-48936)) (w:=(-46429)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 2) 361409 192 (-18730) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 2) 361601 192 (-26114) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 2) 361409 384 (-44844) := join (a:=361409) (n:=192) (m:=192) (z:=(-18730)) (w:=(-26114)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 2) 361793 192 (-26268) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 2) 361985 192 (-21175) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 2) 362177 192 (-19247) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 2) 361985 384 (-40422) := join (a:=361985) (n:=192) (m:=192) (z:=(-21175)) (w:=(-19247)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 2) 361793 576 (-66690) := join (a:=361793) (n:=192) (m:=384) (z:=(-26268)) (w:=(-40422)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 2) 361409 960 (-111534) := join (a:=361409) (n:=384) (m:=576) (z:=(-44844)) (w:=(-66690)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 2) 360449 1920 (-206899) := join (a:=360449) (n:=960) (m:=960) (z:=(-95365)) (w:=(-111534)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 2) 362369 192 (-19739) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 2) 362561 192 (-13991) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 2) 362369 384 (-33730) := join (a:=362369) (n:=192) (m:=192) (z:=(-19739)) (w:=(-13991)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 2) 362753 192 (-7859) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 2) 362945 192 (-4823) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 2) 363137 192 (-5446) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 2) 362945 384 (-10269) := join (a:=362945) (n:=192) (m:=192) (z:=(-4823)) (w:=(-5446)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 2) 362753 576 (-18128) := join (a:=362753) (n:=192) (m:=384) (z:=(-7859)) (w:=(-10269)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 2) 362369 960 (-51858) := join (a:=362369) (n:=384) (m:=576) (z:=(-33730)) (w:=(-18128)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 2) 363329 192 (-6461) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 2) 363521 192 (-11504) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 2) 363713 192 (-7739) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 2) 363521 384 (-19243) := join (a:=363521) (n:=192) (m:=192) (z:=(-11504)) (w:=(-7739)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 2) 363329 576 (-25704) := join (a:=363329) (n:=192) (m:=384) (z:=(-6461)) (w:=(-19243)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 2) 363905 192 (-5707) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 2) 364097 192 (-917) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 2) 364289 192 (-2066) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 2) 364097 384 (-2983) := join (a:=364097) (n:=192) (m:=192) (z:=(-917)) (w:=(-2066)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 2) 363905 576 (-8690) := join (a:=363905) (n:=192) (m:=384) (z:=(-5707)) (w:=(-2983)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 2) 363329 1152 (-34394) := join (a:=363329) (n:=576) (m:=576) (z:=(-25704)) (w:=(-8690)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 2) 362369 2112 (-86252) := join (a:=362369) (n:=960) (m:=1152) (z:=(-51858)) (w:=(-34394)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 2) 360449 4032 (-293151) := join (a:=360449) (n:=1920) (m:=2112) (z:=(-206899)) (w:=(-86252)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 2) 364481 192 (-4517) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 2) 364673 192 (-3857) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 2) 364481 384 (-8374) := join (a:=364481) (n:=192) (m:=192) (z:=(-4517)) (w:=(-3857)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 2) 364865 192 (-3405) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 2) 365057 192 (-4374) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 2) 365249 192 (-381) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 2) 365057 384 (-4755) := join (a:=365057) (n:=192) (m:=192) (z:=(-4374)) (w:=(-381)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 2) 364865 576 (-8160) := join (a:=364865) (n:=192) (m:=384) (z:=(-3405)) (w:=(-4755)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 2) 364481 960 (-16534) := join (a:=364481) (n:=384) (m:=576) (z:=(-8374)) (w:=(-8160)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 2) 365441 192 3544 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 2) 365633 192 3776 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 2) 365441 384 7320 := join (a:=365441) (n:=192) (m:=192) (z:=3544) (w:=3776) s26_27 s27_28
private theorem s28_29 : Sum (candidate 2) 365825 192 3521 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 2) 366017 192 2135 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 2) 366209 192 1687 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 2) 366017 384 3822 := join (a:=366017) (n:=192) (m:=192) (z:=2135) (w:=1687) s29_30 s30_31
private theorem s28_31 : Sum (candidate 2) 365825 576 7343 := join (a:=365825) (n:=192) (m:=384) (z:=3521) (w:=3822) s28_29 s29_31
private theorem s26_31 : Sum (candidate 2) 365441 960 14663 := join (a:=365441) (n:=384) (m:=576) (z:=7320) (w:=7343) s26_28 s28_31
private theorem s21_31 : Sum (candidate 2) 364481 1920 (-1871) := join (a:=364481) (n:=960) (m:=960) (z:=(-16534)) (w:=14663) s21_26 s26_31
private theorem s31_32 : Sum (candidate 2) 366401 192 (-99) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 2) 366593 192 (-54) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 2) 366401 384 (-153) := join (a:=366401) (n:=192) (m:=192) (z:=(-99)) (w:=(-54)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 2) 366785 192 252 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 2) 366977 192 3423 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 2) 367169 192 (-382) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 2) 366977 384 3041 := join (a:=366977) (n:=192) (m:=192) (z:=3423) (w:=(-382)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 2) 366785 576 3293 := join (a:=366785) (n:=192) (m:=384) (z:=252) (w:=3041) s33_34 s34_36
private theorem s31_36 : Sum (candidate 2) 366401 960 3140 := join (a:=366401) (n:=384) (m:=576) (z:=(-153)) (w:=3293) s31_33 s33_36
private theorem s36_37 : Sum (candidate 2) 367361 192 (-1312) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 2) 367553 192 3395 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 2) 367745 192 (-297) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 2) 367553 384 3098 := join (a:=367553) (n:=192) (m:=192) (z:=3395) (w:=(-297)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 2) 367361 576 1786 := join (a:=367361) (n:=192) (m:=384) (z:=(-1312)) (w:=3098) s36_37 s37_39
private theorem s39_40 : Sum (candidate 2) 367937 192 (-1263) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 2) 368129 192 296 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 2) 368321 192 (-6535) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 2) 368129 384 (-6239) := join (a:=368129) (n:=192) (m:=192) (z:=296) (w:=(-6535)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 2) 367937 576 (-7502) := join (a:=367937) (n:=192) (m:=384) (z:=(-1263)) (w:=(-6239)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 2) 367361 1152 (-5716) := join (a:=367361) (n:=576) (m:=576) (z:=1786) (w:=(-7502)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 2) 366401 2112 (-2576) := join (a:=366401) (n:=960) (m:=1152) (z:=3140) (w:=(-5716)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 2) 364481 4032 (-4447) := join (a:=364481) (n:=1920) (m:=2112) (z:=(-1871)) (w:=(-2576)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 2) 360449 8064 (-297598) := join (a:=360449) (n:=4032) (m:=4032) (z:=(-293151)) (w:=(-4447)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 2) 368513 192 (-7919) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 2) 368705 192 (-2866) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 2) 368513 384 (-10785) := join (a:=368513) (n:=192) (m:=192) (z:=(-7919)) (w:=(-2866)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 2) 368897 192 (-270) := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 2) 369089 192 (-292) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 2) 369281 192 (-1700) := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 2) 369089 384 (-1992) := join (a:=369089) (n:=192) (m:=192) (z:=(-292)) (w:=(-1700)) s45_46 s46_47
private theorem s44_47 : Sum (candidate 2) 368897 576 (-2262) := join (a:=368897) (n:=192) (m:=384) (z:=(-270)) (w:=(-1992)) s44_45 s45_47
private theorem s42_47 : Sum (candidate 2) 368513 960 (-13047) := join (a:=368513) (n:=384) (m:=576) (z:=(-10785)) (w:=(-2262)) s42_44 s44_47
private theorem s47_48 : Sum (candidate 2) 369473 192 (-25) := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 2) 369665 192 (-3270) := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 2) 369473 384 (-3295) := join (a:=369473) (n:=192) (m:=192) (z:=(-25)) (w:=(-3270)) s47_48 s48_49
private theorem s49_50 : Sum (candidate 2) 369857 192 (-6698) := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 2) 370049 192 (-5146) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 2) 370241 192 (-6520) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 2) 370049 384 (-11666) := join (a:=370049) (n:=192) (m:=192) (z:=(-5146)) (w:=(-6520)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 2) 369857 576 (-18364) := join (a:=369857) (n:=192) (m:=384) (z:=(-6698)) (w:=(-11666)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 2) 369473 960 (-21659) := join (a:=369473) (n:=384) (m:=576) (z:=(-3295)) (w:=(-18364)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 2) 368513 1920 (-34706) := join (a:=368513) (n:=960) (m:=960) (z:=(-13047)) (w:=(-21659)) s42_47 s47_52
private theorem s52_53 : Sum (candidate 2) 370433 192 (-12551) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 2) 370625 192 (-12389) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 2) 370433 384 (-24940) := join (a:=370433) (n:=192) (m:=192) (z:=(-12551)) (w:=(-12389)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 2) 370817 192 (-13890) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 2) 371009 192 (-16051) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 2) 371201 192 (-17107) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 2) 371009 384 (-33158) := join (a:=371009) (n:=192) (m:=192) (z:=(-16051)) (w:=(-17107)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 2) 370817 576 (-47048) := join (a:=370817) (n:=192) (m:=384) (z:=(-13890)) (w:=(-33158)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 2) 370433 960 (-71988) := join (a:=370433) (n:=384) (m:=576) (z:=(-24940)) (w:=(-47048)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 2) 371393 192 (-19956) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 2) 371585 192 (-20661) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 2) 371777 192 (-18601) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 2) 371585 384 (-39262) := join (a:=371585) (n:=192) (m:=192) (z:=(-20661)) (w:=(-18601)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 2) 371393 576 (-59218) := join (a:=371393) (n:=192) (m:=384) (z:=(-19956)) (w:=(-39262)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 2) 371969 192 (-25485) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 2) 372161 192 (-22442) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 2) 372353 192 (-19341) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 2) 372161 384 (-41783) := join (a:=372161) (n:=192) (m:=192) (z:=(-22442)) (w:=(-19341)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 2) 371969 576 (-67268) := join (a:=371969) (n:=192) (m:=384) (z:=(-25485)) (w:=(-41783)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 2) 371393 1152 (-126486) := join (a:=371393) (n:=576) (m:=576) (z:=(-59218)) (w:=(-67268)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 2) 370433 2112 (-198474) := join (a:=370433) (n:=960) (m:=1152) (z:=(-71988)) (w:=(-126486)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 2) 368513 4032 (-233180) := join (a:=368513) (n:=1920) (m:=2112) (z:=(-34706)) (w:=(-198474)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 2) 372545 192 (-16663) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 2) 372737 192 (-16070) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 2) 372545 384 (-32733) := join (a:=372545) (n:=192) (m:=192) (z:=(-16663)) (w:=(-16070)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 2) 372929 192 (-14883) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 2) 373121 192 (-7079) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 2) 373313 192 (-5241) := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 2) 373121 384 (-12320) := join (a:=373121) (n:=192) (m:=192) (z:=(-7079)) (w:=(-5241)) s66_67 s67_68
private theorem s65_68 : Sum (candidate 2) 372929 576 (-27203) := join (a:=372929) (n:=192) (m:=384) (z:=(-14883)) (w:=(-12320)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 2) 372545 960 (-59936) := join (a:=372545) (n:=384) (m:=576) (z:=(-32733)) (w:=(-27203)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 2) 373505 192 (-5524) := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 2) 373697 192 (-7376) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 2) 373889 192 (-8451) := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 2) 373697 384 (-15827) := join (a:=373697) (n:=192) (m:=192) (z:=(-7376)) (w:=(-8451)) s69_70 s70_71
private theorem s68_71 : Sum (candidate 2) 373505 576 (-21351) := join (a:=373505) (n:=192) (m:=384) (z:=(-5524)) (w:=(-15827)) s68_69 s69_71
private theorem s71_72 : Sum (candidate 2) 374081 192 (-3261) := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 2) 374273 192 (-1405) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 2) 374465 192 (-4504) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 2) 374273 384 (-5909) := join (a:=374273) (n:=192) (m:=192) (z:=(-1405)) (w:=(-4504)) s72_73 s73_74
private theorem s71_74 : Sum (candidate 2) 374081 576 (-9170) := join (a:=374081) (n:=192) (m:=384) (z:=(-3261)) (w:=(-5909)) s71_72 s72_74
private theorem s68_74 : Sum (candidate 2) 373505 1152 (-30521) := join (a:=373505) (n:=576) (m:=576) (z:=(-21351)) (w:=(-9170)) s68_71 s71_74
private theorem s63_74 : Sum (candidate 2) 372545 2112 (-90457) := join (a:=372545) (n:=960) (m:=1152) (z:=(-59936)) (w:=(-30521)) s63_68 s68_74
private theorem s74_75 : Sum (candidate 2) 374657 192 (-8106) := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 2) 374849 192 (-6434) := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 2) 374657 384 (-14540) := join (a:=374657) (n:=192) (m:=192) (z:=(-8106)) (w:=(-6434)) s74_75 s75_76
private theorem s76_77 : Sum (candidate 2) 375041 192 (-2632) := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 2) 375233 192 288 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 2) 375425 192 1301 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 2) 375233 384 1589 := join (a:=375233) (n:=192) (m:=192) (z:=288) (w:=1301) s77_78 s78_79
private theorem s76_79 : Sum (candidate 2) 375041 576 (-1043) := join (a:=375041) (n:=192) (m:=384) (z:=(-2632)) (w:=1589) s76_77 s77_79
private theorem s74_79 : Sum (candidate 2) 374657 960 (-15583) := join (a:=374657) (n:=384) (m:=576) (z:=(-14540)) (w:=(-1043)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 2) 375617 192 (-577) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 2) 375809 192 (-6650) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 2) 376001 192 (-10082) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 2) 375809 384 (-16732) := join (a:=375809) (n:=192) (m:=192) (z:=(-6650)) (w:=(-10082)) s80_81 s81_82
private theorem s79_82 : Sum (candidate 2) 375617 576 (-17309) := join (a:=375617) (n:=192) (m:=384) (z:=(-577)) (w:=(-16732)) s79_80 s80_82
private theorem s82_83 : Sum (candidate 2) 376193 192 (-14704) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 2) 376385 192 (-16004) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 2) 376577 192 (-21195) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 2) 376385 384 (-37199) := join (a:=376385) (n:=192) (m:=192) (z:=(-16004)) (w:=(-21195)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 2) 376193 576 (-51903) := join (a:=376193) (n:=192) (m:=384) (z:=(-14704)) (w:=(-37199)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 2) 375617 1152 (-69212) := join (a:=375617) (n:=576) (m:=576) (z:=(-17309)) (w:=(-51903)) s79_82 s82_85
private theorem s74_85 : Sum (candidate 2) 374657 2112 (-84795) := join (a:=374657) (n:=960) (m:=1152) (z:=(-15583)) (w:=(-69212)) s74_79 s79_85
private theorem s63_85 : Sum (candidate 2) 372545 4224 (-175252) := join (a:=372545) (n:=2112) (m:=2112) (z:=(-90457)) (w:=(-84795)) s63_74 s74_85
private theorem s42_85 : Sum (candidate 2) 368513 8256 (-408432) := join (a:=368513) (n:=4032) (m:=4224) (z:=(-233180)) (w:=(-175252)) s42_63 s63_85
private theorem s0_85 : Sum (candidate 2) 360449 16320 (-706030) := join (a:=360449) (n:=8064) (m:=8256) (z:=(-297598)) (w:=(-408432)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 2) 376769 192 (-23880) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 2) 376961 192 (-27476) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 2) 376769 384 (-51356) := join (a:=376769) (n:=192) (m:=192) (z:=(-23880)) (w:=(-27476)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 2) 377153 192 (-28063) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 2) 377345 192 (-23463) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 2) 377537 192 (-29650) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 2) 377345 384 (-53113) := join (a:=377345) (n:=192) (m:=192) (z:=(-23463)) (w:=(-29650)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 2) 377153 576 (-81176) := join (a:=377153) (n:=192) (m:=384) (z:=(-28063)) (w:=(-53113)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 2) 376769 960 (-132532) := join (a:=376769) (n:=384) (m:=576) (z:=(-51356)) (w:=(-81176)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 2) 377729 192 (-27028) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 2) 377921 192 (-21559) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 2) 377729 384 (-48587) := join (a:=377729) (n:=192) (m:=192) (z:=(-27028)) (w:=(-21559)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 2) 378113 192 (-17941) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 2) 378305 192 (-14550) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 2) 378497 192 (-15679) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 2) 378305 384 (-30229) := join (a:=378305) (n:=192) (m:=192) (z:=(-14550)) (w:=(-15679)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 2) 378113 576 (-48170) := join (a:=378113) (n:=192) (m:=384) (z:=(-17941)) (w:=(-30229)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 2) 377729 960 (-96757) := join (a:=377729) (n:=384) (m:=576) (z:=(-48587)) (w:=(-48170)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 2) 376769 1920 (-229289) := join (a:=376769) (n:=960) (m:=960) (z:=(-132532)) (w:=(-96757)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 2) 378689 192 (-19420) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 2) 378881 192 (-23236) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 2) 378689 384 (-42656) := join (a:=378689) (n:=192) (m:=192) (z:=(-19420)) (w:=(-23236)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 2) 379073 192 (-25267) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 2) 379265 192 (-28785) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 2) 379457 192 (-27614) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 2) 379265 384 (-56399) := join (a:=379265) (n:=192) (m:=192) (z:=(-28785)) (w:=(-27614)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 2) 379073 576 (-81666) := join (a:=379073) (n:=192) (m:=384) (z:=(-25267)) (w:=(-56399)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 2) 378689 960 (-124322) := join (a:=378689) (n:=384) (m:=576) (z:=(-42656)) (w:=(-81666)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 2) 379649 192 (-25683) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 2) 379841 192 (-22603) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 2) 380033 192 (-20758) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 2) 379841 384 (-43361) := join (a:=379841) (n:=192) (m:=192) (z:=(-22603)) (w:=(-20758)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 2) 379649 576 (-69044) := join (a:=379649) (n:=192) (m:=384) (z:=(-25683)) (w:=(-43361)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 2) 380225 192 (-21629) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 2) 380417 192 (-14233) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 2) 380609 192 (-12285) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 2) 380417 384 (-26518) := join (a:=380417) (n:=192) (m:=192) (z:=(-14233)) (w:=(-12285)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 2) 380225 576 (-48147) := join (a:=380225) (n:=192) (m:=384) (z:=(-21629)) (w:=(-26518)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 2) 379649 1152 (-117191) := join (a:=379649) (n:=576) (m:=576) (z:=(-69044)) (w:=(-48147)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 2) 378689 2112 (-241513) := join (a:=378689) (n:=960) (m:=1152) (z:=(-124322)) (w:=(-117191)) s95_100 s100_106
private theorem s85_106 : Sum (candidate 2) 376769 4032 (-470802) := join (a:=376769) (n:=1920) (m:=2112) (z:=(-229289)) (w:=(-241513)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 2) 380801 192 (-16814) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 2) 380993 192 (-16468) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 2) 380801 384 (-33282) := join (a:=380801) (n:=192) (m:=192) (z:=(-16814)) (w:=(-16468)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 2) 381185 192 (-18563) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 2) 381377 192 (-19005) := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 2) 381569 192 (-15582) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 2) 381377 384 (-34587) := join (a:=381377) (n:=192) (m:=192) (z:=(-19005)) (w:=(-15582)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 2) 381185 576 (-53150) := join (a:=381185) (n:=192) (m:=384) (z:=(-18563)) (w:=(-34587)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 2) 380801 960 (-86432) := join (a:=380801) (n:=384) (m:=576) (z:=(-33282)) (w:=(-53150)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 2) 381761 192 (-15690) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 2) 381953 192 (-16490) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 2) 382145 192 (-14664) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 2) 381953 384 (-31154) := join (a:=381953) (n:=192) (m:=192) (z:=(-16490)) (w:=(-14664)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 2) 381761 576 (-46844) := join (a:=381761) (n:=192) (m:=384) (z:=(-15690)) (w:=(-31154)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 2) 382337 192 (-17023) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 2) 382529 192 (-21463) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 2) 382721 192 (-19073) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 2) 382529 384 (-40536) := join (a:=382529) (n:=192) (m:=192) (z:=(-21463)) (w:=(-19073)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 2) 382337 576 (-57559) := join (a:=382337) (n:=192) (m:=384) (z:=(-17023)) (w:=(-40536)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 2) 381761 1152 (-104403) := join (a:=381761) (n:=576) (m:=576) (z:=(-46844)) (w:=(-57559)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 2) 380801 2112 (-190835) := join (a:=380801) (n:=960) (m:=1152) (z:=(-86432)) (w:=(-104403)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 2) 382913 192 (-19344) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 2) 383105 192 (-25108) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 2) 382913 384 (-44452) := join (a:=382913) (n:=192) (m:=192) (z:=(-19344)) (w:=(-25108)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 2) 383297 192 (-26168) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 2) 383489 192 (-22587) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 2) 383681 192 (-18830) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 2) 383489 384 (-41417) := join (a:=383489) (n:=192) (m:=192) (z:=(-22587)) (w:=(-18830)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 2) 383297 576 (-67585) := join (a:=383297) (n:=192) (m:=384) (z:=(-26168)) (w:=(-41417)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 2) 382913 960 (-112037) := join (a:=382913) (n:=384) (m:=576) (z:=(-44452)) (w:=(-67585)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 2) 383873 192 (-19408) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 2) 384065 192 (-17672) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 2) 384257 192 (-18462) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 2) 384065 384 (-36134) := join (a:=384065) (n:=192) (m:=192) (z:=(-17672)) (w:=(-18462)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 2) 383873 576 (-55542) := join (a:=383873) (n:=192) (m:=384) (z:=(-19408)) (w:=(-36134)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 2) 384449 192 (-16335) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 2) 384641 192 (-18125) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 2) 384833 192 (-23351) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 2) 384641 384 (-41476) := join (a:=384641) (n:=192) (m:=192) (z:=(-18125)) (w:=(-23351)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 2) 384449 576 (-57811) := join (a:=384449) (n:=192) (m:=384) (z:=(-16335)) (w:=(-41476)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 2) 383873 1152 (-113353) := join (a:=383873) (n:=576) (m:=576) (z:=(-55542)) (w:=(-57811)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 2) 382913 2112 (-225390) := join (a:=382913) (n:=960) (m:=1152) (z:=(-112037)) (w:=(-113353)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 2) 380801 4224 (-416225) := join (a:=380801) (n:=2112) (m:=2112) (z:=(-190835)) (w:=(-225390)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 2) 376769 8256 (-887027) := join (a:=376769) (n:=4032) (m:=4224) (z:=(-470802)) (w:=(-416225)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 2) 385025 192 (-24119) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 2) 385217 192 (-25989) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 2) 385025 384 (-50108) := join (a:=385025) (n:=192) (m:=192) (z:=(-24119)) (w:=(-25989)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 2) 385409 192 (-22072) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 2) 385601 192 (-20750) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 2) 385793 192 (-24433) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 2) 385601 384 (-45183) := join (a:=385601) (n:=192) (m:=192) (z:=(-20750)) (w:=(-24433)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 2) 385409 576 (-67255) := join (a:=385409) (n:=192) (m:=384) (z:=(-22072)) (w:=(-45183)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 2) 385025 960 (-117363) := join (a:=385025) (n:=384) (m:=576) (z:=(-50108)) (w:=(-67255)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 2) 385985 192 (-24347) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 2) 386177 192 (-25336) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 2) 385985 384 (-49683) := join (a:=385985) (n:=192) (m:=192) (z:=(-24347)) (w:=(-25336)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 2) 386369 192 (-30642) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 2) 386561 192 (-33422) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 2) 386753 192 (-33931) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 2) 386561 384 (-67353) := join (a:=386561) (n:=192) (m:=192) (z:=(-33422)) (w:=(-33931)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 2) 386369 576 (-97995) := join (a:=386369) (n:=192) (m:=384) (z:=(-30642)) (w:=(-67353)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 2) 385985 960 (-147678) := join (a:=385985) (n:=384) (m:=576) (z:=(-49683)) (w:=(-97995)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 2) 385025 1920 (-265041) := join (a:=385025) (n:=960) (m:=960) (z:=(-117363)) (w:=(-147678)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 2) 386945 192 (-33514) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 2) 387137 192 (-34970) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 2) 386945 384 (-68484) := join (a:=386945) (n:=192) (m:=192) (z:=(-33514)) (w:=(-34970)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 2) 387329 192 (-31394) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 2) 387521 192 (-32104) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 2) 387713 192 (-35403) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 2) 387521 384 (-67507) := join (a:=387521) (n:=192) (m:=192) (z:=(-32104)) (w:=(-35403)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 2) 387329 576 (-98901) := join (a:=387329) (n:=192) (m:=384) (z:=(-31394)) (w:=(-67507)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 2) 386945 960 (-167385) := join (a:=386945) (n:=384) (m:=576) (z:=(-68484)) (w:=(-98901)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 2) 387905 192 (-36568) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 2) 388097 192 (-39591) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 2) 388289 192 (-40036) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 2) 388097 384 (-79627) := join (a:=388097) (n:=192) (m:=192) (z:=(-39591)) (w:=(-40036)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 2) 387905 576 (-116195) := join (a:=387905) (n:=192) (m:=384) (z:=(-36568)) (w:=(-79627)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 2) 388481 192 (-38642) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 2) 388673 192 (-41065) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 2) 388865 192 (-40554) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 2) 388673 384 (-81619) := join (a:=388673) (n:=192) (m:=192) (z:=(-41065)) (w:=(-40554)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 2) 388481 576 (-120261) := join (a:=388481) (n:=192) (m:=384) (z:=(-38642)) (w:=(-81619)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 2) 387905 1152 (-236456) := join (a:=387905) (n:=576) (m:=576) (z:=(-116195)) (w:=(-120261)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 2) 386945 2112 (-403841) := join (a:=386945) (n:=960) (m:=1152) (z:=(-167385)) (w:=(-236456)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 2) 385025 4032 (-668882) := join (a:=385025) (n:=1920) (m:=2112) (z:=(-265041)) (w:=(-403841)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 2) 389057 192 (-34634) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 2) 389249 192 (-32200) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 2) 389057 384 (-66834) := join (a:=389057) (n:=192) (m:=192) (z:=(-34634)) (w:=(-32200)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 2) 389441 192 (-30426) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 2) 389633 192 (-32604) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 2) 389825 192 (-32404) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 2) 389633 384 (-65008) := join (a:=389633) (n:=192) (m:=192) (z:=(-32604)) (w:=(-32404)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 2) 389441 576 (-95434) := join (a:=389441) (n:=192) (m:=384) (z:=(-30426)) (w:=(-65008)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 2) 389057 960 (-162268) := join (a:=389057) (n:=384) (m:=576) (z:=(-66834)) (w:=(-95434)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 2) 390017 192 (-30810) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 2) 390209 192 (-28950) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 2) 390401 192 (-31025) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 2) 390209 384 (-59975) := join (a:=390209) (n:=192) (m:=192) (z:=(-28950)) (w:=(-31025)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 2) 390017 576 (-90785) := join (a:=390017) (n:=192) (m:=384) (z:=(-30810)) (w:=(-59975)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 2) 390593 192 (-32777) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 2) 390785 192 (-27005) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 2) 390977 192 (-26814) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 2) 390785 384 (-53819) := join (a:=390785) (n:=192) (m:=192) (z:=(-27005)) (w:=(-26814)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 2) 390593 576 (-86596) := join (a:=390593) (n:=192) (m:=384) (z:=(-32777)) (w:=(-53819)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 2) 390017 1152 (-177381) := join (a:=390017) (n:=576) (m:=576) (z:=(-90785)) (w:=(-86596)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 2) 389057 2112 (-339649) := join (a:=389057) (n:=960) (m:=1152) (z:=(-162268)) (w:=(-177381)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 2) 391169 192 (-23544) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 2) 391361 192 (-23315) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 2) 391169 384 (-46859) := join (a:=391169) (n:=192) (m:=192) (z:=(-23544)) (w:=(-23315)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 2) 391553 192 (-20638) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 2) 391745 192 (-19320) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 2) 391937 192 (-19204) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 2) 391745 384 (-38524) := join (a:=391745) (n:=192) (m:=192) (z:=(-19320)) (w:=(-19204)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 2) 391553 576 (-59162) := join (a:=391553) (n:=192) (m:=384) (z:=(-20638)) (w:=(-38524)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 2) 391169 960 (-106021) := join (a:=391169) (n:=384) (m:=576) (z:=(-46859)) (w:=(-59162)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 2) 392129 192 (-26702) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 2) 392321 192 (-32233) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 2) 392513 192 (-31299) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 2) 392321 384 (-63532) := join (a:=392321) (n:=192) (m:=192) (z:=(-32233)) (w:=(-31299)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 2) 392129 576 (-90234) := join (a:=392129) (n:=192) (m:=384) (z:=(-26702)) (w:=(-63532)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 2) 392705 192 (-30261) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 2) 392897 192 (-30754) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 2) 393089 128 (-22833) := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 2) 392897 320 (-53587) := join (a:=392897) (n:=192) (m:=128) (z:=(-30754)) (w:=(-22833)) s169_170 s170_171
private theorem s168_171 : Sum (candidate 2) 392705 512 (-83848) := join (a:=392705) (n:=192) (m:=320) (z:=(-30261)) (w:=(-53587)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 2) 392129 1088 (-174082) := join (a:=392129) (n:=576) (m:=512) (z:=(-90234)) (w:=(-83848)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 2) 391169 2048 (-280103) := join (a:=391169) (n:=960) (m:=1088) (z:=(-106021)) (w:=(-174082)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 2) 389057 4160 (-619752) := join (a:=389057) (n:=2112) (m:=2048) (z:=(-339649)) (w:=(-280103)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 2) 385025 8192 (-1288634) := join (a:=385025) (n:=4032) (m:=4160) (z:=(-668882)) (w:=(-619752)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 2) 376769 16448 (-2175661) := join (a:=376769) (n:=8256) (m:=8192) (z:=(-887027)) (w:=(-1288634)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 2) 360449 32768 (-2881691) := join (a:=360449) (n:=16320) (m:=16448) (z:=(-706030)) (w:=(-2175661)) s0_85 s85_171
public theorem bound : Sum (candidate 2) 360449 32768 (-2881691) := s0_171
end ButheNumeric.Rect.RectHead2Part11
