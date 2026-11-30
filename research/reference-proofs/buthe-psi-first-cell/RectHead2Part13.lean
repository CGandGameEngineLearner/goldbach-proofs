module
public import RectOps
namespace ButheNumeric.Rect.RectHead2Part13
private theorem s0_1 : Sum (candidate 2) 425985 192 618 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 2) 426177 192 (-5000) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 2) 425985 384 (-4382) := join (a:=425985) (n:=192) (m:=192) (z:=618) (w:=(-5000)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 2) 426369 192 (-5591) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 2) 426561 192 (-6255) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 2) 426753 192 (-7443) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 2) 426561 384 (-13698) := join (a:=426561) (n:=192) (m:=192) (z:=(-6255)) (w:=(-7443)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 2) 426369 576 (-19289) := join (a:=426369) (n:=192) (m:=384) (z:=(-5591)) (w:=(-13698)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 2) 425985 960 (-23671) := join (a:=425985) (n:=384) (m:=576) (z:=(-4382)) (w:=(-19289)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 2) 426945 192 (-12763) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 2) 427137 192 (-9665) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 2) 426945 384 (-22428) := join (a:=426945) (n:=192) (m:=192) (z:=(-12763)) (w:=(-9665)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 2) 427329 192 (-12268) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 2) 427521 192 (-12594) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 2) 427713 192 (-10686) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 2) 427521 384 (-23280) := join (a:=427521) (n:=192) (m:=192) (z:=(-12594)) (w:=(-10686)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 2) 427329 576 (-35548) := join (a:=427329) (n:=192) (m:=384) (z:=(-12268)) (w:=(-23280)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 2) 426945 960 (-57976) := join (a:=426945) (n:=384) (m:=576) (z:=(-22428)) (w:=(-35548)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 2) 425985 1920 (-81647) := join (a:=425985) (n:=960) (m:=960) (z:=(-23671)) (w:=(-57976)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 2) 427905 192 (-8074) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 2) 428097 192 (-8290) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 2) 427905 384 (-16364) := join (a:=427905) (n:=192) (m:=192) (z:=(-8074)) (w:=(-8290)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 2) 428289 192 (-11147) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 2) 428481 192 (-13548) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 2) 428673 192 (-13935) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 2) 428481 384 (-27483) := join (a:=428481) (n:=192) (m:=192) (z:=(-13548)) (w:=(-13935)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 2) 428289 576 (-38630) := join (a:=428289) (n:=192) (m:=384) (z:=(-11147)) (w:=(-27483)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 2) 427905 960 (-54994) := join (a:=427905) (n:=384) (m:=576) (z:=(-16364)) (w:=(-38630)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 2) 428865 192 (-13921) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 2) 429057 192 (-10757) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 2) 429249 192 (-7985) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 2) 429057 384 (-18742) := join (a:=429057) (n:=192) (m:=192) (z:=(-10757)) (w:=(-7985)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 2) 428865 576 (-32663) := join (a:=428865) (n:=192) (m:=384) (z:=(-13921)) (w:=(-18742)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 2) 429441 192 (-8784) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 2) 429633 192 (-8173) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 2) 429825 192 (-6250) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 2) 429633 384 (-14423) := join (a:=429633) (n:=192) (m:=192) (z:=(-8173)) (w:=(-6250)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 2) 429441 576 (-23207) := join (a:=429441) (n:=192) (m:=384) (z:=(-8784)) (w:=(-14423)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 2) 428865 1152 (-55870) := join (a:=428865) (n:=576) (m:=576) (z:=(-32663)) (w:=(-23207)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 2) 427905 2112 (-110864) := join (a:=427905) (n:=960) (m:=1152) (z:=(-54994)) (w:=(-55870)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 2) 425985 4032 (-192511) := join (a:=425985) (n:=1920) (m:=2112) (z:=(-81647)) (w:=(-110864)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 2) 430017 192 (-2001) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 2) 430209 192 (-2658) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 2) 430017 384 (-4659) := join (a:=430017) (n:=192) (m:=192) (z:=(-2001)) (w:=(-2658)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 2) 430401 192 85 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 2) 430593 192 3816 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 2) 430785 192 7727 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 2) 430593 384 11543 := join (a:=430593) (n:=192) (m:=192) (z:=3816) (w:=7727) s24_25 s25_26
private theorem s23_26 : Sum (candidate 2) 430401 576 11628 := join (a:=430401) (n:=192) (m:=384) (z:=85) (w:=11543) s23_24 s24_26
private theorem s21_26 : Sum (candidate 2) 430017 960 6969 := join (a:=430017) (n:=384) (m:=576) (z:=(-4659)) (w:=11628) s21_23 s23_26
private theorem s26_27 : Sum (candidate 2) 430977 192 12757 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 2) 431169 192 9973 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 2) 430977 384 22730 := join (a:=430977) (n:=192) (m:=192) (z:=12757) (w:=9973) s26_27 s27_28
private theorem s28_29 : Sum (candidate 2) 431361 192 8672 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 2) 431553 192 11918 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 2) 431745 192 13473 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 2) 431553 384 25391 := join (a:=431553) (n:=192) (m:=192) (z:=11918) (w:=13473) s29_30 s30_31
private theorem s28_31 : Sum (candidate 2) 431361 576 34063 := join (a:=431361) (n:=192) (m:=384) (z:=8672) (w:=25391) s28_29 s29_31
private theorem s26_31 : Sum (candidate 2) 430977 960 56793 := join (a:=430977) (n:=384) (m:=576) (z:=22730) (w:=34063) s26_28 s28_31
private theorem s21_31 : Sum (candidate 2) 430017 1920 63762 := join (a:=430017) (n:=960) (m:=960) (z:=6969) (w:=56793) s21_26 s26_31
private theorem s31_32 : Sum (candidate 2) 431937 192 11540 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 2) 432129 192 11816 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 2) 431937 384 23356 := join (a:=431937) (n:=192) (m:=192) (z:=11540) (w:=11816) s31_32 s32_33
private theorem s33_34 : Sum (candidate 2) 432321 192 11855 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 2) 432513 192 17218 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 2) 432705 192 19271 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 2) 432513 384 36489 := join (a:=432513) (n:=192) (m:=192) (z:=17218) (w:=19271) s34_35 s35_36
private theorem s33_36 : Sum (candidate 2) 432321 576 48344 := join (a:=432321) (n:=192) (m:=384) (z:=11855) (w:=36489) s33_34 s34_36
private theorem s31_36 : Sum (candidate 2) 431937 960 71700 := join (a:=431937) (n:=384) (m:=576) (z:=23356) (w:=48344) s31_33 s33_36
private theorem s36_37 : Sum (candidate 2) 432897 192 16131 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 2) 433089 192 15501 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 2) 433281 192 13696 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 2) 433089 384 29197 := join (a:=433089) (n:=192) (m:=192) (z:=15501) (w:=13696) s37_38 s38_39
private theorem s36_39 : Sum (candidate 2) 432897 576 45328 := join (a:=432897) (n:=192) (m:=384) (z:=16131) (w:=29197) s36_37 s37_39
private theorem s39_40 : Sum (candidate 2) 433473 192 14852 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 2) 433665 192 16738 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 2) 433857 192 13366 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 2) 433665 384 30104 := join (a:=433665) (n:=192) (m:=192) (z:=16738) (w:=13366) s40_41 s41_42
private theorem s39_42 : Sum (candidate 2) 433473 576 44956 := join (a:=433473) (n:=192) (m:=384) (z:=14852) (w:=30104) s39_40 s40_42
private theorem s36_42 : Sum (candidate 2) 432897 1152 90284 := join (a:=432897) (n:=576) (m:=576) (z:=45328) (w:=44956) s36_39 s39_42
private theorem s31_42 : Sum (candidate 2) 431937 2112 161984 := join (a:=431937) (n:=960) (m:=1152) (z:=71700) (w:=90284) s31_36 s36_42
private theorem s21_42 : Sum (candidate 2) 430017 4032 225746 := join (a:=430017) (n:=1920) (m:=2112) (z:=63762) (w:=161984) s21_31 s31_42
private theorem s0_42 : Sum (candidate 2) 425985 8064 33235 := join (a:=425985) (n:=4032) (m:=4032) (z:=(-192511)) (w:=225746) s0_21 s21_42
private theorem s42_43 : Sum (candidate 2) 434049 192 9735 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 2) 434241 192 8164 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 2) 434049 384 17899 := join (a:=434049) (n:=192) (m:=192) (z:=9735) (w:=8164) s42_43 s43_44
private theorem s44_45 : Sum (candidate 2) 434433 192 10525 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 2) 434625 192 10557 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 2) 434817 192 11078 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 2) 434625 384 21635 := join (a:=434625) (n:=192) (m:=192) (z:=10557) (w:=11078) s45_46 s46_47
private theorem s44_47 : Sum (candidate 2) 434433 576 32160 := join (a:=434433) (n:=192) (m:=384) (z:=10525) (w:=21635) s44_45 s45_47
private theorem s42_47 : Sum (candidate 2) 434049 960 50059 := join (a:=434049) (n:=384) (m:=576) (z:=17899) (w:=32160) s42_44 s44_47
private theorem s47_48 : Sum (candidate 2) 435009 192 11722 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 2) 435201 192 13273 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 2) 435009 384 24995 := join (a:=435009) (n:=192) (m:=192) (z:=11722) (w:=13273) s47_48 s48_49
private theorem s49_50 : Sum (candidate 2) 435393 192 9708 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 2) 435585 192 4749 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 2) 435777 192 5876 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 2) 435585 384 10625 := join (a:=435585) (n:=192) (m:=192) (z:=4749) (w:=5876) s50_51 s51_52
private theorem s49_52 : Sum (candidate 2) 435393 576 20333 := join (a:=435393) (n:=192) (m:=384) (z:=9708) (w:=10625) s49_50 s50_52
private theorem s47_52 : Sum (candidate 2) 435009 960 45328 := join (a:=435009) (n:=384) (m:=576) (z:=24995) (w:=20333) s47_49 s49_52
private theorem s42_52 : Sum (candidate 2) 434049 1920 95387 := join (a:=434049) (n:=960) (m:=960) (z:=50059) (w:=45328) s42_47 s47_52
private theorem s52_53 : Sum (candidate 2) 435969 192 9882 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 2) 436161 192 15002 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 2) 435969 384 24884 := join (a:=435969) (n:=192) (m:=192) (z:=9882) (w:=15002) s52_53 s53_54
private theorem s54_55 : Sum (candidate 2) 436353 192 9739 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 2) 436545 192 4371 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 2) 436737 192 2718 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 2) 436545 384 7089 := join (a:=436545) (n:=192) (m:=192) (z:=4371) (w:=2718) s55_56 s56_57
private theorem s54_57 : Sum (candidate 2) 436353 576 16828 := join (a:=436353) (n:=192) (m:=384) (z:=9739) (w:=7089) s54_55 s55_57
private theorem s52_57 : Sum (candidate 2) 435969 960 41712 := join (a:=435969) (n:=384) (m:=576) (z:=24884) (w:=16828) s52_54 s54_57
private theorem s57_58 : Sum (candidate 2) 436929 192 886 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 2) 437121 192 (-2968) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 2) 437313 192 (-61) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 2) 437121 384 (-3029) := join (a:=437121) (n:=192) (m:=192) (z:=(-2968)) (w:=(-61)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 2) 436929 576 (-2143) := join (a:=436929) (n:=192) (m:=384) (z:=886) (w:=(-3029)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 2) 437505 192 (-353) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 2) 437697 192 (-3146) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 2) 437889 192 (-882) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 2) 437697 384 (-4028) := join (a:=437697) (n:=192) (m:=192) (z:=(-3146)) (w:=(-882)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 2) 437505 576 (-4381) := join (a:=437505) (n:=192) (m:=384) (z:=(-353)) (w:=(-4028)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 2) 436929 1152 (-6524) := join (a:=436929) (n:=576) (m:=576) (z:=(-2143)) (w:=(-4381)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 2) 435969 2112 35188 := join (a:=435969) (n:=960) (m:=1152) (z:=41712) (w:=(-6524)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 2) 434049 4032 130575 := join (a:=434049) (n:=1920) (m:=2112) (z:=95387) (w:=35188) s42_52 s52_63
private theorem s63_64 : Sum (candidate 2) 438081 192 (-1439) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 2) 438273 192 (-2289) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 2) 438081 384 (-3728) := join (a:=438081) (n:=192) (m:=192) (z:=(-1439)) (w:=(-2289)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 2) 438465 192 (-3287) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 2) 438657 192 (-5143) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 2) 438849 192 (-7774) := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 2) 438657 384 (-12917) := join (a:=438657) (n:=192) (m:=192) (z:=(-5143)) (w:=(-7774)) s66_67 s67_68
private theorem s65_68 : Sum (candidate 2) 438465 576 (-16204) := join (a:=438465) (n:=192) (m:=384) (z:=(-3287)) (w:=(-12917)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 2) 438081 960 (-19932) := join (a:=438081) (n:=384) (m:=576) (z:=(-3728)) (w:=(-16204)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 2) 439041 192 (-5430) := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 2) 439233 192 (-8108) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 2) 439425 192 (-11113) := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 2) 439233 384 (-19221) := join (a:=439233) (n:=192) (m:=192) (z:=(-8108)) (w:=(-11113)) s69_70 s70_71
private theorem s68_71 : Sum (candidate 2) 439041 576 (-24651) := join (a:=439041) (n:=192) (m:=384) (z:=(-5430)) (w:=(-19221)) s68_69 s69_71
private theorem s71_72 : Sum (candidate 2) 439617 192 (-10500) := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 2) 439809 192 (-7579) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 2) 440001 192 (-7318) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 2) 439809 384 (-14897) := join (a:=439809) (n:=192) (m:=192) (z:=(-7579)) (w:=(-7318)) s72_73 s73_74
private theorem s71_74 : Sum (candidate 2) 439617 576 (-25397) := join (a:=439617) (n:=192) (m:=384) (z:=(-10500)) (w:=(-14897)) s71_72 s72_74
private theorem s68_74 : Sum (candidate 2) 439041 1152 (-50048) := join (a:=439041) (n:=576) (m:=576) (z:=(-24651)) (w:=(-25397)) s68_71 s71_74
private theorem s63_74 : Sum (candidate 2) 438081 2112 (-69980) := join (a:=438081) (n:=960) (m:=1152) (z:=(-19932)) (w:=(-50048)) s63_68 s68_74
private theorem s74_75 : Sum (candidate 2) 440193 192 (-9355) := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 2) 440385 192 (-7375) := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 2) 440193 384 (-16730) := join (a:=440193) (n:=192) (m:=192) (z:=(-9355)) (w:=(-7375)) s74_75 s75_76
private theorem s76_77 : Sum (candidate 2) 440577 192 (-3768) := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 2) 440769 192 (-3010) := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 2) 440961 192 (-802) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 2) 440769 384 (-3812) := join (a:=440769) (n:=192) (m:=192) (z:=(-3010)) (w:=(-802)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 2) 440577 576 (-7580) := join (a:=440577) (n:=192) (m:=384) (z:=(-3768)) (w:=(-3812)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 2) 440193 960 (-24310) := join (a:=440193) (n:=384) (m:=576) (z:=(-16730)) (w:=(-7580)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 2) 441153 192 310 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 2) 441345 192 2917 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 2) 441537 192 4179 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 2) 441345 384 7096 := join (a:=441345) (n:=192) (m:=192) (z:=2917) (w:=4179) s80_81 s81_82
private theorem s79_82 : Sum (candidate 2) 441153 576 7406 := join (a:=441153) (n:=192) (m:=384) (z:=310) (w:=7096) s79_80 s80_82
private theorem s82_83 : Sum (candidate 2) 441729 192 7937 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 2) 441921 192 10723 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 2) 442113 192 7397 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 2) 441921 384 18120 := join (a:=441921) (n:=192) (m:=192) (z:=10723) (w:=7397) s83_84 s84_85
private theorem s82_85 : Sum (candidate 2) 441729 576 26057 := join (a:=441729) (n:=192) (m:=384) (z:=7937) (w:=18120) s82_83 s83_85
private theorem s79_85 : Sum (candidate 2) 441153 1152 33463 := join (a:=441153) (n:=576) (m:=576) (z:=7406) (w:=26057) s79_82 s82_85
private theorem s74_85 : Sum (candidate 2) 440193 2112 9153 := join (a:=440193) (n:=960) (m:=1152) (z:=(-24310)) (w:=33463) s74_79 s79_85
private theorem s63_85 : Sum (candidate 2) 438081 4224 (-60827) := join (a:=438081) (n:=2112) (m:=2112) (z:=(-69980)) (w:=9153) s63_74 s74_85
private theorem s42_85 : Sum (candidate 2) 434049 8256 69748 := join (a:=434049) (n:=4032) (m:=4224) (z:=130575) (w:=(-60827)) s42_63 s63_85
private theorem s0_85 : Sum (candidate 2) 425985 16320 102983 := join (a:=425985) (n:=8064) (m:=8256) (z:=33235) (w:=69748) s0_42 s42_85
private theorem s85_86 : Sum (candidate 2) 442305 192 9072 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 2) 442497 192 10199 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 2) 442305 384 19271 := join (a:=442305) (n:=192) (m:=192) (z:=9072) (w:=10199) s85_86 s86_87
private theorem s87_88 : Sum (candidate 2) 442689 192 14327 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 2) 442881 192 15141 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 2) 443073 192 14157 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 2) 442881 384 29298 := join (a:=442881) (n:=192) (m:=192) (z:=15141) (w:=14157) s88_89 s89_90
private theorem s87_90 : Sum (candidate 2) 442689 576 43625 := join (a:=442689) (n:=192) (m:=384) (z:=14327) (w:=29298) s87_88 s88_90
private theorem s85_90 : Sum (candidate 2) 442305 960 62896 := join (a:=442305) (n:=384) (m:=576) (z:=19271) (w:=43625) s85_87 s87_90
private theorem s90_91 : Sum (candidate 2) 443265 192 10013 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 2) 443457 192 11684 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 2) 443265 384 21697 := join (a:=443265) (n:=192) (m:=192) (z:=10013) (w:=11684) s90_91 s91_92
private theorem s92_93 : Sum (candidate 2) 443649 192 12455 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 2) 443841 192 13201 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 2) 444033 192 11964 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 2) 443841 384 25165 := join (a:=443841) (n:=192) (m:=192) (z:=13201) (w:=11964) s93_94 s94_95
private theorem s92_95 : Sum (candidate 2) 443649 576 37620 := join (a:=443649) (n:=192) (m:=384) (z:=12455) (w:=25165) s92_93 s93_95
private theorem s90_95 : Sum (candidate 2) 443265 960 59317 := join (a:=443265) (n:=384) (m:=576) (z:=21697) (w:=37620) s90_92 s92_95
private theorem s85_95 : Sum (candidate 2) 442305 1920 122213 := join (a:=442305) (n:=960) (m:=960) (z:=62896) (w:=59317) s85_90 s90_95
private theorem s95_96 : Sum (candidate 2) 444225 192 11673 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 2) 444417 192 8586 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 2) 444225 384 20259 := join (a:=444225) (n:=192) (m:=192) (z:=11673) (w:=8586) s95_96 s96_97
private theorem s97_98 : Sum (candidate 2) 444609 192 4538 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 2) 444801 192 5853 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 2) 444993 192 8721 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 2) 444801 384 14574 := join (a:=444801) (n:=192) (m:=192) (z:=5853) (w:=8721) s98_99 s99_100
private theorem s97_100 : Sum (candidate 2) 444609 576 19112 := join (a:=444609) (n:=192) (m:=384) (z:=4538) (w:=14574) s97_98 s98_100
private theorem s95_100 : Sum (candidate 2) 444225 960 39371 := join (a:=444225) (n:=384) (m:=576) (z:=20259) (w:=19112) s95_97 s97_100
private theorem s100_101 : Sum (candidate 2) 445185 192 10496 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 2) 445377 192 10299 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 2) 445569 192 8620 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 2) 445377 384 18919 := join (a:=445377) (n:=192) (m:=192) (z:=10299) (w:=8620) s101_102 s102_103
private theorem s100_103 : Sum (candidate 2) 445185 576 29415 := join (a:=445185) (n:=192) (m:=384) (z:=10496) (w:=18919) s100_101 s101_103
private theorem s103_104 : Sum (candidate 2) 445761 192 6296 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 2) 445953 192 6574 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 2) 446145 192 9212 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 2) 445953 384 15786 := join (a:=445953) (n:=192) (m:=192) (z:=6574) (w:=9212) s104_105 s105_106
private theorem s103_106 : Sum (candidate 2) 445761 576 22082 := join (a:=445761) (n:=192) (m:=384) (z:=6296) (w:=15786) s103_104 s104_106
private theorem s100_106 : Sum (candidate 2) 445185 1152 51497 := join (a:=445185) (n:=576) (m:=576) (z:=29415) (w:=22082) s100_103 s103_106
private theorem s95_106 : Sum (candidate 2) 444225 2112 90868 := join (a:=444225) (n:=960) (m:=1152) (z:=39371) (w:=51497) s95_100 s100_106
private theorem s85_106 : Sum (candidate 2) 442305 4032 213081 := join (a:=442305) (n:=1920) (m:=2112) (z:=122213) (w:=90868) s85_95 s95_106
private theorem s106_107 : Sum (candidate 2) 446337 192 9479 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 2) 446529 192 8701 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 2) 446337 384 18180 := join (a:=446337) (n:=192) (m:=192) (z:=9479) (w:=8701) s106_107 s107_108
private theorem s108_109 : Sum (candidate 2) 446721 192 991 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 2) 446913 192 (-851) := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 2) 447105 192 (-3611) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 2) 446913 384 (-4462) := join (a:=446913) (n:=192) (m:=192) (z:=(-851)) (w:=(-3611)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 2) 446721 576 (-3471) := join (a:=446721) (n:=192) (m:=384) (z:=991) (w:=(-4462)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 2) 446337 960 14709 := join (a:=446337) (n:=384) (m:=576) (z:=18180) (w:=(-3471)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 2) 447297 192 (-1384) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 2) 447489 192 (-2036) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 2) 447681 192 (-3592) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 2) 447489 384 (-5628) := join (a:=447489) (n:=192) (m:=192) (z:=(-2036)) (w:=(-3592)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 2) 447297 576 (-7012) := join (a:=447297) (n:=192) (m:=384) (z:=(-1384)) (w:=(-5628)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 2) 447873 192 (-4757) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 2) 448065 192 (-7937) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 2) 448257 192 (-6047) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 2) 448065 384 (-13984) := join (a:=448065) (n:=192) (m:=192) (z:=(-7937)) (w:=(-6047)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 2) 447873 576 (-18741) := join (a:=447873) (n:=192) (m:=384) (z:=(-4757)) (w:=(-13984)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 2) 447297 1152 (-25753) := join (a:=447297) (n:=576) (m:=576) (z:=(-7012)) (w:=(-18741)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 2) 446337 2112 (-11044) := join (a:=446337) (n:=960) (m:=1152) (z:=14709) (w:=(-25753)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 2) 448449 192 (-320) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 2) 448641 192 2678 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 2) 448449 384 2358 := join (a:=448449) (n:=192) (m:=192) (z:=(-320)) (w:=2678) s117_118 s118_119
private theorem s119_120 : Sum (candidate 2) 448833 192 4712 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 2) 449025 192 2273 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 2) 449217 192 4387 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 2) 449025 384 6660 := join (a:=449025) (n:=192) (m:=192) (z:=2273) (w:=4387) s120_121 s121_122
private theorem s119_122 : Sum (candidate 2) 448833 576 11372 := join (a:=448833) (n:=192) (m:=384) (z:=4712) (w:=6660) s119_120 s120_122
private theorem s117_122 : Sum (candidate 2) 448449 960 13730 := join (a:=448449) (n:=384) (m:=576) (z:=2358) (w:=11372) s117_119 s119_122
private theorem s122_123 : Sum (candidate 2) 449409 192 6164 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 2) 449601 192 9316 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 2) 449793 192 11386 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 2) 449601 384 20702 := join (a:=449601) (n:=192) (m:=192) (z:=9316) (w:=11386) s123_124 s124_125
private theorem s122_125 : Sum (candidate 2) 449409 576 26866 := join (a:=449409) (n:=192) (m:=384) (z:=6164) (w:=20702) s122_123 s123_125
private theorem s125_126 : Sum (candidate 2) 449985 192 15931 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 2) 450177 192 20558 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 2) 450369 192 18589 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 2) 450177 384 39147 := join (a:=450177) (n:=192) (m:=192) (z:=20558) (w:=18589) s126_127 s127_128
private theorem s125_128 : Sum (candidate 2) 449985 576 55078 := join (a:=449985) (n:=192) (m:=384) (z:=15931) (w:=39147) s125_126 s126_128
private theorem s122_128 : Sum (candidate 2) 449409 1152 81944 := join (a:=449409) (n:=576) (m:=576) (z:=26866) (w:=55078) s122_125 s125_128
private theorem s117_128 : Sum (candidate 2) 448449 2112 95674 := join (a:=448449) (n:=960) (m:=1152) (z:=13730) (w:=81944) s117_122 s122_128
private theorem s106_128 : Sum (candidate 2) 446337 4224 84630 := join (a:=446337) (n:=2112) (m:=2112) (z:=(-11044)) (w:=95674) s106_117 s117_128
private theorem s85_128 : Sum (candidate 2) 442305 8256 297711 := join (a:=442305) (n:=4032) (m:=4224) (z:=213081) (w:=84630) s85_106 s106_128
private theorem s128_129 : Sum (candidate 2) 450561 192 16682 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 2) 450753 192 20351 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 2) 450561 384 37033 := join (a:=450561) (n:=192) (m:=192) (z:=16682) (w:=20351) s128_129 s129_130
private theorem s130_131 : Sum (candidate 2) 450945 192 25650 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 2) 451137 192 27621 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 2) 451329 192 28178 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 2) 451137 384 55799 := join (a:=451137) (n:=192) (m:=192) (z:=27621) (w:=28178) s131_132 s132_133
private theorem s130_133 : Sum (candidate 2) 450945 576 81449 := join (a:=450945) (n:=192) (m:=384) (z:=25650) (w:=55799) s130_131 s131_133
private theorem s128_133 : Sum (candidate 2) 450561 960 118482 := join (a:=450561) (n:=384) (m:=576) (z:=37033) (w:=81449) s128_130 s130_133
private theorem s133_134 : Sum (candidate 2) 451521 192 26447 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 2) 451713 192 27133 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 2) 451521 384 53580 := join (a:=451521) (n:=192) (m:=192) (z:=26447) (w:=27133) s133_134 s134_135
private theorem s135_136 : Sum (candidate 2) 451905 192 27572 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 2) 452097 192 30304 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 2) 452289 192 29394 := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 2) 452097 384 59698 := join (a:=452097) (n:=192) (m:=192) (z:=30304) (w:=29394) s136_137 s137_138
private theorem s135_138 : Sum (candidate 2) 451905 576 87270 := join (a:=451905) (n:=192) (m:=384) (z:=27572) (w:=59698) s135_136 s136_138
private theorem s133_138 : Sum (candidate 2) 451521 960 140850 := join (a:=451521) (n:=384) (m:=576) (z:=53580) (w:=87270) s133_135 s135_138
private theorem s128_138 : Sum (candidate 2) 450561 1920 259332 := join (a:=450561) (n:=960) (m:=960) (z:=118482) (w:=140850) s128_133 s133_138
private theorem s138_139 : Sum (candidate 2) 452481 192 30853 := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 2) 452673 192 33168 := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 2) 452481 384 64021 := join (a:=452481) (n:=192) (m:=192) (z:=30853) (w:=33168) s138_139 s139_140
private theorem s140_141 : Sum (candidate 2) 452865 192 35316 := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 2) 453057 192 37271 := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 2) 453249 192 35841 := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 2) 453057 384 73112 := join (a:=453057) (n:=192) (m:=192) (z:=37271) (w:=35841) s141_142 s142_143
private theorem s140_143 : Sum (candidate 2) 452865 576 108428 := join (a:=452865) (n:=192) (m:=384) (z:=35316) (w:=73112) s140_141 s141_143
private theorem s138_143 : Sum (candidate 2) 452481 960 172449 := join (a:=452481) (n:=384) (m:=576) (z:=64021) (w:=108428) s138_140 s140_143
private theorem s143_144 : Sum (candidate 2) 453441 192 39856 := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 2) 453633 192 40115 := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 2) 453825 192 39172 := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 2) 453633 384 79287 := join (a:=453633) (n:=192) (m:=192) (z:=40115) (w:=39172) s144_145 s145_146
private theorem s143_146 : Sum (candidate 2) 453441 576 119143 := join (a:=453441) (n:=192) (m:=384) (z:=39856) (w:=79287) s143_144 s144_146
private theorem s146_147 : Sum (candidate 2) 454017 192 37925 := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 2) 454209 192 36222 := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 2) 454401 192 37946 := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 2) 454209 384 74168 := join (a:=454209) (n:=192) (m:=192) (z:=36222) (w:=37946) s147_148 s148_149
private theorem s146_149 : Sum (candidate 2) 454017 576 112093 := join (a:=454017) (n:=192) (m:=384) (z:=37925) (w:=74168) s146_147 s147_149
private theorem s143_149 : Sum (candidate 2) 453441 1152 231236 := join (a:=453441) (n:=576) (m:=576) (z:=119143) (w:=112093) s143_146 s146_149
private theorem s138_149 : Sum (candidate 2) 452481 2112 403685 := join (a:=452481) (n:=960) (m:=1152) (z:=172449) (w:=231236) s138_143 s143_149
private theorem s128_149 : Sum (candidate 2) 450561 4032 663017 := join (a:=450561) (n:=1920) (m:=2112) (z:=259332) (w:=403685) s128_138 s138_149
private theorem s149_150 : Sum (candidate 2) 454593 192 42838 := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 2) 454785 192 45050 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 2) 454593 384 87888 := join (a:=454593) (n:=192) (m:=192) (z:=42838) (w:=45050) s149_150 s150_151
private theorem s151_152 : Sum (candidate 2) 454977 192 39694 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 2) 455169 192 37415 := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 2) 455361 192 33814 := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 2) 455169 384 71229 := join (a:=455169) (n:=192) (m:=192) (z:=37415) (w:=33814) s152_153 s153_154
private theorem s151_154 : Sum (candidate 2) 454977 576 110923 := join (a:=454977) (n:=192) (m:=384) (z:=39694) (w:=71229) s151_152 s152_154
private theorem s149_154 : Sum (candidate 2) 454593 960 198811 := join (a:=454593) (n:=384) (m:=576) (z:=87888) (w:=110923) s149_151 s151_154
private theorem s154_155 : Sum (candidate 2) 455553 192 29358 := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 2) 455745 192 27342 := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 2) 455937 192 25613 := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 2) 455745 384 52955 := join (a:=455745) (n:=192) (m:=192) (z:=27342) (w:=25613) s155_156 s156_157
private theorem s154_157 : Sum (candidate 2) 455553 576 82313 := join (a:=455553) (n:=192) (m:=384) (z:=29358) (w:=52955) s154_155 s155_157
private theorem s157_158 : Sum (candidate 2) 456129 192 25524 := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 2) 456321 192 29362 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 2) 456513 192 29105 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 2) 456321 384 58467 := join (a:=456321) (n:=192) (m:=192) (z:=29362) (w:=29105) s158_159 s159_160
private theorem s157_160 : Sum (candidate 2) 456129 576 83991 := join (a:=456129) (n:=192) (m:=384) (z:=25524) (w:=58467) s157_158 s158_160
private theorem s154_160 : Sum (candidate 2) 455553 1152 166304 := join (a:=455553) (n:=576) (m:=576) (z:=82313) (w:=83991) s154_157 s157_160
private theorem s149_160 : Sum (candidate 2) 454593 2112 365115 := join (a:=454593) (n:=960) (m:=1152) (z:=198811) (w:=166304) s149_154 s154_160
private theorem s160_161 : Sum (candidate 2) 456705 192 27815 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 2) 456897 192 31594 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 2) 456705 384 59409 := join (a:=456705) (n:=192) (m:=192) (z:=27815) (w:=31594) s160_161 s161_162
private theorem s162_163 : Sum (candidate 2) 457089 192 34124 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 2) 457281 192 37347 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 2) 457473 192 41482 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 2) 457281 384 78829 := join (a:=457281) (n:=192) (m:=192) (z:=37347) (w:=41482) s163_164 s164_165
private theorem s162_165 : Sum (candidate 2) 457089 576 112953 := join (a:=457089) (n:=192) (m:=384) (z:=34124) (w:=78829) s162_163 s163_165
private theorem s160_165 : Sum (candidate 2) 456705 960 172362 := join (a:=456705) (n:=384) (m:=576) (z:=59409) (w:=112953) s160_162 s162_165
private theorem s165_166 : Sum (candidate 2) 457665 192 40974 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 2) 457857 192 43766 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 2) 458049 192 50326 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 2) 457857 384 94092 := join (a:=457857) (n:=192) (m:=192) (z:=43766) (w:=50326) s166_167 s167_168
private theorem s165_168 : Sum (candidate 2) 457665 576 135066 := join (a:=457665) (n:=192) (m:=384) (z:=40974) (w:=94092) s165_166 s166_168
private theorem s168_169 : Sum (candidate 2) 458241 192 53763 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 2) 458433 192 52091 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 2) 458625 128 33505 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 2) 458433 320 85596 := join (a:=458433) (n:=192) (m:=128) (z:=52091) (w:=33505) s169_170 s170_171
private theorem s168_171 : Sum (candidate 2) 458241 512 139359 := join (a:=458241) (n:=192) (m:=320) (z:=53763) (w:=85596) s168_169 s169_171
private theorem s165_171 : Sum (candidate 2) 457665 1088 274425 := join (a:=457665) (n:=576) (m:=512) (z:=135066) (w:=139359) s165_168 s168_171
private theorem s160_171 : Sum (candidate 2) 456705 2048 446787 := join (a:=456705) (n:=960) (m:=1088) (z:=172362) (w:=274425) s160_165 s165_171
private theorem s149_171 : Sum (candidate 2) 454593 4160 811902 := join (a:=454593) (n:=2112) (m:=2048) (z:=365115) (w:=446787) s149_160 s160_171
private theorem s128_171 : Sum (candidate 2) 450561 8192 1474919 := join (a:=450561) (n:=4032) (m:=4160) (z:=663017) (w:=811902) s128_149 s149_171
private theorem s85_171 : Sum (candidate 2) 442305 16448 1772630 := join (a:=442305) (n:=8256) (m:=8192) (z:=297711) (w:=1474919) s85_128 s128_171
private theorem s0_171 : Sum (candidate 2) 425985 32768 1875613 := join (a:=425985) (n:=16320) (m:=16448) (z:=102983) (w:=1772630) s0_85 s85_171
public theorem bound : Sum (candidate 2) 425985 32768 1875613 := s0_171
end ButheNumeric.Rect.RectHead2Part13
