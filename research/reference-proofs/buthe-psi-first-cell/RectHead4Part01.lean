module
public import RectOps
namespace ButheNumeric.Rect.RectHead4Part01
private theorem s0_1 : Sum (candidate 4) 32769 192 (-49028) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 4) 32961 192 (-38069) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 4) 32769 384 (-87097) := join (a:=32769) (n:=192) (m:=192) (z:=(-49028)) (w:=(-38069)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 4) 33153 192 (-20645) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 4) 33345 192 (-32781) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 4) 33537 192 (-81870) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 4) 33345 384 (-114651) := join (a:=33345) (n:=192) (m:=192) (z:=(-32781)) (w:=(-81870)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 4) 33153 576 (-135296) := join (a:=33153) (n:=192) (m:=384) (z:=(-20645)) (w:=(-114651)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 4) 32769 960 (-222393) := join (a:=32769) (n:=384) (m:=576) (z:=(-87097)) (w:=(-135296)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 4) 33729 192 (-107574) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 4) 33921 192 (-122651) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 4) 33729 384 (-230225) := join (a:=33729) (n:=192) (m:=192) (z:=(-107574)) (w:=(-122651)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 4) 34113 192 (-132658) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 4) 34305 192 (-106331) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 4) 34497 192 (-109082) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 4) 34305 384 (-215413) := join (a:=34305) (n:=192) (m:=192) (z:=(-106331)) (w:=(-109082)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 4) 34113 576 (-348071) := join (a:=34113) (n:=192) (m:=384) (z:=(-132658)) (w:=(-215413)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 4) 33729 960 (-578296) := join (a:=33729) (n:=384) (m:=576) (z:=(-230225)) (w:=(-348071)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 4) 32769 1920 (-800689) := join (a:=32769) (n:=960) (m:=960) (z:=(-222393)) (w:=(-578296)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 4) 34689 192 (-135433) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 4) 34881 192 (-151877) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 4) 34689 384 (-287310) := join (a:=34689) (n:=192) (m:=192) (z:=(-135433)) (w:=(-151877)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 4) 35073 192 (-182582) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 4) 35265 192 (-135900) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 4) 35457 192 (-75186) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 4) 35265 384 (-211086) := join (a:=35265) (n:=192) (m:=192) (z:=(-135900)) (w:=(-75186)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 4) 35073 576 (-393668) := join (a:=35073) (n:=192) (m:=384) (z:=(-182582)) (w:=(-211086)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 4) 34689 960 (-680978) := join (a:=34689) (n:=384) (m:=576) (z:=(-287310)) (w:=(-393668)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 4) 35649 192 (-42912) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 4) 35841 192 (-14381) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 4) 36033 192 43489 := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 4) 35841 384 29108 := join (a:=35841) (n:=192) (m:=192) (z:=(-14381)) (w:=43489) s16_17 s17_18
private theorem s15_18 : Sum (candidate 4) 35649 576 (-13804) := join (a:=35649) (n:=192) (m:=384) (z:=(-42912)) (w:=29108) s15_16 s16_18
private theorem s18_19 : Sum (candidate 4) 36225 192 62885 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 4) 36417 192 89641 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 4) 36609 192 105668 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 4) 36417 384 195309 := join (a:=36417) (n:=192) (m:=192) (z:=89641) (w:=105668) s19_20 s20_21
private theorem s18_21 : Sum (candidate 4) 36225 576 258194 := join (a:=36225) (n:=192) (m:=384) (z:=62885) (w:=195309) s18_19 s19_21
private theorem s15_21 : Sum (candidate 4) 35649 1152 244390 := join (a:=35649) (n:=576) (m:=576) (z:=(-13804)) (w:=258194) s15_18 s18_21
private theorem s10_21 : Sum (candidate 4) 34689 2112 (-436588) := join (a:=34689) (n:=960) (m:=1152) (z:=(-680978)) (w:=244390) s10_15 s15_21
private theorem s0_21 : Sum (candidate 4) 32769 4032 (-1237277) := join (a:=32769) (n:=1920) (m:=2112) (z:=(-800689)) (w:=(-436588)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 4) 36801 192 72785 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 4) 36993 192 82416 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 4) 36801 384 155201 := join (a:=36801) (n:=192) (m:=192) (z:=72785) (w:=82416) s21_22 s22_23
private theorem s23_24 : Sum (candidate 4) 37185 192 101381 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 4) 37377 192 105597 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 4) 37569 192 121896 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 4) 37377 384 227493 := join (a:=37377) (n:=192) (m:=192) (z:=105597) (w:=121896) s24_25 s25_26
private theorem s23_26 : Sum (candidate 4) 37185 576 328874 := join (a:=37185) (n:=192) (m:=384) (z:=101381) (w:=227493) s23_24 s24_26
private theorem s21_26 : Sum (candidate 4) 36801 960 484075 := join (a:=36801) (n:=384) (m:=576) (z:=155201) (w:=328874) s21_23 s23_26
private theorem s26_27 : Sum (candidate 4) 37761 192 136665 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 4) 37953 192 167658 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 4) 37761 384 304323 := join (a:=37761) (n:=192) (m:=192) (z:=136665) (w:=167658) s26_27 s27_28
private theorem s28_29 : Sum (candidate 4) 38145 192 177013 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 4) 38337 192 174045 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 4) 38529 192 184802 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 4) 38337 384 358847 := join (a:=38337) (n:=192) (m:=192) (z:=174045) (w:=184802) s29_30 s30_31
private theorem s28_31 : Sum (candidate 4) 38145 576 535860 := join (a:=38145) (n:=192) (m:=384) (z:=177013) (w:=358847) s28_29 s29_31
private theorem s26_31 : Sum (candidate 4) 37761 960 840183 := join (a:=37761) (n:=384) (m:=576) (z:=304323) (w:=535860) s26_28 s28_31
private theorem s21_31 : Sum (candidate 4) 36801 1920 1324258 := join (a:=36801) (n:=960) (m:=960) (z:=484075) (w:=840183) s21_26 s26_31
private theorem s31_32 : Sum (candidate 4) 38721 192 172155 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 4) 38913 192 135250 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 4) 38721 384 307405 := join (a:=38721) (n:=192) (m:=192) (z:=172155) (w:=135250) s31_32 s32_33
private theorem s33_34 : Sum (candidate 4) 39105 192 91733 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 4) 39297 192 57236 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 4) 39489 192 38293 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 4) 39297 384 95529 := join (a:=39297) (n:=192) (m:=192) (z:=57236) (w:=38293) s34_35 s35_36
private theorem s33_36 : Sum (candidate 4) 39105 576 187262 := join (a:=39105) (n:=192) (m:=384) (z:=91733) (w:=95529) s33_34 s34_36
private theorem s31_36 : Sum (candidate 4) 38721 960 494667 := join (a:=38721) (n:=384) (m:=576) (z:=307405) (w:=187262) s31_33 s33_36
private theorem s36_37 : Sum (candidate 4) 39681 192 58808 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 4) 39873 192 66647 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 4) 40065 192 50351 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 4) 39873 384 116998 := join (a:=39873) (n:=192) (m:=192) (z:=66647) (w:=50351) s37_38 s38_39
private theorem s36_39 : Sum (candidate 4) 39681 576 175806 := join (a:=39681) (n:=192) (m:=384) (z:=58808) (w:=116998) s36_37 s37_39
private theorem s39_40 : Sum (candidate 4) 40257 192 36267 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 4) 40449 192 37168 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 4) 40641 192 26436 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 4) 40449 384 63604 := join (a:=40449) (n:=192) (m:=192) (z:=37168) (w:=26436) s40_41 s41_42
private theorem s39_42 : Sum (candidate 4) 40257 576 99871 := join (a:=40257) (n:=192) (m:=384) (z:=36267) (w:=63604) s39_40 s40_42
private theorem s36_42 : Sum (candidate 4) 39681 1152 275677 := join (a:=39681) (n:=576) (m:=576) (z:=175806) (w:=99871) s36_39 s39_42
private theorem s31_42 : Sum (candidate 4) 38721 2112 770344 := join (a:=38721) (n:=960) (m:=1152) (z:=494667) (w:=275677) s31_36 s36_42
private theorem s21_42 : Sum (candidate 4) 36801 4032 2094602 := join (a:=36801) (n:=1920) (m:=2112) (z:=1324258) (w:=770344) s21_31 s31_42
private theorem s0_42 : Sum (candidate 4) 32769 8064 857325 := join (a:=32769) (n:=4032) (m:=4032) (z:=(-1237277)) (w:=2094602) s0_21 s21_42
private theorem s42_43 : Sum (candidate 4) 40833 192 36570 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 4) 41025 192 45112 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 4) 40833 384 81682 := join (a:=40833) (n:=192) (m:=192) (z:=36570) (w:=45112) s42_43 s43_44
private theorem s44_45 : Sum (candidate 4) 41217 192 43940 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 4) 41409 192 29754 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 4) 41601 192 39931 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 4) 41409 384 69685 := join (a:=41409) (n:=192) (m:=192) (z:=29754) (w:=39931) s45_46 s46_47
private theorem s44_47 : Sum (candidate 4) 41217 576 113625 := join (a:=41217) (n:=192) (m:=384) (z:=43940) (w:=69685) s44_45 s45_47
private theorem s42_47 : Sum (candidate 4) 40833 960 195307 := join (a:=40833) (n:=384) (m:=576) (z:=81682) (w:=113625) s42_44 s44_47
private theorem s47_48 : Sum (candidate 4) 41793 192 47437 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 4) 41985 192 29385 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 4) 41793 384 76822 := join (a:=41793) (n:=192) (m:=192) (z:=47437) (w:=29385) s47_48 s48_49
private theorem s49_50 : Sum (candidate 4) 42177 192 58023 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 4) 42369 192 81781 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 4) 42561 192 92456 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 4) 42369 384 174237 := join (a:=42369) (n:=192) (m:=192) (z:=81781) (w:=92456) s50_51 s51_52
private theorem s49_52 : Sum (candidate 4) 42177 576 232260 := join (a:=42177) (n:=192) (m:=384) (z:=58023) (w:=174237) s49_50 s50_52
private theorem s47_52 : Sum (candidate 4) 41793 960 309082 := join (a:=41793) (n:=384) (m:=576) (z:=76822) (w:=232260) s47_49 s49_52
private theorem s42_52 : Sum (candidate 4) 40833 1920 504389 := join (a:=40833) (n:=960) (m:=960) (z:=195307) (w:=309082) s42_47 s47_52
private theorem s52_53 : Sum (candidate 4) 42753 192 100456 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 4) 42945 192 94408 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 4) 42753 384 194864 := join (a:=42753) (n:=192) (m:=192) (z:=100456) (w:=94408) s52_53 s53_54
private theorem s54_55 : Sum (candidate 4) 43137 192 88224 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 4) 43329 192 73915 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 4) 43521 192 52468 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 4) 43329 384 126383 := join (a:=43329) (n:=192) (m:=192) (z:=73915) (w:=52468) s55_56 s56_57
private theorem s54_57 : Sum (candidate 4) 43137 576 214607 := join (a:=43137) (n:=192) (m:=384) (z:=88224) (w:=126383) s54_55 s55_57
private theorem s52_57 : Sum (candidate 4) 42753 960 409471 := join (a:=42753) (n:=384) (m:=576) (z:=194864) (w:=214607) s52_54 s54_57
private theorem s57_58 : Sum (candidate 4) 43713 192 60743 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 4) 43905 192 74339 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 4) 44097 192 38893 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 4) 43905 384 113232 := join (a:=43905) (n:=192) (m:=192) (z:=74339) (w:=38893) s58_59 s59_60
private theorem s57_60 : Sum (candidate 4) 43713 576 173975 := join (a:=43713) (n:=192) (m:=384) (z:=60743) (w:=113232) s57_58 s58_60
private theorem s60_61 : Sum (candidate 4) 44289 192 14454 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 4) 44481 192 (-17831) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 4) 44673 192 (-18923) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 4) 44481 384 (-36754) := join (a:=44481) (n:=192) (m:=192) (z:=(-17831)) (w:=(-18923)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 4) 44289 576 (-22300) := join (a:=44289) (n:=192) (m:=384) (z:=14454) (w:=(-36754)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 4) 43713 1152 151675 := join (a:=43713) (n:=576) (m:=576) (z:=173975) (w:=(-22300)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 4) 42753 2112 561146 := join (a:=42753) (n:=960) (m:=1152) (z:=409471) (w:=151675) s52_57 s57_63
private theorem s42_63 : Sum (candidate 4) 40833 4032 1065535 := join (a:=40833) (n:=1920) (m:=2112) (z:=504389) (w:=561146) s42_52 s52_63
private theorem s63_64 : Sum (candidate 4) 44865 192 (-45200) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 4) 45057 192 (-72467) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 4) 44865 384 (-117667) := join (a:=44865) (n:=192) (m:=192) (z:=(-45200)) (w:=(-72467)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 4) 45249 192 (-87564) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 4) 45441 192 (-88088) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 4) 45633 192 (-107706) := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 4) 45441 384 (-195794) := join (a:=45441) (n:=192) (m:=192) (z:=(-88088)) (w:=(-107706)) s66_67 s67_68
private theorem s65_68 : Sum (candidate 4) 45249 576 (-283358) := join (a:=45249) (n:=192) (m:=384) (z:=(-87564)) (w:=(-195794)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 4) 44865 960 (-401025) := join (a:=44865) (n:=384) (m:=576) (z:=(-117667)) (w:=(-283358)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 4) 45825 192 (-94495) := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 4) 46017 192 (-98498) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 4) 46209 192 (-120709) := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 4) 46017 384 (-219207) := join (a:=46017) (n:=192) (m:=192) (z:=(-98498)) (w:=(-120709)) s69_70 s70_71
private theorem s68_71 : Sum (candidate 4) 45825 576 (-313702) := join (a:=45825) (n:=192) (m:=384) (z:=(-94495)) (w:=(-219207)) s68_69 s69_71
private theorem s71_72 : Sum (candidate 4) 46401 192 (-141321) := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 4) 46593 192 (-136909) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 4) 46785 192 (-132075) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 4) 46593 384 (-268984) := join (a:=46593) (n:=192) (m:=192) (z:=(-136909)) (w:=(-132075)) s72_73 s73_74
private theorem s71_74 : Sum (candidate 4) 46401 576 (-410305) := join (a:=46401) (n:=192) (m:=384) (z:=(-141321)) (w:=(-268984)) s71_72 s72_74
private theorem s68_74 : Sum (candidate 4) 45825 1152 (-724007) := join (a:=45825) (n:=576) (m:=576) (z:=(-313702)) (w:=(-410305)) s68_71 s71_74
private theorem s63_74 : Sum (candidate 4) 44865 2112 (-1125032) := join (a:=44865) (n:=960) (m:=1152) (z:=(-401025)) (w:=(-724007)) s63_68 s68_74
private theorem s74_75 : Sum (candidate 4) 46977 192 (-134429) := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 4) 47169 192 (-132185) := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 4) 46977 384 (-266614) := join (a:=46977) (n:=192) (m:=192) (z:=(-134429)) (w:=(-132185)) s74_75 s75_76
private theorem s76_77 : Sum (candidate 4) 47361 192 (-125238) := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 4) 47553 192 (-125988) := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 4) 47745 192 (-117151) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 4) 47553 384 (-243139) := join (a:=47553) (n:=192) (m:=192) (z:=(-125988)) (w:=(-117151)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 4) 47361 576 (-368377) := join (a:=47361) (n:=192) (m:=384) (z:=(-125238)) (w:=(-243139)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 4) 46977 960 (-634991) := join (a:=46977) (n:=384) (m:=576) (z:=(-266614)) (w:=(-368377)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 4) 47937 192 (-91607) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 4) 48129 192 (-72152) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 4) 48321 192 (-72675) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 4) 48129 384 (-144827) := join (a:=48129) (n:=192) (m:=192) (z:=(-72152)) (w:=(-72675)) s80_81 s81_82
private theorem s79_82 : Sum (candidate 4) 47937 576 (-236434) := join (a:=47937) (n:=192) (m:=384) (z:=(-91607)) (w:=(-144827)) s79_80 s80_82
private theorem s82_83 : Sum (candidate 4) 48513 192 (-80937) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 4) 48705 192 (-79997) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 4) 48897 192 (-103686) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 4) 48705 384 (-183683) := join (a:=48705) (n:=192) (m:=192) (z:=(-79997)) (w:=(-103686)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 4) 48513 576 (-264620) := join (a:=48513) (n:=192) (m:=384) (z:=(-80937)) (w:=(-183683)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 4) 47937 1152 (-501054) := join (a:=47937) (n:=576) (m:=576) (z:=(-236434)) (w:=(-264620)) s79_82 s82_85
private theorem s74_85 : Sum (candidate 4) 46977 2112 (-1136045) := join (a:=46977) (n:=960) (m:=1152) (z:=(-634991)) (w:=(-501054)) s74_79 s79_85
private theorem s63_85 : Sum (candidate 4) 44865 4224 (-2261077) := join (a:=44865) (n:=2112) (m:=2112) (z:=(-1125032)) (w:=(-1136045)) s63_74 s74_85
private theorem s42_85 : Sum (candidate 4) 40833 8256 (-1195542) := join (a:=40833) (n:=4032) (m:=4224) (z:=1065535) (w:=(-2261077)) s42_63 s63_85
private theorem s0_85 : Sum (candidate 4) 32769 16320 (-338217) := join (a:=32769) (n:=8064) (m:=8256) (z:=857325) (w:=(-1195542)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 4) 49089 192 (-117521) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 4) 49281 192 (-115157) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 4) 49089 384 (-232678) := join (a:=49089) (n:=192) (m:=192) (z:=(-117521)) (w:=(-115157)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 4) 49473 192 (-110236) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 4) 49665 192 (-120082) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 4) 49857 192 (-128534) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 4) 49665 384 (-248616) := join (a:=49665) (n:=192) (m:=192) (z:=(-120082)) (w:=(-128534)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 4) 49473 576 (-358852) := join (a:=49473) (n:=192) (m:=384) (z:=(-110236)) (w:=(-248616)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 4) 49089 960 (-591530) := join (a:=49089) (n:=384) (m:=576) (z:=(-232678)) (w:=(-358852)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 4) 50049 192 (-130363) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 4) 50241 192 (-133791) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 4) 50049 384 (-264154) := join (a:=50049) (n:=192) (m:=192) (z:=(-130363)) (w:=(-133791)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 4) 50433 192 (-114727) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 4) 50625 192 (-98140) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 4) 50817 192 (-81166) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 4) 50625 384 (-179306) := join (a:=50625) (n:=192) (m:=192) (z:=(-98140)) (w:=(-81166)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 4) 50433 576 (-294033) := join (a:=50433) (n:=192) (m:=384) (z:=(-114727)) (w:=(-179306)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 4) 50049 960 (-558187) := join (a:=50049) (n:=384) (m:=576) (z:=(-264154)) (w:=(-294033)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 4) 49089 1920 (-1149717) := join (a:=49089) (n:=960) (m:=960) (z:=(-591530)) (w:=(-558187)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 4) 51009 192 (-62691) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 4) 51201 192 (-47845) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 4) 51009 384 (-110536) := join (a:=51009) (n:=192) (m:=192) (z:=(-62691)) (w:=(-47845)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 4) 51393 192 (-34661) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 4) 51585 192 (-38863) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 4) 51777 192 (-20953) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 4) 51585 384 (-59816) := join (a:=51585) (n:=192) (m:=192) (z:=(-38863)) (w:=(-20953)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 4) 51393 576 (-94477) := join (a:=51393) (n:=192) (m:=384) (z:=(-34661)) (w:=(-59816)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 4) 51009 960 (-205013) := join (a:=51009) (n:=384) (m:=576) (z:=(-110536)) (w:=(-94477)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 4) 51969 192 (-15158) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 4) 52161 192 (-17864) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 4) 52353 192 (-17405) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 4) 52161 384 (-35269) := join (a:=52161) (n:=192) (m:=192) (z:=(-17864)) (w:=(-17405)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 4) 51969 576 (-50427) := join (a:=51969) (n:=192) (m:=384) (z:=(-15158)) (w:=(-35269)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 4) 52545 192 (-22257) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 4) 52737 192 (-5163) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 4) 52929 192 (-12151) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 4) 52737 384 (-17314) := join (a:=52737) (n:=192) (m:=192) (z:=(-5163)) (w:=(-12151)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 4) 52545 576 (-39571) := join (a:=52545) (n:=192) (m:=384) (z:=(-22257)) (w:=(-17314)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 4) 51969 1152 (-89998) := join (a:=51969) (n:=576) (m:=576) (z:=(-50427)) (w:=(-39571)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 4) 51009 2112 (-295011) := join (a:=51009) (n:=960) (m:=1152) (z:=(-205013)) (w:=(-89998)) s95_100 s100_106
private theorem s85_106 : Sum (candidate 4) 49089 4032 (-1444728) := join (a:=49089) (n:=1920) (m:=2112) (z:=(-1149717)) (w:=(-295011)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 4) 53121 192 (-10859) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 4) 53313 192 18233 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 4) 53121 384 7374 := join (a:=53121) (n:=192) (m:=192) (z:=(-10859)) (w:=18233) s106_107 s107_108
private theorem s108_109 : Sum (candidate 4) 53505 192 44560 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 4) 53697 192 30584 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 4) 53889 192 45375 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 4) 53697 384 75959 := join (a:=53697) (n:=192) (m:=192) (z:=30584) (w:=45375) s109_110 s110_111
private theorem s108_111 : Sum (candidate 4) 53505 576 120519 := join (a:=53505) (n:=192) (m:=384) (z:=44560) (w:=75959) s108_109 s109_111
private theorem s106_111 : Sum (candidate 4) 53121 960 127893 := join (a:=53121) (n:=384) (m:=576) (z:=7374) (w:=120519) s106_108 s108_111
private theorem s111_112 : Sum (candidate 4) 54081 192 51422 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 4) 54273 192 48721 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 4) 54465 192 67876 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 4) 54273 384 116597 := join (a:=54273) (n:=192) (m:=192) (z:=48721) (w:=67876) s112_113 s113_114
private theorem s111_114 : Sum (candidate 4) 54081 576 168019 := join (a:=54081) (n:=192) (m:=384) (z:=51422) (w:=116597) s111_112 s112_114
private theorem s114_115 : Sum (candidate 4) 54657 192 77575 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 4) 54849 192 102111 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 4) 55041 192 79024 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 4) 54849 384 181135 := join (a:=54849) (n:=192) (m:=192) (z:=102111) (w:=79024) s115_116 s116_117
private theorem s114_117 : Sum (candidate 4) 54657 576 258710 := join (a:=54657) (n:=192) (m:=384) (z:=77575) (w:=181135) s114_115 s115_117
private theorem s111_117 : Sum (candidate 4) 54081 1152 426729 := join (a:=54081) (n:=576) (m:=576) (z:=168019) (w:=258710) s111_114 s114_117
private theorem s106_117 : Sum (candidate 4) 53121 2112 554622 := join (a:=53121) (n:=960) (m:=1152) (z:=127893) (w:=426729) s106_111 s111_117
private theorem s117_118 : Sum (candidate 4) 55233 192 52504 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 4) 55425 192 40041 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 4) 55233 384 92545 := join (a:=55233) (n:=192) (m:=192) (z:=52504) (w:=40041) s117_118 s118_119
private theorem s119_120 : Sum (candidate 4) 55617 192 54453 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 4) 55809 192 53009 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 4) 56001 192 40284 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 4) 55809 384 93293 := join (a:=55809) (n:=192) (m:=192) (z:=53009) (w:=40284) s120_121 s121_122
private theorem s119_122 : Sum (candidate 4) 55617 576 147746 := join (a:=55617) (n:=192) (m:=384) (z:=54453) (w:=93293) s119_120 s120_122
private theorem s117_122 : Sum (candidate 4) 55233 960 240291 := join (a:=55233) (n:=384) (m:=576) (z:=92545) (w:=147746) s117_119 s119_122
private theorem s122_123 : Sum (candidate 4) 56193 192 42881 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 4) 56385 192 72034 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 4) 56577 192 88716 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 4) 56385 384 160750 := join (a:=56385) (n:=192) (m:=192) (z:=72034) (w:=88716) s123_124 s124_125
private theorem s122_125 : Sum (candidate 4) 56193 576 203631 := join (a:=56193) (n:=192) (m:=384) (z:=42881) (w:=160750) s122_123 s123_125
private theorem s125_126 : Sum (candidate 4) 56769 192 106872 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 4) 56961 192 104497 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 4) 57153 192 107365 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 4) 56961 384 211862 := join (a:=56961) (n:=192) (m:=192) (z:=104497) (w:=107365) s126_127 s127_128
private theorem s125_128 : Sum (candidate 4) 56769 576 318734 := join (a:=56769) (n:=192) (m:=384) (z:=106872) (w:=211862) s125_126 s126_128
private theorem s122_128 : Sum (candidate 4) 56193 1152 522365 := join (a:=56193) (n:=576) (m:=576) (z:=203631) (w:=318734) s122_125 s125_128
private theorem s117_128 : Sum (candidate 4) 55233 2112 762656 := join (a:=55233) (n:=960) (m:=1152) (z:=240291) (w:=522365) s117_122 s122_128
private theorem s106_128 : Sum (candidate 4) 53121 4224 1317278 := join (a:=53121) (n:=2112) (m:=2112) (z:=554622) (w:=762656) s106_117 s117_128
private theorem s85_128 : Sum (candidate 4) 49089 8256 (-127450) := join (a:=49089) (n:=4032) (m:=4224) (z:=(-1444728)) (w:=1317278) s85_106 s106_128
private theorem s128_129 : Sum (candidate 4) 57345 192 102717 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 4) 57537 192 95793 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 4) 57345 384 198510 := join (a:=57345) (n:=192) (m:=192) (z:=102717) (w:=95793) s128_129 s129_130
private theorem s130_131 : Sum (candidate 4) 57729 192 103195 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 4) 57921 192 80785 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 4) 58113 192 68412 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 4) 57921 384 149197 := join (a:=57921) (n:=192) (m:=192) (z:=80785) (w:=68412) s131_132 s132_133
private theorem s130_133 : Sum (candidate 4) 57729 576 252392 := join (a:=57729) (n:=192) (m:=384) (z:=103195) (w:=149197) s130_131 s131_133
private theorem s128_133 : Sum (candidate 4) 57345 960 450902 := join (a:=57345) (n:=384) (m:=576) (z:=198510) (w:=252392) s128_130 s130_133
private theorem s133_134 : Sum (candidate 4) 58305 192 39077 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 4) 58497 192 31007 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 4) 58305 384 70084 := join (a:=58305) (n:=192) (m:=192) (z:=39077) (w:=31007) s133_134 s134_135
private theorem s135_136 : Sum (candidate 4) 58689 192 35414 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 4) 58881 192 54184 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 4) 59073 192 63473 := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 4) 58881 384 117657 := join (a:=58881) (n:=192) (m:=192) (z:=54184) (w:=63473) s136_137 s137_138
private theorem s135_138 : Sum (candidate 4) 58689 576 153071 := join (a:=58689) (n:=192) (m:=384) (z:=35414) (w:=117657) s135_136 s136_138
private theorem s133_138 : Sum (candidate 4) 58305 960 223155 := join (a:=58305) (n:=384) (m:=576) (z:=70084) (w:=153071) s133_135 s135_138
private theorem s128_138 : Sum (candidate 4) 57345 1920 674057 := join (a:=57345) (n:=960) (m:=960) (z:=450902) (w:=223155) s128_133 s133_138
private theorem s138_139 : Sum (candidate 4) 59265 192 46801 := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 4) 59457 192 47407 := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 4) 59265 384 94208 := join (a:=59265) (n:=192) (m:=192) (z:=46801) (w:=47407) s138_139 s139_140
private theorem s140_141 : Sum (candidate 4) 59649 192 40975 := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 4) 59841 192 43992 := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 4) 60033 192 40312 := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 4) 59841 384 84304 := join (a:=59841) (n:=192) (m:=192) (z:=43992) (w:=40312) s141_142 s142_143
private theorem s140_143 : Sum (candidate 4) 59649 576 125279 := join (a:=59649) (n:=192) (m:=384) (z:=40975) (w:=84304) s140_141 s141_143
private theorem s138_143 : Sum (candidate 4) 59265 960 219487 := join (a:=59265) (n:=384) (m:=576) (z:=94208) (w:=125279) s138_140 s140_143
private theorem s143_144 : Sum (candidate 4) 60225 192 63569 := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 4) 60417 192 54628 := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 4) 60609 192 31823 := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 4) 60417 384 86451 := join (a:=60417) (n:=192) (m:=192) (z:=54628) (w:=31823) s144_145 s145_146
private theorem s143_146 : Sum (candidate 4) 60225 576 150020 := join (a:=60225) (n:=192) (m:=384) (z:=63569) (w:=86451) s143_144 s144_146
private theorem s146_147 : Sum (candidate 4) 60801 192 12843 := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 4) 60993 192 13011 := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 4) 61185 192 23206 := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 4) 60993 384 36217 := join (a:=60993) (n:=192) (m:=192) (z:=13011) (w:=23206) s147_148 s148_149
private theorem s146_149 : Sum (candidate 4) 60801 576 49060 := join (a:=60801) (n:=192) (m:=384) (z:=12843) (w:=36217) s146_147 s147_149
private theorem s143_149 : Sum (candidate 4) 60225 1152 199080 := join (a:=60225) (n:=576) (m:=576) (z:=150020) (w:=49060) s143_146 s146_149
private theorem s138_149 : Sum (candidate 4) 59265 2112 418567 := join (a:=59265) (n:=960) (m:=1152) (z:=219487) (w:=199080) s138_143 s143_149
private theorem s128_149 : Sum (candidate 4) 57345 4032 1092624 := join (a:=57345) (n:=1920) (m:=2112) (z:=674057) (w:=418567) s128_138 s138_149
private theorem s149_150 : Sum (candidate 4) 61377 192 36081 := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 4) 61569 192 23220 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 4) 61377 384 59301 := join (a:=61377) (n:=192) (m:=192) (z:=36081) (w:=23220) s149_150 s150_151
private theorem s151_152 : Sum (candidate 4) 61761 192 32977 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 4) 61953 192 59122 := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 4) 62145 192 46687 := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 4) 61953 384 105809 := join (a:=61953) (n:=192) (m:=192) (z:=59122) (w:=46687) s152_153 s153_154
private theorem s151_154 : Sum (candidate 4) 61761 576 138786 := join (a:=61761) (n:=192) (m:=384) (z:=32977) (w:=105809) s151_152 s152_154
private theorem s149_154 : Sum (candidate 4) 61377 960 198087 := join (a:=61377) (n:=384) (m:=576) (z:=59301) (w:=138786) s149_151 s151_154
private theorem s154_155 : Sum (candidate 4) 62337 192 38462 := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 4) 62529 192 25770 := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 4) 62721 192 17737 := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 4) 62529 384 43507 := join (a:=62529) (n:=192) (m:=192) (z:=25770) (w:=17737) s155_156 s156_157
private theorem s154_157 : Sum (candidate 4) 62337 576 81969 := join (a:=62337) (n:=192) (m:=384) (z:=38462) (w:=43507) s154_155 s155_157
private theorem s157_158 : Sum (candidate 4) 62913 192 8978 := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 4) 63105 192 (-4839) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 4) 63297 192 233 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 4) 63105 384 (-4606) := join (a:=63105) (n:=192) (m:=192) (z:=(-4839)) (w:=233) s158_159 s159_160
private theorem s157_160 : Sum (candidate 4) 62913 576 4372 := join (a:=62913) (n:=192) (m:=384) (z:=8978) (w:=(-4606)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 4) 62337 1152 86341 := join (a:=62337) (n:=576) (m:=576) (z:=81969) (w:=4372) s154_157 s157_160
private theorem s149_160 : Sum (candidate 4) 61377 2112 284428 := join (a:=61377) (n:=960) (m:=1152) (z:=198087) (w:=86341) s149_154 s154_160
private theorem s160_161 : Sum (candidate 4) 63489 192 22430 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 4) 63681 192 36733 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 4) 63489 384 59163 := join (a:=63489) (n:=192) (m:=192) (z:=22430) (w:=36733) s160_161 s161_162
private theorem s162_163 : Sum (candidate 4) 63873 192 33236 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 4) 64065 192 27114 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 4) 64257 192 27088 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 4) 64065 384 54202 := join (a:=64065) (n:=192) (m:=192) (z:=27114) (w:=27088) s163_164 s164_165
private theorem s162_165 : Sum (candidate 4) 63873 576 87438 := join (a:=63873) (n:=192) (m:=384) (z:=33236) (w:=54202) s162_163 s163_165
private theorem s160_165 : Sum (candidate 4) 63489 960 146601 := join (a:=63489) (n:=384) (m:=576) (z:=59163) (w:=87438) s160_162 s162_165
private theorem s165_166 : Sum (candidate 4) 64449 192 36472 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 4) 64641 192 40993 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 4) 64833 192 19507 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 4) 64641 384 60500 := join (a:=64641) (n:=192) (m:=192) (z:=40993) (w:=19507) s166_167 s167_168
private theorem s165_168 : Sum (candidate 4) 64449 576 96972 := join (a:=64449) (n:=192) (m:=384) (z:=36472) (w:=60500) s165_166 s166_168
private theorem s168_169 : Sum (candidate 4) 65025 192 21630 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 4) 65217 192 13096 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 4) 65409 128 10946 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 4) 65217 320 24042 := join (a:=65217) (n:=192) (m:=128) (z:=13096) (w:=10946) s169_170 s170_171
private theorem s168_171 : Sum (candidate 4) 65025 512 45672 := join (a:=65025) (n:=192) (m:=320) (z:=21630) (w:=24042) s168_169 s169_171
private theorem s165_171 : Sum (candidate 4) 64449 1088 142644 := join (a:=64449) (n:=576) (m:=512) (z:=96972) (w:=45672) s165_168 s168_171
private theorem s160_171 : Sum (candidate 4) 63489 2048 289245 := join (a:=63489) (n:=960) (m:=1088) (z:=146601) (w:=142644) s160_165 s165_171
private theorem s149_171 : Sum (candidate 4) 61377 4160 573673 := join (a:=61377) (n:=2112) (m:=2048) (z:=284428) (w:=289245) s149_160 s160_171
private theorem s128_171 : Sum (candidate 4) 57345 8192 1666297 := join (a:=57345) (n:=4032) (m:=4160) (z:=1092624) (w:=573673) s128_149 s149_171
private theorem s85_171 : Sum (candidate 4) 49089 16448 1538847 := join (a:=49089) (n:=8256) (m:=8192) (z:=(-127450)) (w:=1666297) s85_128 s128_171
private theorem s0_171 : Sum (candidate 4) 32769 32768 1200630 := join (a:=32769) (n:=16320) (m:=16448) (z:=(-338217)) (w:=1538847) s0_85 s85_171
public theorem bound : Sum (candidate 4) 32769 32768 1200630 := s0_171
end ButheNumeric.Rect.RectHead4Part01
