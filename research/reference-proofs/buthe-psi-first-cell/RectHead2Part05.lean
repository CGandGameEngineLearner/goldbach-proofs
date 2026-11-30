module
public import RectOps
namespace ButheNumeric.Rect.RectHead2Part05
private theorem s0_1 : Sum (candidate 2) 163841 192 69518 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 2) 164033 192 62857 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 2) 163841 384 132375 := join (a:=163841) (n:=192) (m:=192) (z:=69518) (w:=62857) s0_1 s1_2
private theorem s2_3 : Sum (candidate 2) 164225 192 59705 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 2) 164417 192 63894 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 2) 164609 192 58117 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 2) 164417 384 122011 := join (a:=164417) (n:=192) (m:=192) (z:=63894) (w:=58117) s3_4 s4_5
private theorem s2_5 : Sum (candidate 2) 164225 576 181716 := join (a:=164225) (n:=192) (m:=384) (z:=59705) (w:=122011) s2_3 s3_5
private theorem s0_5 : Sum (candidate 2) 163841 960 314091 := join (a:=163841) (n:=384) (m:=576) (z:=132375) (w:=181716) s0_2 s2_5
private theorem s5_6 : Sum (candidate 2) 164801 192 50024 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 2) 164993 192 56707 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 2) 164801 384 106731 := join (a:=164801) (n:=192) (m:=192) (z:=50024) (w:=56707) s5_6 s6_7
private theorem s7_8 : Sum (candidate 2) 165185 192 55376 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 2) 165377 192 51328 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 2) 165569 192 44459 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 2) 165377 384 95787 := join (a:=165377) (n:=192) (m:=192) (z:=51328) (w:=44459) s8_9 s9_10
private theorem s7_10 : Sum (candidate 2) 165185 576 151163 := join (a:=165185) (n:=192) (m:=384) (z:=55376) (w:=95787) s7_8 s8_10
private theorem s5_10 : Sum (candidate 2) 164801 960 257894 := join (a:=164801) (n:=384) (m:=576) (z:=106731) (w:=151163) s5_7 s7_10
private theorem s0_10 : Sum (candidate 2) 163841 1920 571985 := join (a:=163841) (n:=960) (m:=960) (z:=314091) (w:=257894) s0_5 s5_10
private theorem s10_11 : Sum (candidate 2) 165761 192 31464 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 2) 165953 192 33604 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 2) 165761 384 65068 := join (a:=165761) (n:=192) (m:=192) (z:=31464) (w:=33604) s10_11 s11_12
private theorem s12_13 : Sum (candidate 2) 166145 192 28607 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 2) 166337 192 27615 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 2) 166529 192 23806 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 2) 166337 384 51421 := join (a:=166337) (n:=192) (m:=192) (z:=27615) (w:=23806) s13_14 s14_15
private theorem s12_15 : Sum (candidate 2) 166145 576 80028 := join (a:=166145) (n:=192) (m:=384) (z:=28607) (w:=51421) s12_13 s13_15
private theorem s10_15 : Sum (candidate 2) 165761 960 145096 := join (a:=165761) (n:=384) (m:=576) (z:=65068) (w:=80028) s10_12 s12_15
private theorem s15_16 : Sum (candidate 2) 166721 192 25888 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 2) 166913 192 34957 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 2) 167105 192 27485 := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 2) 166913 384 62442 := join (a:=166913) (n:=192) (m:=192) (z:=34957) (w:=27485) s16_17 s17_18
private theorem s15_18 : Sum (candidate 2) 166721 576 88330 := join (a:=166721) (n:=192) (m:=384) (z:=25888) (w:=62442) s15_16 s16_18
private theorem s18_19 : Sum (candidate 2) 167297 192 7061 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 2) 167489 192 9589 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 2) 167681 192 13891 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 2) 167489 384 23480 := join (a:=167489) (n:=192) (m:=192) (z:=9589) (w:=13891) s19_20 s20_21
private theorem s18_21 : Sum (candidate 2) 167297 576 30541 := join (a:=167297) (n:=192) (m:=384) (z:=7061) (w:=23480) s18_19 s19_21
private theorem s15_21 : Sum (candidate 2) 166721 1152 118871 := join (a:=166721) (n:=576) (m:=576) (z:=88330) (w:=30541) s15_18 s18_21
private theorem s10_21 : Sum (candidate 2) 165761 2112 263967 := join (a:=165761) (n:=960) (m:=1152) (z:=145096) (w:=118871) s10_15 s15_21
private theorem s0_21 : Sum (candidate 2) 163841 4032 835952 := join (a:=163841) (n:=1920) (m:=2112) (z:=571985) (w:=263967) s0_10 s10_21
private theorem s21_22 : Sum (candidate 2) 167873 192 11127 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 2) 168065 192 7476 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 2) 167873 384 18603 := join (a:=167873) (n:=192) (m:=192) (z:=11127) (w:=7476) s21_22 s22_23
private theorem s23_24 : Sum (candidate 2) 168257 192 3892 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 2) 168449 192 5043 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 2) 168641 192 8814 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 2) 168449 384 13857 := join (a:=168449) (n:=192) (m:=192) (z:=5043) (w:=8814) s24_25 s25_26
private theorem s23_26 : Sum (candidate 2) 168257 576 17749 := join (a:=168257) (n:=192) (m:=384) (z:=3892) (w:=13857) s23_24 s24_26
private theorem s21_26 : Sum (candidate 2) 167873 960 36352 := join (a:=167873) (n:=384) (m:=576) (z:=18603) (w:=17749) s21_23 s23_26
private theorem s26_27 : Sum (candidate 2) 168833 192 8475 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 2) 169025 192 (-3302) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 2) 168833 384 5173 := join (a:=168833) (n:=192) (m:=192) (z:=8475) (w:=(-3302)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 2) 169217 192 (-8561) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 2) 169409 192 4524 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 2) 169601 192 8317 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 2) 169409 384 12841 := join (a:=169409) (n:=192) (m:=192) (z:=4524) (w:=8317) s29_30 s30_31
private theorem s28_31 : Sum (candidate 2) 169217 576 4280 := join (a:=169217) (n:=192) (m:=384) (z:=(-8561)) (w:=12841) s28_29 s29_31
private theorem s26_31 : Sum (candidate 2) 168833 960 9453 := join (a:=168833) (n:=384) (m:=576) (z:=5173) (w:=4280) s26_28 s28_31
private theorem s21_31 : Sum (candidate 2) 167873 1920 45805 := join (a:=167873) (n:=960) (m:=960) (z:=36352) (w:=9453) s21_26 s26_31
private theorem s31_32 : Sum (candidate 2) 169793 192 (-1264) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 2) 169985 192 (-2589) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 2) 169793 384 (-3853) := join (a:=169793) (n:=192) (m:=192) (z:=(-1264)) (w:=(-2589)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 2) 170177 192 7202 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 2) 170369 192 10220 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 2) 170561 192 6454 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 2) 170369 384 16674 := join (a:=170369) (n:=192) (m:=192) (z:=10220) (w:=6454) s34_35 s35_36
private theorem s33_36 : Sum (candidate 2) 170177 576 23876 := join (a:=170177) (n:=192) (m:=384) (z:=7202) (w:=16674) s33_34 s34_36
private theorem s31_36 : Sum (candidate 2) 169793 960 20023 := join (a:=169793) (n:=384) (m:=576) (z:=(-3853)) (w:=23876) s31_33 s33_36
private theorem s36_37 : Sum (candidate 2) 170753 192 (-619) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 2) 170945 192 (-2362) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 2) 171137 192 4253 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 2) 170945 384 1891 := join (a:=170945) (n:=192) (m:=192) (z:=(-2362)) (w:=4253) s37_38 s38_39
private theorem s36_39 : Sum (candidate 2) 170753 576 1272 := join (a:=170753) (n:=192) (m:=384) (z:=(-619)) (w:=1891) s36_37 s37_39
private theorem s39_40 : Sum (candidate 2) 171329 192 9771 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 2) 171521 192 (-1134) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 2) 171713 192 (-8926) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 2) 171521 384 (-10060) := join (a:=171521) (n:=192) (m:=192) (z:=(-1134)) (w:=(-8926)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 2) 171329 576 (-289) := join (a:=171329) (n:=192) (m:=384) (z:=9771) (w:=(-10060)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 2) 170753 1152 983 := join (a:=170753) (n:=576) (m:=576) (z:=1272) (w:=(-289)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 2) 169793 2112 21006 := join (a:=169793) (n:=960) (m:=1152) (z:=20023) (w:=983) s31_36 s36_42
private theorem s21_42 : Sum (candidate 2) 167873 4032 66811 := join (a:=167873) (n:=1920) (m:=2112) (z:=45805) (w:=21006) s21_31 s31_42
private theorem s0_42 : Sum (candidate 2) 163841 8064 902763 := join (a:=163841) (n:=4032) (m:=4032) (z:=835952) (w:=66811) s0_21 s21_42
private theorem s42_43 : Sum (candidate 2) 171905 192 (-14723) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 2) 172097 192 (-15325) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 2) 171905 384 (-30048) := join (a:=171905) (n:=192) (m:=192) (z:=(-14723)) (w:=(-15325)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 2) 172289 192 (-14405) := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 2) 172481 192 (-12447) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 2) 172673 192 (-9786) := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 2) 172481 384 (-22233) := join (a:=172481) (n:=192) (m:=192) (z:=(-12447)) (w:=(-9786)) s45_46 s46_47
private theorem s44_47 : Sum (candidate 2) 172289 576 (-36638) := join (a:=172289) (n:=192) (m:=384) (z:=(-14405)) (w:=(-22233)) s44_45 s45_47
private theorem s42_47 : Sum (candidate 2) 171905 960 (-66686) := join (a:=171905) (n:=384) (m:=576) (z:=(-30048)) (w:=(-36638)) s42_44 s44_47
private theorem s47_48 : Sum (candidate 2) 172865 192 (-13829) := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 2) 173057 192 (-17045) := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 2) 172865 384 (-30874) := join (a:=172865) (n:=192) (m:=192) (z:=(-13829)) (w:=(-17045)) s47_48 s48_49
private theorem s49_50 : Sum (candidate 2) 173249 192 (-22060) := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 2) 173441 192 (-20599) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 2) 173633 192 (-27396) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 2) 173441 384 (-47995) := join (a:=173441) (n:=192) (m:=192) (z:=(-20599)) (w:=(-27396)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 2) 173249 576 (-70055) := join (a:=173249) (n:=192) (m:=384) (z:=(-22060)) (w:=(-47995)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 2) 172865 960 (-100929) := join (a:=172865) (n:=384) (m:=576) (z:=(-30874)) (w:=(-70055)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 2) 171905 1920 (-167615) := join (a:=171905) (n:=960) (m:=960) (z:=(-66686)) (w:=(-100929)) s42_47 s47_52
private theorem s52_53 : Sum (candidate 2) 173825 192 (-43338) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 2) 174017 192 (-33863) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 2) 173825 384 (-77201) := join (a:=173825) (n:=192) (m:=192) (z:=(-43338)) (w:=(-33863)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 2) 174209 192 (-33622) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 2) 174401 192 (-30123) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 2) 174593 192 (-38791) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 2) 174401 384 (-68914) := join (a:=174401) (n:=192) (m:=192) (z:=(-30123)) (w:=(-38791)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 2) 174209 576 (-102536) := join (a:=174209) (n:=192) (m:=384) (z:=(-33622)) (w:=(-68914)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 2) 173825 960 (-179737) := join (a:=173825) (n:=384) (m:=576) (z:=(-77201)) (w:=(-102536)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 2) 174785 192 (-45200) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 2) 174977 192 (-46428) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 2) 175169 192 (-46875) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 2) 174977 384 (-93303) := join (a:=174977) (n:=192) (m:=192) (z:=(-46428)) (w:=(-46875)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 2) 174785 576 (-138503) := join (a:=174785) (n:=192) (m:=384) (z:=(-45200)) (w:=(-93303)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 2) 175361 192 (-55468) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 2) 175553 192 (-52112) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 2) 175745 192 (-42852) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 2) 175553 384 (-94964) := join (a:=175553) (n:=192) (m:=192) (z:=(-52112)) (w:=(-42852)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 2) 175361 576 (-150432) := join (a:=175361) (n:=192) (m:=384) (z:=(-55468)) (w:=(-94964)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 2) 174785 1152 (-288935) := join (a:=174785) (n:=576) (m:=576) (z:=(-138503)) (w:=(-150432)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 2) 173825 2112 (-468672) := join (a:=173825) (n:=960) (m:=1152) (z:=(-179737)) (w:=(-288935)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 2) 171905 4032 (-636287) := join (a:=171905) (n:=1920) (m:=2112) (z:=(-167615)) (w:=(-468672)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 2) 175937 192 (-33201) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 2) 176129 192 (-31154) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 2) 175937 384 (-64355) := join (a:=175937) (n:=192) (m:=192) (z:=(-33201)) (w:=(-31154)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 2) 176321 192 (-21822) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 2) 176513 192 (-8907) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 2) 176705 192 1837 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 2) 176513 384 (-7070) := join (a:=176513) (n:=192) (m:=192) (z:=(-8907)) (w:=1837) s66_67 s67_68
private theorem s65_68 : Sum (candidate 2) 176321 576 (-28892) := join (a:=176321) (n:=192) (m:=384) (z:=(-21822)) (w:=(-7070)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 2) 175937 960 (-93247) := join (a:=175937) (n:=384) (m:=576) (z:=(-64355)) (w:=(-28892)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 2) 176897 192 (-4239) := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 2) 177089 192 (-2640) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 2) 177281 192 4020 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 2) 177089 384 1380 := join (a:=177089) (n:=192) (m:=192) (z:=(-2640)) (w:=4020) s69_70 s70_71
private theorem s68_71 : Sum (candidate 2) 176897 576 (-2859) := join (a:=176897) (n:=192) (m:=384) (z:=(-4239)) (w:=1380) s68_69 s69_71
private theorem s71_72 : Sum (candidate 2) 177473 192 12525 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 2) 177665 192 13225 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 2) 177857 192 28750 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 2) 177665 384 41975 := join (a:=177665) (n:=192) (m:=192) (z:=13225) (w:=28750) s72_73 s73_74
private theorem s71_74 : Sum (candidate 2) 177473 576 54500 := join (a:=177473) (n:=192) (m:=384) (z:=12525) (w:=41975) s71_72 s72_74
private theorem s68_74 : Sum (candidate 2) 176897 1152 51641 := join (a:=176897) (n:=576) (m:=576) (z:=(-2859)) (w:=54500) s68_71 s71_74
private theorem s63_74 : Sum (candidate 2) 175937 2112 (-41606) := join (a:=175937) (n:=960) (m:=1152) (z:=(-93247)) (w:=51641) s63_68 s68_74
private theorem s74_75 : Sum (candidate 2) 178049 192 39358 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 2) 178241 192 49084 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 2) 178049 384 88442 := join (a:=178049) (n:=192) (m:=192) (z:=39358) (w:=49084) s74_75 s75_76
private theorem s76_77 : Sum (candidate 2) 178433 192 56846 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 2) 178625 192 51243 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 2) 178817 192 35306 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 2) 178625 384 86549 := join (a:=178625) (n:=192) (m:=192) (z:=51243) (w:=35306) s77_78 s78_79
private theorem s76_79 : Sum (candidate 2) 178433 576 143395 := join (a:=178433) (n:=192) (m:=384) (z:=56846) (w:=86549) s76_77 s77_79
private theorem s74_79 : Sum (candidate 2) 178049 960 231837 := join (a:=178049) (n:=384) (m:=576) (z:=88442) (w:=143395) s74_76 s76_79
private theorem s79_80 : Sum (candidate 2) 179009 192 29078 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 2) 179201 192 19451 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 2) 179393 192 23035 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 2) 179201 384 42486 := join (a:=179201) (n:=192) (m:=192) (z:=19451) (w:=23035) s80_81 s81_82
private theorem s79_82 : Sum (candidate 2) 179009 576 71564 := join (a:=179009) (n:=192) (m:=384) (z:=29078) (w:=42486) s79_80 s80_82
private theorem s82_83 : Sum (candidate 2) 179585 192 35113 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 2) 179777 192 30979 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 2) 179969 192 32734 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 2) 179777 384 63713 := join (a:=179777) (n:=192) (m:=192) (z:=30979) (w:=32734) s83_84 s84_85
private theorem s82_85 : Sum (candidate 2) 179585 576 98826 := join (a:=179585) (n:=192) (m:=384) (z:=35113) (w:=63713) s82_83 s83_85
private theorem s79_85 : Sum (candidate 2) 179009 1152 170390 := join (a:=179009) (n:=576) (m:=576) (z:=71564) (w:=98826) s79_82 s82_85
private theorem s74_85 : Sum (candidate 2) 178049 2112 402227 := join (a:=178049) (n:=960) (m:=1152) (z:=231837) (w:=170390) s74_79 s79_85
private theorem s63_85 : Sum (candidate 2) 175937 4224 360621 := join (a:=175937) (n:=2112) (m:=2112) (z:=(-41606)) (w:=402227) s63_74 s74_85
private theorem s42_85 : Sum (candidate 2) 171905 8256 (-275666) := join (a:=171905) (n:=4032) (m:=4224) (z:=(-636287)) (w:=360621) s42_63 s63_85
private theorem s0_85 : Sum (candidate 2) 163841 16320 627097 := join (a:=163841) (n:=8064) (m:=8256) (z:=902763) (w:=(-275666)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 2) 180161 192 31115 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 2) 180353 192 32037 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 2) 180161 384 63152 := join (a:=180161) (n:=192) (m:=192) (z:=31115) (w:=32037) s85_86 s86_87
private theorem s87_88 : Sum (candidate 2) 180545 192 26575 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 2) 180737 192 28215 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 2) 180929 192 28867 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 2) 180737 384 57082 := join (a:=180737) (n:=192) (m:=192) (z:=28215) (w:=28867) s88_89 s89_90
private theorem s87_90 : Sum (candidate 2) 180545 576 83657 := join (a:=180545) (n:=192) (m:=384) (z:=26575) (w:=57082) s87_88 s88_90
private theorem s85_90 : Sum (candidate 2) 180161 960 146809 := join (a:=180161) (n:=384) (m:=576) (z:=63152) (w:=83657) s85_87 s87_90
private theorem s90_91 : Sum (candidate 2) 181121 192 32764 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 2) 181313 192 28589 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 2) 181121 384 61353 := join (a:=181121) (n:=192) (m:=192) (z:=32764) (w:=28589) s90_91 s91_92
private theorem s92_93 : Sum (candidate 2) 181505 192 19069 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 2) 181697 192 20495 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 2) 181889 192 15777 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 2) 181697 384 36272 := join (a:=181697) (n:=192) (m:=192) (z:=20495) (w:=15777) s93_94 s94_95
private theorem s92_95 : Sum (candidate 2) 181505 576 55341 := join (a:=181505) (n:=192) (m:=384) (z:=19069) (w:=36272) s92_93 s93_95
private theorem s90_95 : Sum (candidate 2) 181121 960 116694 := join (a:=181121) (n:=384) (m:=576) (z:=61353) (w:=55341) s90_92 s92_95
private theorem s85_95 : Sum (candidate 2) 180161 1920 263503 := join (a:=180161) (n:=960) (m:=960) (z:=146809) (w:=116694) s85_90 s90_95
private theorem s95_96 : Sum (candidate 2) 182081 192 8525 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 2) 182273 192 6194 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 2) 182081 384 14719 := join (a:=182081) (n:=192) (m:=192) (z:=8525) (w:=6194) s95_96 s96_97
private theorem s97_98 : Sum (candidate 2) 182465 192 19584 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 2) 182657 192 11021 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 2) 182849 192 4332 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 2) 182657 384 15353 := join (a:=182657) (n:=192) (m:=192) (z:=11021) (w:=4332) s98_99 s99_100
private theorem s97_100 : Sum (candidate 2) 182465 576 34937 := join (a:=182465) (n:=192) (m:=384) (z:=19584) (w:=15353) s97_98 s98_100
private theorem s95_100 : Sum (candidate 2) 182081 960 49656 := join (a:=182081) (n:=384) (m:=576) (z:=14719) (w:=34937) s95_97 s97_100
private theorem s100_101 : Sum (candidate 2) 183041 192 9211 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 2) 183233 192 2289 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 2) 183425 192 (-5289) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 2) 183233 384 (-3000) := join (a:=183233) (n:=192) (m:=192) (z:=2289) (w:=(-5289)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 2) 183041 576 6211 := join (a:=183041) (n:=192) (m:=384) (z:=9211) (w:=(-3000)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 2) 183617 192 (-9611) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 2) 183809 192 (-17654) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 2) 184001 192 (-10160) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 2) 183809 384 (-27814) := join (a:=183809) (n:=192) (m:=192) (z:=(-17654)) (w:=(-10160)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 2) 183617 576 (-37425) := join (a:=183617) (n:=192) (m:=384) (z:=(-9611)) (w:=(-27814)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 2) 183041 1152 (-31214) := join (a:=183041) (n:=576) (m:=576) (z:=6211) (w:=(-37425)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 2) 182081 2112 18442 := join (a:=182081) (n:=960) (m:=1152) (z:=49656) (w:=(-31214)) s95_100 s100_106
private theorem s85_106 : Sum (candidate 2) 180161 4032 281945 := join (a:=180161) (n:=1920) (m:=2112) (z:=263503) (w:=18442) s85_95 s95_106
private theorem s106_107 : Sum (candidate 2) 184193 192 (-12282) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 2) 184385 192 (-10507) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 2) 184193 384 (-22789) := join (a:=184193) (n:=192) (m:=192) (z:=(-12282)) (w:=(-10507)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 2) 184577 192 (-2269) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 2) 184769 192 5183 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 2) 184961 192 7956 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 2) 184769 384 13139 := join (a:=184769) (n:=192) (m:=192) (z:=5183) (w:=7956) s109_110 s110_111
private theorem s108_111 : Sum (candidate 2) 184577 576 10870 := join (a:=184577) (n:=192) (m:=384) (z:=(-2269)) (w:=13139) s108_109 s109_111
private theorem s106_111 : Sum (candidate 2) 184193 960 (-11919) := join (a:=184193) (n:=384) (m:=576) (z:=(-22789)) (w:=10870) s106_108 s108_111
private theorem s111_112 : Sum (candidate 2) 185153 192 12374 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 2) 185345 192 21241 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 2) 185537 192 28652 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 2) 185345 384 49893 := join (a:=185345) (n:=192) (m:=192) (z:=21241) (w:=28652) s112_113 s113_114
private theorem s111_114 : Sum (candidate 2) 185153 576 62267 := join (a:=185153) (n:=192) (m:=384) (z:=12374) (w:=49893) s111_112 s112_114
private theorem s114_115 : Sum (candidate 2) 185729 192 22833 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 2) 185921 192 26014 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 2) 186113 192 26491 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 2) 185921 384 52505 := join (a:=185921) (n:=192) (m:=192) (z:=26014) (w:=26491) s115_116 s116_117
private theorem s114_117 : Sum (candidate 2) 185729 576 75338 := join (a:=185729) (n:=192) (m:=384) (z:=22833) (w:=52505) s114_115 s115_117
private theorem s111_117 : Sum (candidate 2) 185153 1152 137605 := join (a:=185153) (n:=576) (m:=576) (z:=62267) (w:=75338) s111_114 s114_117
private theorem s106_117 : Sum (candidate 2) 184193 2112 125686 := join (a:=184193) (n:=960) (m:=1152) (z:=(-11919)) (w:=137605) s106_111 s111_117
private theorem s117_118 : Sum (candidate 2) 186305 192 20729 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 2) 186497 192 16792 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 2) 186305 384 37521 := join (a:=186305) (n:=192) (m:=192) (z:=20729) (w:=16792) s117_118 s118_119
private theorem s119_120 : Sum (candidate 2) 186689 192 10181 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 2) 186881 192 18013 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 2) 187073 192 15339 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 2) 186881 384 33352 := join (a:=186881) (n:=192) (m:=192) (z:=18013) (w:=15339) s120_121 s121_122
private theorem s119_122 : Sum (candidate 2) 186689 576 43533 := join (a:=186689) (n:=192) (m:=384) (z:=10181) (w:=33352) s119_120 s120_122
private theorem s117_122 : Sum (candidate 2) 186305 960 81054 := join (a:=186305) (n:=384) (m:=576) (z:=37521) (w:=43533) s117_119 s119_122
private theorem s122_123 : Sum (candidate 2) 187265 192 5413 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 2) 187457 192 (-206) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 2) 187649 192 (-927) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 2) 187457 384 (-1133) := join (a:=187457) (n:=192) (m:=192) (z:=(-206)) (w:=(-927)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 2) 187265 576 4280 := join (a:=187265) (n:=192) (m:=384) (z:=5413) (w:=(-1133)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 2) 187841 192 722 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 2) 188033 192 8230 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 2) 188225 192 16388 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 2) 188033 384 24618 := join (a:=188033) (n:=192) (m:=192) (z:=8230) (w:=16388) s126_127 s127_128
private theorem s125_128 : Sum (candidate 2) 187841 576 25340 := join (a:=187841) (n:=192) (m:=384) (z:=722) (w:=24618) s125_126 s126_128
private theorem s122_128 : Sum (candidate 2) 187265 1152 29620 := join (a:=187265) (n:=576) (m:=576) (z:=4280) (w:=25340) s122_125 s125_128
private theorem s117_128 : Sum (candidate 2) 186305 2112 110674 := join (a:=186305) (n:=960) (m:=1152) (z:=81054) (w:=29620) s117_122 s122_128
private theorem s106_128 : Sum (candidate 2) 184193 4224 236360 := join (a:=184193) (n:=2112) (m:=2112) (z:=125686) (w:=110674) s106_117 s117_128
private theorem s85_128 : Sum (candidate 2) 180161 8256 518305 := join (a:=180161) (n:=4032) (m:=4224) (z:=281945) (w:=236360) s85_106 s106_128
private theorem s128_129 : Sum (candidate 2) 188417 192 27867 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 2) 188609 192 28022 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 2) 188417 384 55889 := join (a:=188417) (n:=192) (m:=192) (z:=27867) (w:=28022) s128_129 s129_130
private theorem s130_131 : Sum (candidate 2) 188801 192 32592 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 2) 188993 192 38552 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 2) 189185 192 35912 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 2) 188993 384 74464 := join (a:=188993) (n:=192) (m:=192) (z:=38552) (w:=35912) s131_132 s132_133
private theorem s130_133 : Sum (candidate 2) 188801 576 107056 := join (a:=188801) (n:=192) (m:=384) (z:=32592) (w:=74464) s130_131 s131_133
private theorem s128_133 : Sum (candidate 2) 188417 960 162945 := join (a:=188417) (n:=384) (m:=576) (z:=55889) (w:=107056) s128_130 s130_133
private theorem s133_134 : Sum (candidate 2) 189377 192 39939 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 2) 189569 192 42380 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 2) 189377 384 82319 := join (a:=189377) (n:=192) (m:=192) (z:=39939) (w:=42380) s133_134 s134_135
private theorem s135_136 : Sum (candidate 2) 189761 192 39630 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 2) 189953 192 41347 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 2) 190145 192 44062 := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 2) 189953 384 85409 := join (a:=189953) (n:=192) (m:=192) (z:=41347) (w:=44062) s136_137 s137_138
private theorem s135_138 : Sum (candidate 2) 189761 576 125039 := join (a:=189761) (n:=192) (m:=384) (z:=39630) (w:=85409) s135_136 s136_138
private theorem s133_138 : Sum (candidate 2) 189377 960 207358 := join (a:=189377) (n:=384) (m:=576) (z:=82319) (w:=125039) s133_135 s135_138
private theorem s128_138 : Sum (candidate 2) 188417 1920 370303 := join (a:=188417) (n:=960) (m:=960) (z:=162945) (w:=207358) s128_133 s133_138
private theorem s138_139 : Sum (candidate 2) 190337 192 35468 := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 2) 190529 192 35396 := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 2) 190337 384 70864 := join (a:=190337) (n:=192) (m:=192) (z:=35468) (w:=35396) s138_139 s139_140
private theorem s140_141 : Sum (candidate 2) 190721 192 31890 := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 2) 190913 192 25839 := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 2) 191105 192 30974 := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 2) 190913 384 56813 := join (a:=190913) (n:=192) (m:=192) (z:=25839) (w:=30974) s141_142 s142_143
private theorem s140_143 : Sum (candidate 2) 190721 576 88703 := join (a:=190721) (n:=192) (m:=384) (z:=31890) (w:=56813) s140_141 s141_143
private theorem s138_143 : Sum (candidate 2) 190337 960 159567 := join (a:=190337) (n:=384) (m:=576) (z:=70864) (w:=88703) s138_140 s140_143
private theorem s143_144 : Sum (candidate 2) 191297 192 42743 := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 2) 191489 192 44773 := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 2) 191681 192 41845 := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 2) 191489 384 86618 := join (a:=191489) (n:=192) (m:=192) (z:=44773) (w:=41845) s144_145 s145_146
private theorem s143_146 : Sum (candidate 2) 191297 576 129361 := join (a:=191297) (n:=192) (m:=384) (z:=42743) (w:=86618) s143_144 s144_146
private theorem s146_147 : Sum (candidate 2) 191873 192 33611 := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 2) 192065 192 33028 := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 2) 192257 192 33680 := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 2) 192065 384 66708 := join (a:=192065) (n:=192) (m:=192) (z:=33028) (w:=33680) s147_148 s148_149
private theorem s146_149 : Sum (candidate 2) 191873 576 100319 := join (a:=191873) (n:=192) (m:=384) (z:=33611) (w:=66708) s146_147 s147_149
private theorem s143_149 : Sum (candidate 2) 191297 1152 229680 := join (a:=191297) (n:=576) (m:=576) (z:=129361) (w:=100319) s143_146 s146_149
private theorem s138_149 : Sum (candidate 2) 190337 2112 389247 := join (a:=190337) (n:=960) (m:=1152) (z:=159567) (w:=229680) s138_143 s143_149
private theorem s128_149 : Sum (candidate 2) 188417 4032 759550 := join (a:=188417) (n:=1920) (m:=2112) (z:=370303) (w:=389247) s128_138 s138_149
private theorem s149_150 : Sum (candidate 2) 192449 192 34863 := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 2) 192641 192 35383 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 2) 192449 384 70246 := join (a:=192449) (n:=192) (m:=192) (z:=34863) (w:=35383) s149_150 s150_151
private theorem s151_152 : Sum (candidate 2) 192833 192 37383 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 2) 193025 192 41382 := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 2) 193217 192 44631 := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 2) 193025 384 86013 := join (a:=193025) (n:=192) (m:=192) (z:=41382) (w:=44631) s152_153 s153_154
private theorem s151_154 : Sum (candidate 2) 192833 576 123396 := join (a:=192833) (n:=192) (m:=384) (z:=37383) (w:=86013) s151_152 s152_154
private theorem s149_154 : Sum (candidate 2) 192449 960 193642 := join (a:=192449) (n:=384) (m:=576) (z:=70246) (w:=123396) s149_151 s151_154
private theorem s154_155 : Sum (candidate 2) 193409 192 44442 := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 2) 193601 192 39212 := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 2) 193793 192 42827 := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 2) 193601 384 82039 := join (a:=193601) (n:=192) (m:=192) (z:=39212) (w:=42827) s155_156 s156_157
private theorem s154_157 : Sum (candidate 2) 193409 576 126481 := join (a:=193409) (n:=192) (m:=384) (z:=44442) (w:=82039) s154_155 s155_157
private theorem s157_158 : Sum (candidate 2) 193985 192 45651 := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 2) 194177 192 52249 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 2) 194369 192 58170 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 2) 194177 384 110419 := join (a:=194177) (n:=192) (m:=192) (z:=52249) (w:=58170) s158_159 s159_160
private theorem s157_160 : Sum (candidate 2) 193985 576 156070 := join (a:=193985) (n:=192) (m:=384) (z:=45651) (w:=110419) s157_158 s158_160
private theorem s154_160 : Sum (candidate 2) 193409 1152 282551 := join (a:=193409) (n:=576) (m:=576) (z:=126481) (w:=156070) s154_157 s157_160
private theorem s149_160 : Sum (candidate 2) 192449 2112 476193 := join (a:=192449) (n:=960) (m:=1152) (z:=193642) (w:=282551) s149_154 s154_160
private theorem s160_161 : Sum (candidate 2) 194561 192 52056 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 2) 194753 192 55583 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 2) 194561 384 107639 := join (a:=194561) (n:=192) (m:=192) (z:=52056) (w:=55583) s160_161 s161_162
private theorem s162_163 : Sum (candidate 2) 194945 192 52681 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 2) 195137 192 59217 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 2) 195329 192 65466 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 2) 195137 384 124683 := join (a:=195137) (n:=192) (m:=192) (z:=59217) (w:=65466) s163_164 s164_165
private theorem s162_165 : Sum (candidate 2) 194945 576 177364 := join (a:=194945) (n:=192) (m:=384) (z:=52681) (w:=124683) s162_163 s163_165
private theorem s160_165 : Sum (candidate 2) 194561 960 285003 := join (a:=194561) (n:=384) (m:=576) (z:=107639) (w:=177364) s160_162 s162_165
private theorem s165_166 : Sum (candidate 2) 195521 192 59980 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 2) 195713 192 65806 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 2) 195905 192 71612 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 2) 195713 384 137418 := join (a:=195713) (n:=192) (m:=192) (z:=65806) (w:=71612) s166_167 s167_168
private theorem s165_168 : Sum (candidate 2) 195521 576 197398 := join (a:=195521) (n:=192) (m:=384) (z:=59980) (w:=137418) s165_166 s166_168
private theorem s168_169 : Sum (candidate 2) 196097 192 77892 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 2) 196289 192 75662 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 2) 196481 128 52400 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 2) 196289 320 128062 := join (a:=196289) (n:=192) (m:=128) (z:=75662) (w:=52400) s169_170 s170_171
private theorem s168_171 : Sum (candidate 2) 196097 512 205954 := join (a:=196097) (n:=192) (m:=320) (z:=77892) (w:=128062) s168_169 s169_171
private theorem s165_171 : Sum (candidate 2) 195521 1088 403352 := join (a:=195521) (n:=576) (m:=512) (z:=197398) (w:=205954) s165_168 s168_171
private theorem s160_171 : Sum (candidate 2) 194561 2048 688355 := join (a:=194561) (n:=960) (m:=1088) (z:=285003) (w:=403352) s160_165 s165_171
private theorem s149_171 : Sum (candidate 2) 192449 4160 1164548 := join (a:=192449) (n:=2112) (m:=2048) (z:=476193) (w:=688355) s149_160 s160_171
private theorem s128_171 : Sum (candidate 2) 188417 8192 1924098 := join (a:=188417) (n:=4032) (m:=4160) (z:=759550) (w:=1164548) s128_149 s149_171
private theorem s85_171 : Sum (candidate 2) 180161 16448 2442403 := join (a:=180161) (n:=8256) (m:=8192) (z:=518305) (w:=1924098) s85_128 s128_171
private theorem s0_171 : Sum (candidate 2) 163841 32768 3069500 := join (a:=163841) (n:=16320) (m:=16448) (z:=627097) (w:=2442403) s0_85 s85_171
public theorem bound : Sum (candidate 2) 163841 32768 3069500 := s0_171
end ButheNumeric.Rect.RectHead2Part05
