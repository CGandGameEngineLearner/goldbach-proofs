module
public import RectOps
namespace ButheNumeric.Rect.RectHead5Part05
private theorem s0_1 : Sum (candidate 5) 163841 192 (-20467) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 5) 164033 192 (-19488) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 5) 163841 384 (-39955) := join (a:=163841) (n:=192) (m:=192) (z:=(-20467)) (w:=(-19488)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 5) 164225 192 (-19409) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 5) 164417 192 (-19807) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 5) 164609 192 (-12913) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 5) 164417 384 (-32720) := join (a:=164417) (n:=192) (m:=192) (z:=(-19807)) (w:=(-12913)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 5) 164225 576 (-52129) := join (a:=164225) (n:=192) (m:=384) (z:=(-19409)) (w:=(-32720)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 5) 163841 960 (-92084) := join (a:=163841) (n:=384) (m:=576) (z:=(-39955)) (w:=(-52129)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 5) 164801 192 (-9907) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 5) 164993 192 (-9032) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 5) 164801 384 (-18939) := join (a:=164801) (n:=192) (m:=192) (z:=(-9907)) (w:=(-9032)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 5) 165185 192 (-2904) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 5) 165377 192 (-1516) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 5) 165569 192 (-7440) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 5) 165377 384 (-8956) := join (a:=165377) (n:=192) (m:=192) (z:=(-1516)) (w:=(-7440)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 5) 165185 576 (-11860) := join (a:=165185) (n:=192) (m:=384) (z:=(-2904)) (w:=(-8956)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 5) 164801 960 (-30799) := join (a:=164801) (n:=384) (m:=576) (z:=(-18939)) (w:=(-11860)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 5) 163841 1920 (-122883) := join (a:=163841) (n:=960) (m:=960) (z:=(-92084)) (w:=(-30799)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 5) 165761 192 (-11030) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 5) 165953 192 (-18921) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 5) 165761 384 (-29951) := join (a:=165761) (n:=192) (m:=192) (z:=(-11030)) (w:=(-18921)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 5) 166145 192 (-23730) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 5) 166337 192 (-21686) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 5) 166529 192 (-26525) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 5) 166337 384 (-48211) := join (a:=166337) (n:=192) (m:=192) (z:=(-21686)) (w:=(-26525)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 5) 166145 576 (-71941) := join (a:=166145) (n:=192) (m:=384) (z:=(-23730)) (w:=(-48211)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 5) 165761 960 (-101892) := join (a:=165761) (n:=384) (m:=576) (z:=(-29951)) (w:=(-71941)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 5) 166721 192 (-29716) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 5) 166913 192 (-27165) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 5) 167105 192 (-26022) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 5) 166913 384 (-53187) := join (a:=166913) (n:=192) (m:=192) (z:=(-27165)) (w:=(-26022)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 5) 166721 576 (-82903) := join (a:=166721) (n:=192) (m:=384) (z:=(-29716)) (w:=(-53187)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 5) 167297 192 (-31945) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 5) 167489 192 (-31939) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 5) 167681 192 (-31928) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 5) 167489 384 (-63867) := join (a:=167489) (n:=192) (m:=192) (z:=(-31939)) (w:=(-31928)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 5) 167297 576 (-95812) := join (a:=167297) (n:=192) (m:=384) (z:=(-31945)) (w:=(-63867)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 5) 166721 1152 (-178715) := join (a:=166721) (n:=576) (m:=576) (z:=(-82903)) (w:=(-95812)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 5) 165761 2112 (-280607) := join (a:=165761) (n:=960) (m:=1152) (z:=(-101892)) (w:=(-178715)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 5) 163841 4032 (-403490) := join (a:=163841) (n:=1920) (m:=2112) (z:=(-122883)) (w:=(-280607)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 5) 167873 192 (-27297) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 5) 168065 192 (-33002) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 5) 167873 384 (-60299) := join (a:=167873) (n:=192) (m:=192) (z:=(-27297)) (w:=(-33002)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 5) 168257 192 (-31099) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 5) 168449 192 (-26335) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 5) 168641 192 (-28329) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 5) 168449 384 (-54664) := join (a:=168449) (n:=192) (m:=192) (z:=(-26335)) (w:=(-28329)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 5) 168257 576 (-85763) := join (a:=168257) (n:=192) (m:=384) (z:=(-31099)) (w:=(-54664)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 5) 167873 960 (-146062) := join (a:=167873) (n:=384) (m:=576) (z:=(-60299)) (w:=(-85763)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 5) 168833 192 (-32537) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 5) 169025 192 (-23616) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 5) 168833 384 (-56153) := join (a:=168833) (n:=192) (m:=192) (z:=(-32537)) (w:=(-23616)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 5) 169217 192 (-16278) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 5) 169409 192 (-11317) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 5) 169601 192 (-2492) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 5) 169409 384 (-13809) := join (a:=169409) (n:=192) (m:=192) (z:=(-11317)) (w:=(-2492)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 5) 169217 576 (-30087) := join (a:=169217) (n:=192) (m:=384) (z:=(-16278)) (w:=(-13809)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 5) 168833 960 (-86240) := join (a:=168833) (n:=384) (m:=576) (z:=(-56153)) (w:=(-30087)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 5) 167873 1920 (-232302) := join (a:=167873) (n:=960) (m:=960) (z:=(-146062)) (w:=(-86240)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 5) 169793 192 1495 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 5) 169985 192 2119 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 5) 169793 384 3614 := join (a:=169793) (n:=192) (m:=192) (z:=1495) (w:=2119) s31_32 s32_33
private theorem s33_34 : Sum (candidate 5) 170177 192 3546 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 5) 170369 192 (-1505) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 5) 170561 192 (-5953) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 5) 170369 384 (-7458) := join (a:=170369) (n:=192) (m:=192) (z:=(-1505)) (w:=(-5953)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 5) 170177 576 (-3912) := join (a:=170177) (n:=192) (m:=384) (z:=3546) (w:=(-7458)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 5) 169793 960 (-298) := join (a:=169793) (n:=384) (m:=576) (z:=3614) (w:=(-3912)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 5) 170753 192 (-11107) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 5) 170945 192 (-12085) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 5) 171137 192 (-8615) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 5) 170945 384 (-20700) := join (a:=170945) (n:=192) (m:=192) (z:=(-12085)) (w:=(-8615)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 5) 170753 576 (-31807) := join (a:=170753) (n:=192) (m:=384) (z:=(-11107)) (w:=(-20700)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 5) 171329 192 (-13016) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 5) 171521 192 (-12283) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 5) 171713 192 (-8048) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 5) 171521 384 (-20331) := join (a:=171521) (n:=192) (m:=192) (z:=(-12283)) (w:=(-8048)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 5) 171329 576 (-33347) := join (a:=171329) (n:=192) (m:=384) (z:=(-13016)) (w:=(-20331)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 5) 170753 1152 (-65154) := join (a:=170753) (n:=576) (m:=576) (z:=(-31807)) (w:=(-33347)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 5) 169793 2112 (-65452) := join (a:=169793) (n:=960) (m:=1152) (z:=(-298)) (w:=(-65154)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 5) 167873 4032 (-297754) := join (a:=167873) (n:=1920) (m:=2112) (z:=(-232302)) (w:=(-65452)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 5) 163841 8064 (-701244) := join (a:=163841) (n:=4032) (m:=4032) (z:=(-403490)) (w:=(-297754)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 5) 171905 192 (-4828) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 5) 172097 192 176 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 5) 171905 384 (-4652) := join (a:=171905) (n:=192) (m:=192) (z:=(-4828)) (w:=176) s42_43 s43_44
private theorem s44_45 : Sum (candidate 5) 172289 192 9473 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 5) 172481 192 9762 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 5) 172673 192 12621 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 5) 172481 384 22383 := join (a:=172481) (n:=192) (m:=192) (z:=9762) (w:=12621) s45_46 s46_47
private theorem s44_47 : Sum (candidate 5) 172289 576 31856 := join (a:=172289) (n:=192) (m:=384) (z:=9473) (w:=22383) s44_45 s45_47
private theorem s42_47 : Sum (candidate 5) 171905 960 27204 := join (a:=171905) (n:=384) (m:=576) (z:=(-4652)) (w:=31856) s42_44 s44_47
private theorem s47_48 : Sum (candidate 5) 172865 192 12929 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 5) 173057 192 17814 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 5) 172865 384 30743 := join (a:=172865) (n:=192) (m:=192) (z:=12929) (w:=17814) s47_48 s48_49
private theorem s49_50 : Sum (candidate 5) 173249 192 14313 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 5) 173441 192 14980 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 5) 173633 192 9139 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 5) 173441 384 24119 := join (a:=173441) (n:=192) (m:=192) (z:=14980) (w:=9139) s50_51 s51_52
private theorem s49_52 : Sum (candidate 5) 173249 576 38432 := join (a:=173249) (n:=192) (m:=384) (z:=14313) (w:=24119) s49_50 s50_52
private theorem s47_52 : Sum (candidate 5) 172865 960 69175 := join (a:=172865) (n:=384) (m:=576) (z:=30743) (w:=38432) s47_49 s49_52
private theorem s42_52 : Sum (candidate 5) 171905 1920 96379 := join (a:=171905) (n:=960) (m:=960) (z:=27204) (w:=69175) s42_47 s47_52
private theorem s52_53 : Sum (candidate 5) 173825 192 10900 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 5) 174017 192 12048 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 5) 173825 384 22948 := join (a:=173825) (n:=192) (m:=192) (z:=10900) (w:=12048) s52_53 s53_54
private theorem s54_55 : Sum (candidate 5) 174209 192 5811 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 5) 174401 192 12398 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 5) 174593 192 4002 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 5) 174401 384 16400 := join (a:=174401) (n:=192) (m:=192) (z:=12398) (w:=4002) s55_56 s56_57
private theorem s54_57 : Sum (candidate 5) 174209 576 22211 := join (a:=174209) (n:=192) (m:=384) (z:=5811) (w:=16400) s54_55 s55_57
private theorem s52_57 : Sum (candidate 5) 173825 960 45159 := join (a:=173825) (n:=384) (m:=576) (z:=22948) (w:=22211) s52_54 s54_57
private theorem s57_58 : Sum (candidate 5) 174785 192 (-1134) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 5) 174977 192 (-1551) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 5) 175169 192 (-1456) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 5) 174977 384 (-3007) := join (a:=174977) (n:=192) (m:=192) (z:=(-1551)) (w:=(-1456)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 5) 174785 576 (-4141) := join (a:=174785) (n:=192) (m:=384) (z:=(-1134)) (w:=(-3007)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 5) 175361 192 (-4009) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 5) 175553 192 (-6735) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 5) 175745 192 (-10606) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 5) 175553 384 (-17341) := join (a:=175553) (n:=192) (m:=192) (z:=(-6735)) (w:=(-10606)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 5) 175361 576 (-21350) := join (a:=175361) (n:=192) (m:=384) (z:=(-4009)) (w:=(-17341)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 5) 174785 1152 (-25491) := join (a:=174785) (n:=576) (m:=576) (z:=(-4141)) (w:=(-21350)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 5) 173825 2112 19668 := join (a:=173825) (n:=960) (m:=1152) (z:=45159) (w:=(-25491)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 5) 171905 4032 116047 := join (a:=171905) (n:=1920) (m:=2112) (z:=96379) (w:=19668) s42_52 s52_63
private theorem s63_64 : Sum (candidate 5) 175937 192 (-7523) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 5) 176129 192 (-6180) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 5) 175937 384 (-13703) := join (a:=175937) (n:=192) (m:=192) (z:=(-7523)) (w:=(-6180)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 5) 176321 192 (-1416) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 5) 176513 192 3450 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 5) 176705 192 9180 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 5) 176513 384 12630 := join (a:=176513) (n:=192) (m:=192) (z:=3450) (w:=9180) s66_67 s67_68
private theorem s65_68 : Sum (candidate 5) 176321 576 11214 := join (a:=176321) (n:=192) (m:=384) (z:=(-1416)) (w:=12630) s65_66 s66_68
private theorem s63_68 : Sum (candidate 5) 175937 960 (-2489) := join (a:=175937) (n:=384) (m:=576) (z:=(-13703)) (w:=11214) s63_65 s65_68
private theorem s68_69 : Sum (candidate 5) 176897 192 9552 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 5) 177089 192 14787 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 5) 177281 192 11393 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 5) 177089 384 26180 := join (a:=177089) (n:=192) (m:=192) (z:=14787) (w:=11393) s69_70 s70_71
private theorem s68_71 : Sum (candidate 5) 176897 576 35732 := join (a:=176897) (n:=192) (m:=384) (z:=9552) (w:=26180) s68_69 s69_71
private theorem s71_72 : Sum (candidate 5) 177473 192 12390 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 5) 177665 192 10213 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 5) 177857 192 5635 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 5) 177665 384 15848 := join (a:=177665) (n:=192) (m:=192) (z:=10213) (w:=5635) s72_73 s73_74
private theorem s71_74 : Sum (candidate 5) 177473 576 28238 := join (a:=177473) (n:=192) (m:=384) (z:=12390) (w:=15848) s71_72 s72_74
private theorem s68_74 : Sum (candidate 5) 176897 1152 63970 := join (a:=176897) (n:=576) (m:=576) (z:=35732) (w:=28238) s68_71 s71_74
private theorem s63_74 : Sum (candidate 5) 175937 2112 61481 := join (a:=175937) (n:=960) (m:=1152) (z:=(-2489)) (w:=63970) s63_68 s68_74
private theorem s74_75 : Sum (candidate 5) 178049 192 10425 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 5) 178241 192 7159 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 5) 178049 384 17584 := join (a:=178049) (n:=192) (m:=192) (z:=10425) (w:=7159) s74_75 s75_76
private theorem s76_77 : Sum (candidate 5) 178433 192 9089 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 5) 178625 192 3105 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 5) 178817 192 (-2396) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 5) 178625 384 709 := join (a:=178625) (n:=192) (m:=192) (z:=3105) (w:=(-2396)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 5) 178433 576 9798 := join (a:=178433) (n:=192) (m:=384) (z:=9089) (w:=709) s76_77 s77_79
private theorem s74_79 : Sum (candidate 5) 178049 960 27382 := join (a:=178049) (n:=384) (m:=576) (z:=17584) (w:=9798) s74_76 s76_79
private theorem s79_80 : Sum (candidate 5) 179009 192 (-3155) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 5) 179201 192 (-6791) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 5) 179393 192 2419 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 5) 179201 384 (-4372) := join (a:=179201) (n:=192) (m:=192) (z:=(-6791)) (w:=2419) s80_81 s81_82
private theorem s79_82 : Sum (candidate 5) 179009 576 (-7527) := join (a:=179009) (n:=192) (m:=384) (z:=(-3155)) (w:=(-4372)) s79_80 s80_82
private theorem s82_83 : Sum (candidate 5) 179585 192 3683 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 5) 179777 192 8839 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 5) 179969 192 17594 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 5) 179777 384 26433 := join (a:=179777) (n:=192) (m:=192) (z:=8839) (w:=17594) s83_84 s84_85
private theorem s82_85 : Sum (candidate 5) 179585 576 30116 := join (a:=179585) (n:=192) (m:=384) (z:=3683) (w:=26433) s82_83 s83_85
private theorem s79_85 : Sum (candidate 5) 179009 1152 22589 := join (a:=179009) (n:=576) (m:=576) (z:=(-7527)) (w:=30116) s79_82 s82_85
private theorem s74_85 : Sum (candidate 5) 178049 2112 49971 := join (a:=178049) (n:=960) (m:=1152) (z:=27382) (w:=22589) s74_79 s79_85
private theorem s63_85 : Sum (candidate 5) 175937 4224 111452 := join (a:=175937) (n:=2112) (m:=2112) (z:=61481) (w:=49971) s63_74 s74_85
private theorem s42_85 : Sum (candidate 5) 171905 8256 227499 := join (a:=171905) (n:=4032) (m:=4224) (z:=116047) (w:=111452) s42_63 s63_85
private theorem s0_85 : Sum (candidate 5) 163841 16320 (-473745) := join (a:=163841) (n:=8064) (m:=8256) (z:=(-701244)) (w:=227499) s0_42 s42_85
private theorem s85_86 : Sum (candidate 5) 180161 192 17907 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 5) 180353 192 26203 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 5) 180161 384 44110 := join (a:=180161) (n:=192) (m:=192) (z:=17907) (w:=26203) s85_86 s86_87
private theorem s87_88 : Sum (candidate 5) 180545 192 27118 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 5) 180737 192 28875 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 5) 180929 192 30840 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 5) 180737 384 59715 := join (a:=180737) (n:=192) (m:=192) (z:=28875) (w:=30840) s88_89 s89_90
private theorem s87_90 : Sum (candidate 5) 180545 576 86833 := join (a:=180545) (n:=192) (m:=384) (z:=27118) (w:=59715) s87_88 s88_90
private theorem s85_90 : Sum (candidate 5) 180161 960 130943 := join (a:=180161) (n:=384) (m:=576) (z:=44110) (w:=86833) s85_87 s87_90
private theorem s90_91 : Sum (candidate 5) 181121 192 35770 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 5) 181313 192 38981 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 5) 181121 384 74751 := join (a:=181121) (n:=192) (m:=192) (z:=35770) (w:=38981) s90_91 s91_92
private theorem s92_93 : Sum (candidate 5) 181505 192 38373 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 5) 181697 192 38269 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 5) 181889 192 42567 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 5) 181697 384 80836 := join (a:=181697) (n:=192) (m:=192) (z:=38269) (w:=42567) s93_94 s94_95
private theorem s92_95 : Sum (candidate 5) 181505 576 119209 := join (a:=181505) (n:=192) (m:=384) (z:=38373) (w:=80836) s92_93 s93_95
private theorem s90_95 : Sum (candidate 5) 181121 960 193960 := join (a:=181121) (n:=384) (m:=576) (z:=74751) (w:=119209) s90_92 s92_95
private theorem s85_95 : Sum (candidate 5) 180161 1920 324903 := join (a:=180161) (n:=960) (m:=960) (z:=130943) (w:=193960) s85_90 s90_95
private theorem s95_96 : Sum (candidate 5) 182081 192 33935 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 5) 182273 192 26602 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 5) 182081 384 60537 := join (a:=182081) (n:=192) (m:=192) (z:=33935) (w:=26602) s95_96 s96_97
private theorem s97_98 : Sum (candidate 5) 182465 192 28201 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 5) 182657 192 29731 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 5) 182849 192 37446 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 5) 182657 384 67177 := join (a:=182657) (n:=192) (m:=192) (z:=29731) (w:=37446) s98_99 s99_100
private theorem s97_100 : Sum (candidate 5) 182465 576 95378 := join (a:=182465) (n:=192) (m:=384) (z:=28201) (w:=67177) s97_98 s98_100
private theorem s95_100 : Sum (candidate 5) 182081 960 155915 := join (a:=182081) (n:=384) (m:=576) (z:=60537) (w:=95378) s95_97 s97_100
private theorem s100_101 : Sum (candidate 5) 183041 192 42492 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 5) 183233 192 52722 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 5) 183425 192 51666 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 5) 183233 384 104388 := join (a:=183233) (n:=192) (m:=192) (z:=52722) (w:=51666) s101_102 s102_103
private theorem s100_103 : Sum (candidate 5) 183041 576 146880 := join (a:=183041) (n:=192) (m:=384) (z:=42492) (w:=104388) s100_101 s101_103
private theorem s103_104 : Sum (candidate 5) 183617 192 54171 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 5) 183809 192 55843 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 5) 184001 192 52163 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 5) 183809 384 108006 := join (a:=183809) (n:=192) (m:=192) (z:=55843) (w:=52163) s104_105 s105_106
private theorem s103_106 : Sum (candidate 5) 183617 576 162177 := join (a:=183617) (n:=192) (m:=384) (z:=54171) (w:=108006) s103_104 s104_106
private theorem s100_106 : Sum (candidate 5) 183041 1152 309057 := join (a:=183041) (n:=576) (m:=576) (z:=146880) (w:=162177) s100_103 s103_106
private theorem s95_106 : Sum (candidate 5) 182081 2112 464972 := join (a:=182081) (n:=960) (m:=1152) (z:=155915) (w:=309057) s95_100 s100_106
private theorem s85_106 : Sum (candidate 5) 180161 4032 789875 := join (a:=180161) (n:=1920) (m:=2112) (z:=324903) (w:=464972) s85_95 s95_106
private theorem s106_107 : Sum (candidate 5) 184193 192 53228 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 5) 184385 192 51419 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 5) 184193 384 104647 := join (a:=184193) (n:=192) (m:=192) (z:=53228) (w:=51419) s106_107 s107_108
private theorem s108_109 : Sum (candidate 5) 184577 192 45212 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 5) 184769 192 48450 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 5) 184961 192 53623 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 5) 184769 384 102073 := join (a:=184769) (n:=192) (m:=192) (z:=48450) (w:=53623) s109_110 s110_111
private theorem s108_111 : Sum (candidate 5) 184577 576 147285 := join (a:=184577) (n:=192) (m:=384) (z:=45212) (w:=102073) s108_109 s109_111
private theorem s106_111 : Sum (candidate 5) 184193 960 251932 := join (a:=184193) (n:=384) (m:=576) (z:=104647) (w:=147285) s106_108 s108_111
private theorem s111_112 : Sum (candidate 5) 185153 192 60545 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 5) 185345 192 66175 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 5) 185537 192 68662 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 5) 185345 384 134837 := join (a:=185345) (n:=192) (m:=192) (z:=66175) (w:=68662) s112_113 s113_114
private theorem s111_114 : Sum (candidate 5) 185153 576 195382 := join (a:=185153) (n:=192) (m:=384) (z:=60545) (w:=134837) s111_112 s112_114
private theorem s114_115 : Sum (candidate 5) 185729 192 63875 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 5) 185921 192 66950 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 5) 186113 192 71936 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 5) 185921 384 138886 := join (a:=185921) (n:=192) (m:=192) (z:=66950) (w:=71936) s115_116 s116_117
private theorem s114_117 : Sum (candidate 5) 185729 576 202761 := join (a:=185729) (n:=192) (m:=384) (z:=63875) (w:=138886) s114_115 s115_117
private theorem s111_117 : Sum (candidate 5) 185153 1152 398143 := join (a:=185153) (n:=576) (m:=576) (z:=195382) (w:=202761) s111_114 s114_117
private theorem s106_117 : Sum (candidate 5) 184193 2112 650075 := join (a:=184193) (n:=960) (m:=1152) (z:=251932) (w:=398143) s106_111 s111_117
private theorem s117_118 : Sum (candidate 5) 186305 192 65052 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 5) 186497 192 63660 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 5) 186305 384 128712 := join (a:=186305) (n:=192) (m:=192) (z:=65052) (w:=63660) s117_118 s118_119
private theorem s119_120 : Sum (candidate 5) 186689 192 66014 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 5) 186881 192 70126 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 5) 187073 192 74316 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 5) 186881 384 144442 := join (a:=186881) (n:=192) (m:=192) (z:=70126) (w:=74316) s120_121 s121_122
private theorem s119_122 : Sum (candidate 5) 186689 576 210456 := join (a:=186689) (n:=192) (m:=384) (z:=66014) (w:=144442) s119_120 s120_122
private theorem s117_122 : Sum (candidate 5) 186305 960 339168 := join (a:=186305) (n:=384) (m:=576) (z:=128712) (w:=210456) s117_119 s119_122
private theorem s122_123 : Sum (candidate 5) 187265 192 76750 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 5) 187457 192 80824 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 5) 187649 192 77346 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 5) 187457 384 158170 := join (a:=187457) (n:=192) (m:=192) (z:=80824) (w:=77346) s123_124 s124_125
private theorem s122_125 : Sum (candidate 5) 187265 576 234920 := join (a:=187265) (n:=192) (m:=384) (z:=76750) (w:=158170) s122_123 s123_125
private theorem s125_126 : Sum (candidate 5) 187841 192 71983 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 5) 188033 192 77172 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 5) 188225 192 72892 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 5) 188033 384 150064 := join (a:=188033) (n:=192) (m:=192) (z:=77172) (w:=72892) s126_127 s127_128
private theorem s125_128 : Sum (candidate 5) 187841 576 222047 := join (a:=187841) (n:=192) (m:=384) (z:=71983) (w:=150064) s125_126 s126_128
private theorem s122_128 : Sum (candidate 5) 187265 1152 456967 := join (a:=187265) (n:=576) (m:=576) (z:=234920) (w:=222047) s122_125 s125_128
private theorem s117_128 : Sum (candidate 5) 186305 2112 796135 := join (a:=186305) (n:=960) (m:=1152) (z:=339168) (w:=456967) s117_122 s122_128
private theorem s106_128 : Sum (candidate 5) 184193 4224 1446210 := join (a:=184193) (n:=2112) (m:=2112) (z:=650075) (w:=796135) s106_117 s117_128
private theorem s85_128 : Sum (candidate 5) 180161 8256 2236085 := join (a:=180161) (n:=4032) (m:=4224) (z:=789875) (w:=1446210) s85_106 s106_128
private theorem s128_129 : Sum (candidate 5) 188417 192 68584 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 5) 188609 192 65911 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 5) 188417 384 134495 := join (a:=188417) (n:=192) (m:=192) (z:=68584) (w:=65911) s128_129 s129_130
private theorem s130_131 : Sum (candidate 5) 188801 192 66221 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 5) 188993 192 66782 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 5) 189185 192 68109 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 5) 188993 384 134891 := join (a:=188993) (n:=192) (m:=192) (z:=66782) (w:=68109) s131_132 s132_133
private theorem s130_133 : Sum (candidate 5) 188801 576 201112 := join (a:=188801) (n:=192) (m:=384) (z:=66221) (w:=134891) s130_131 s131_133
private theorem s128_133 : Sum (candidate 5) 188417 960 335607 := join (a:=188417) (n:=384) (m:=576) (z:=134495) (w:=201112) s128_130 s130_133
private theorem s133_134 : Sum (candidate 5) 189377 192 70722 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 5) 189569 192 71833 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 5) 189377 384 142555 := join (a:=189377) (n:=192) (m:=192) (z:=70722) (w:=71833) s133_134 s134_135
private theorem s135_136 : Sum (candidate 5) 189761 192 68253 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 5) 189953 192 65612 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 5) 190145 192 62166 := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 5) 189953 384 127778 := join (a:=189953) (n:=192) (m:=192) (z:=65612) (w:=62166) s136_137 s137_138
private theorem s135_138 : Sum (candidate 5) 189761 576 196031 := join (a:=189761) (n:=192) (m:=384) (z:=68253) (w:=127778) s135_136 s136_138
private theorem s133_138 : Sum (candidate 5) 189377 960 338586 := join (a:=189377) (n:=384) (m:=576) (z:=142555) (w:=196031) s133_135 s135_138
private theorem s128_138 : Sum (candidate 5) 188417 1920 674193 := join (a:=188417) (n:=960) (m:=960) (z:=335607) (w:=338586) s128_133 s133_138
private theorem s138_139 : Sum (candidate 5) 190337 192 54070 := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 5) 190529 192 50458 := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 5) 190337 384 104528 := join (a:=190337) (n:=192) (m:=192) (z:=54070) (w:=50458) s138_139 s139_140
private theorem s140_141 : Sum (candidate 5) 190721 192 50496 := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 5) 190913 192 53063 := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 5) 191105 192 49525 := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 5) 190913 384 102588 := join (a:=190913) (n:=192) (m:=192) (z:=53063) (w:=49525) s141_142 s142_143
private theorem s140_143 : Sum (candidate 5) 190721 576 153084 := join (a:=190721) (n:=192) (m:=384) (z:=50496) (w:=102588) s140_141 s141_143
private theorem s138_143 : Sum (candidate 5) 190337 960 257612 := join (a:=190337) (n:=384) (m:=576) (z:=104528) (w:=153084) s138_140 s140_143
private theorem s143_144 : Sum (candidate 5) 191297 192 48631 := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 5) 191489 192 48578 := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 5) 191681 192 43890 := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 5) 191489 384 92468 := join (a:=191489) (n:=192) (m:=192) (z:=48578) (w:=43890) s144_145 s145_146
private theorem s143_146 : Sum (candidate 5) 191297 576 141099 := join (a:=191297) (n:=192) (m:=384) (z:=48631) (w:=92468) s143_144 s144_146
private theorem s146_147 : Sum (candidate 5) 191873 192 44947 := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 5) 192065 192 47075 := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 5) 192257 192 47746 := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 5) 192065 384 94821 := join (a:=192065) (n:=192) (m:=192) (z:=47075) (w:=47746) s147_148 s148_149
private theorem s146_149 : Sum (candidate 5) 191873 576 139768 := join (a:=191873) (n:=192) (m:=384) (z:=44947) (w:=94821) s146_147 s147_149
private theorem s143_149 : Sum (candidate 5) 191297 1152 280867 := join (a:=191297) (n:=576) (m:=576) (z:=141099) (w:=139768) s143_146 s146_149
private theorem s138_149 : Sum (candidate 5) 190337 2112 538479 := join (a:=190337) (n:=960) (m:=1152) (z:=257612) (w:=280867) s138_143 s143_149
private theorem s128_149 : Sum (candidate 5) 188417 4032 1212672 := join (a:=188417) (n:=1920) (m:=2112) (z:=674193) (w:=538479) s128_138 s138_149
private theorem s149_150 : Sum (candidate 5) 192449 192 41913 := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 5) 192641 192 37182 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 5) 192449 384 79095 := join (a:=192449) (n:=192) (m:=192) (z:=41913) (w:=37182) s149_150 s150_151
private theorem s151_152 : Sum (candidate 5) 192833 192 33796 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 5) 193025 192 33993 := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 5) 193217 192 28655 := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 5) 193025 384 62648 := join (a:=193025) (n:=192) (m:=192) (z:=33993) (w:=28655) s152_153 s153_154
private theorem s151_154 : Sum (candidate 5) 192833 576 96444 := join (a:=192833) (n:=192) (m:=384) (z:=33796) (w:=62648) s151_152 s152_154
private theorem s149_154 : Sum (candidate 5) 192449 960 175539 := join (a:=192449) (n:=384) (m:=576) (z:=79095) (w:=96444) s149_151 s151_154
private theorem s154_155 : Sum (candidate 5) 193409 192 27113 := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 5) 193601 192 20798 := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 5) 193793 192 14466 := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 5) 193601 384 35264 := join (a:=193601) (n:=192) (m:=192) (z:=20798) (w:=14466) s155_156 s156_157
private theorem s154_157 : Sum (candidate 5) 193409 576 62377 := join (a:=193409) (n:=192) (m:=384) (z:=27113) (w:=35264) s154_155 s155_157
private theorem s157_158 : Sum (candidate 5) 193985 192 7612 := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 5) 194177 192 12717 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 5) 194369 192 18558 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 5) 194177 384 31275 := join (a:=194177) (n:=192) (m:=192) (z:=12717) (w:=18558) s158_159 s159_160
private theorem s157_160 : Sum (candidate 5) 193985 576 38887 := join (a:=193985) (n:=192) (m:=384) (z:=7612) (w:=31275) s157_158 s158_160
private theorem s154_160 : Sum (candidate 5) 193409 1152 101264 := join (a:=193409) (n:=576) (m:=576) (z:=62377) (w:=38887) s154_157 s157_160
private theorem s149_160 : Sum (candidate 5) 192449 2112 276803 := join (a:=192449) (n:=960) (m:=1152) (z:=175539) (w:=101264) s149_154 s154_160
private theorem s160_161 : Sum (candidate 5) 194561 192 16746 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 5) 194753 192 13166 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 5) 194561 384 29912 := join (a:=194561) (n:=192) (m:=192) (z:=16746) (w:=13166) s160_161 s161_162
private theorem s162_163 : Sum (candidate 5) 194945 192 11558 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 5) 195137 192 12461 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 5) 195329 192 10672 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 5) 195137 384 23133 := join (a:=195137) (n:=192) (m:=192) (z:=12461) (w:=10672) s163_164 s164_165
private theorem s162_165 : Sum (candidate 5) 194945 576 34691 := join (a:=194945) (n:=192) (m:=384) (z:=11558) (w:=23133) s162_163 s163_165
private theorem s160_165 : Sum (candidate 5) 194561 960 64603 := join (a:=194561) (n:=384) (m:=576) (z:=29912) (w:=34691) s160_162 s162_165
private theorem s165_166 : Sum (candidate 5) 195521 192 11722 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 5) 195713 192 13383 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 5) 195905 192 17936 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 5) 195713 384 31319 := join (a:=195713) (n:=192) (m:=192) (z:=13383) (w:=17936) s166_167 s167_168
private theorem s165_168 : Sum (candidate 5) 195521 576 43041 := join (a:=195521) (n:=192) (m:=384) (z:=11722) (w:=31319) s165_166 s166_168
private theorem s168_169 : Sum (candidate 5) 196097 192 21595 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 5) 196289 192 26389 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 5) 196481 128 17419 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 5) 196289 320 43808 := join (a:=196289) (n:=192) (m:=128) (z:=26389) (w:=17419) s169_170 s170_171
private theorem s168_171 : Sum (candidate 5) 196097 512 65403 := join (a:=196097) (n:=192) (m:=320) (z:=21595) (w:=43808) s168_169 s169_171
private theorem s165_171 : Sum (candidate 5) 195521 1088 108444 := join (a:=195521) (n:=576) (m:=512) (z:=43041) (w:=65403) s165_168 s168_171
private theorem s160_171 : Sum (candidate 5) 194561 2048 173047 := join (a:=194561) (n:=960) (m:=1088) (z:=64603) (w:=108444) s160_165 s165_171
private theorem s149_171 : Sum (candidate 5) 192449 4160 449850 := join (a:=192449) (n:=2112) (m:=2048) (z:=276803) (w:=173047) s149_160 s160_171
private theorem s128_171 : Sum (candidate 5) 188417 8192 1662522 := join (a:=188417) (n:=4032) (m:=4160) (z:=1212672) (w:=449850) s128_149 s149_171
private theorem s85_171 : Sum (candidate 5) 180161 16448 3898607 := join (a:=180161) (n:=8256) (m:=8192) (z:=2236085) (w:=1662522) s85_128 s128_171
private theorem s0_171 : Sum (candidate 5) 163841 32768 3424862 := join (a:=163841) (n:=16320) (m:=16448) (z:=(-473745)) (w:=3898607) s0_85 s85_171
public theorem bound : Sum (candidate 5) 163841 32768 3424862 := s0_171
end ButheNumeric.Rect.RectHead5Part05
