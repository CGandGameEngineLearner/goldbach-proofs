module
public import RectOps
namespace ButheNumeric.Rect.RectHead4Part05
private theorem s0_1 : Sum (candidate 4) 163841 192 (-52177) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 4) 164033 192 (-48425) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 4) 163841 384 (-100602) := join (a:=163841) (n:=192) (m:=192) (z:=(-52177)) (w:=(-48425)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 4) 164225 192 (-50938) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 4) 164417 192 (-56313) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 4) 164609 192 (-63516) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 4) 164417 384 (-119829) := join (a:=164417) (n:=192) (m:=192) (z:=(-56313)) (w:=(-63516)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 4) 164225 576 (-170767) := join (a:=164225) (n:=192) (m:=384) (z:=(-50938)) (w:=(-119829)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 4) 163841 960 (-271369) := join (a:=163841) (n:=384) (m:=576) (z:=(-100602)) (w:=(-170767)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 4) 164801 192 (-61126) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 4) 164993 192 (-62706) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 4) 164801 384 (-123832) := join (a:=164801) (n:=192) (m:=192) (z:=(-61126)) (w:=(-62706)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 4) 165185 192 (-59856) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 4) 165377 192 (-65404) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 4) 165569 192 (-62635) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 4) 165377 384 (-128039) := join (a:=165377) (n:=192) (m:=192) (z:=(-65404)) (w:=(-62635)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 4) 165185 576 (-187895) := join (a:=165185) (n:=192) (m:=384) (z:=(-59856)) (w:=(-128039)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 4) 164801 960 (-311727) := join (a:=164801) (n:=384) (m:=576) (z:=(-123832)) (w:=(-187895)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 4) 163841 1920 (-583096) := join (a:=163841) (n:=960) (m:=960) (z:=(-271369)) (w:=(-311727)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 4) 165761 192 (-59420) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 4) 165953 192 (-56511) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 4) 165761 384 (-115931) := join (a:=165761) (n:=192) (m:=192) (z:=(-59420)) (w:=(-56511)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 4) 166145 192 (-54943) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 4) 166337 192 (-64414) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 4) 166529 192 (-60961) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 4) 166337 384 (-125375) := join (a:=166337) (n:=192) (m:=192) (z:=(-64414)) (w:=(-60961)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 4) 166145 576 (-180318) := join (a:=166145) (n:=192) (m:=384) (z:=(-54943)) (w:=(-125375)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 4) 165761 960 (-296249) := join (a:=165761) (n:=384) (m:=576) (z:=(-115931)) (w:=(-180318)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 4) 166721 192 (-62017) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 4) 166913 192 (-71278) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 4) 167105 192 (-65834) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 4) 166913 384 (-137112) := join (a:=166913) (n:=192) (m:=192) (z:=(-71278)) (w:=(-65834)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 4) 166721 576 (-199129) := join (a:=166721) (n:=192) (m:=384) (z:=(-62017)) (w:=(-137112)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 4) 167297 192 (-53434) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 4) 167489 192 (-53348) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 4) 167681 192 (-46682) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 4) 167489 384 (-100030) := join (a:=167489) (n:=192) (m:=192) (z:=(-53348)) (w:=(-46682)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 4) 167297 576 (-153464) := join (a:=167297) (n:=192) (m:=384) (z:=(-53434)) (w:=(-100030)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 4) 166721 1152 (-352593) := join (a:=166721) (n:=576) (m:=576) (z:=(-199129)) (w:=(-153464)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 4) 165761 2112 (-648842) := join (a:=165761) (n:=960) (m:=1152) (z:=(-296249)) (w:=(-352593)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 4) 163841 4032 (-1231938) := join (a:=163841) (n:=1920) (m:=2112) (z:=(-583096)) (w:=(-648842)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 4) 167873 192 (-30990) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 4) 168065 192 (-23126) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 4) 167873 384 (-54116) := join (a:=167873) (n:=192) (m:=192) (z:=(-30990)) (w:=(-23126)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 4) 168257 192 (-24160) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 4) 168449 192 (-23284) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 4) 168641 192 (-23839) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 4) 168449 384 (-47123) := join (a:=168449) (n:=192) (m:=192) (z:=(-23284)) (w:=(-23839)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 4) 168257 576 (-71283) := join (a:=168257) (n:=192) (m:=384) (z:=(-24160)) (w:=(-47123)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 4) 167873 960 (-125399) := join (a:=167873) (n:=384) (m:=576) (z:=(-54116)) (w:=(-71283)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 4) 168833 192 (-15605) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 4) 169025 192 (-13574) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 4) 168833 384 (-29179) := join (a:=168833) (n:=192) (m:=192) (z:=(-15605)) (w:=(-13574)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 4) 169217 192 (-6110) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 4) 169409 192 (-11343) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 4) 169601 192 (-9504) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 4) 169409 384 (-20847) := join (a:=169409) (n:=192) (m:=192) (z:=(-11343)) (w:=(-9504)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 4) 169217 576 (-26957) := join (a:=169217) (n:=192) (m:=384) (z:=(-6110)) (w:=(-20847)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 4) 168833 960 (-56136) := join (a:=168833) (n:=384) (m:=576) (z:=(-29179)) (w:=(-26957)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 4) 167873 1920 (-181535) := join (a:=167873) (n:=960) (m:=960) (z:=(-125399)) (w:=(-56136)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 4) 169793 192 (-245) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 4) 169985 192 (-11321) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 4) 169793 384 (-11566) := join (a:=169793) (n:=192) (m:=192) (z:=(-245)) (w:=(-11321)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 4) 170177 192 (-14423) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 4) 170369 192 (-16000) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 4) 170561 192 (-13392) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 4) 170369 384 (-29392) := join (a:=170369) (n:=192) (m:=192) (z:=(-16000)) (w:=(-13392)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 4) 170177 576 (-43815) := join (a:=170177) (n:=192) (m:=384) (z:=(-14423)) (w:=(-29392)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 4) 169793 960 (-55381) := join (a:=169793) (n:=384) (m:=576) (z:=(-11566)) (w:=(-43815)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 4) 170753 192 (-15416) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 4) 170945 192 (-15734) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 4) 171137 192 (-11143) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 4) 170945 384 (-26877) := join (a:=170945) (n:=192) (m:=192) (z:=(-15734)) (w:=(-11143)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 4) 170753 576 (-42293) := join (a:=170753) (n:=192) (m:=384) (z:=(-15416)) (w:=(-26877)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 4) 171329 192 (-18679) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 4) 171521 192 (-23202) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 4) 171713 192 (-12372) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 4) 171521 384 (-35574) := join (a:=171521) (n:=192) (m:=192) (z:=(-23202)) (w:=(-12372)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 4) 171329 576 (-54253) := join (a:=171329) (n:=192) (m:=384) (z:=(-18679)) (w:=(-35574)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 4) 170753 1152 (-96546) := join (a:=170753) (n:=576) (m:=576) (z:=(-42293)) (w:=(-54253)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 4) 169793 2112 (-151927) := join (a:=169793) (n:=960) (m:=1152) (z:=(-55381)) (w:=(-96546)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 4) 167873 4032 (-333462) := join (a:=167873) (n:=1920) (m:=2112) (z:=(-181535)) (w:=(-151927)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 4) 163841 8064 (-1565400) := join (a:=163841) (n:=4032) (m:=4032) (z:=(-1231938)) (w:=(-333462)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 4) 171905 192 (-3808) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 4) 172097 192 (-4315) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 4) 171905 384 (-8123) := join (a:=171905) (n:=192) (m:=192) (z:=(-3808)) (w:=(-4315)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 4) 172289 192 (-1244) := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 4) 172481 192 (-5210) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 4) 172673 192 (-9168) := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 4) 172481 384 (-14378) := join (a:=172481) (n:=192) (m:=192) (z:=(-5210)) (w:=(-9168)) s45_46 s46_47
private theorem s44_47 : Sum (candidate 4) 172289 576 (-15622) := join (a:=172289) (n:=192) (m:=384) (z:=(-1244)) (w:=(-14378)) s44_45 s45_47
private theorem s42_47 : Sum (candidate 4) 171905 960 (-23745) := join (a:=171905) (n:=384) (m:=576) (z:=(-8123)) (w:=(-15622)) s42_44 s44_47
private theorem s47_48 : Sum (candidate 4) 172865 192 (-12795) := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 4) 173057 192 (-12529) := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 4) 172865 384 (-25324) := join (a:=172865) (n:=192) (m:=192) (z:=(-12795)) (w:=(-12529)) s47_48 s48_49
private theorem s49_50 : Sum (candidate 4) 173249 192 (-13603) := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 4) 173441 192 (-19188) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 4) 173633 192 (-16609) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 4) 173441 384 (-35797) := join (a:=173441) (n:=192) (m:=192) (z:=(-19188)) (w:=(-16609)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 4) 173249 576 (-49400) := join (a:=173249) (n:=192) (m:=384) (z:=(-13603)) (w:=(-35797)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 4) 172865 960 (-74724) := join (a:=172865) (n:=384) (m:=576) (z:=(-25324)) (w:=(-49400)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 4) 171905 1920 (-98469) := join (a:=171905) (n:=960) (m:=960) (z:=(-23745)) (w:=(-74724)) s42_47 s47_52
private theorem s52_53 : Sum (candidate 4) 173825 192 (-12727) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 4) 174017 192 (-11277) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 4) 173825 384 (-24004) := join (a:=173825) (n:=192) (m:=192) (z:=(-12727)) (w:=(-11277)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 4) 174209 192 (-6500) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 4) 174401 192 (-8658) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 4) 174593 192 2165 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 4) 174401 384 (-6493) := join (a:=174401) (n:=192) (m:=192) (z:=(-8658)) (w:=2165) s55_56 s56_57
private theorem s54_57 : Sum (candidate 4) 174209 576 (-12993) := join (a:=174209) (n:=192) (m:=384) (z:=(-6500)) (w:=(-6493)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 4) 173825 960 (-36997) := join (a:=173825) (n:=384) (m:=576) (z:=(-24004)) (w:=(-12993)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 4) 174785 192 4359 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 4) 174977 192 9872 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 4) 175169 192 10607 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 4) 174977 384 20479 := join (a:=174977) (n:=192) (m:=192) (z:=9872) (w:=10607) s58_59 s59_60
private theorem s57_60 : Sum (candidate 4) 174785 576 24838 := join (a:=174785) (n:=192) (m:=384) (z:=4359) (w:=20479) s57_58 s58_60
private theorem s60_61 : Sum (candidate 4) 175361 192 10724 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 4) 175553 192 11271 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 4) 175745 192 4763 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 4) 175553 384 16034 := join (a:=175553) (n:=192) (m:=192) (z:=11271) (w:=4763) s61_62 s62_63
private theorem s60_63 : Sum (candidate 4) 175361 576 26758 := join (a:=175361) (n:=192) (m:=384) (z:=10724) (w:=16034) s60_61 s61_63
private theorem s57_63 : Sum (candidate 4) 174785 1152 51596 := join (a:=174785) (n:=576) (m:=576) (z:=24838) (w:=26758) s57_60 s60_63
private theorem s52_63 : Sum (candidate 4) 173825 2112 14599 := join (a:=173825) (n:=960) (m:=1152) (z:=(-36997)) (w:=51596) s52_57 s57_63
private theorem s42_63 : Sum (candidate 4) 171905 4032 (-83870) := join (a:=171905) (n:=1920) (m:=2112) (z:=(-98469)) (w:=14599) s42_52 s52_63
private theorem s63_64 : Sum (candidate 4) 175937 192 (-842) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 4) 176129 192 (-6639) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 4) 175937 384 (-7481) := join (a:=175937) (n:=192) (m:=192) (z:=(-842)) (w:=(-6639)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 4) 176321 192 (-4631) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 4) 176513 192 (-5578) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 4) 176705 192 (-17703) := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 4) 176513 384 (-23281) := join (a:=176513) (n:=192) (m:=192) (z:=(-5578)) (w:=(-17703)) s66_67 s67_68
private theorem s65_68 : Sum (candidate 4) 176321 576 (-27912) := join (a:=176321) (n:=192) (m:=384) (z:=(-4631)) (w:=(-23281)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 4) 175937 960 (-35393) := join (a:=175937) (n:=384) (m:=576) (z:=(-7481)) (w:=(-27912)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 4) 176897 192 (-22616) := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 4) 177089 192 (-24216) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 4) 177281 192 (-29557) := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 4) 177089 384 (-53773) := join (a:=177089) (n:=192) (m:=192) (z:=(-24216)) (w:=(-29557)) s69_70 s70_71
private theorem s68_71 : Sum (candidate 4) 176897 576 (-76389) := join (a:=176897) (n:=192) (m:=384) (z:=(-22616)) (w:=(-53773)) s68_69 s69_71
private theorem s71_72 : Sum (candidate 4) 177473 192 (-32908) := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 4) 177665 192 (-32507) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 4) 177857 192 (-36095) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 4) 177665 384 (-68602) := join (a:=177665) (n:=192) (m:=192) (z:=(-32507)) (w:=(-36095)) s72_73 s73_74
private theorem s71_74 : Sum (candidate 4) 177473 576 (-101510) := join (a:=177473) (n:=192) (m:=384) (z:=(-32908)) (w:=(-68602)) s71_72 s72_74
private theorem s68_74 : Sum (candidate 4) 176897 1152 (-177899) := join (a:=176897) (n:=576) (m:=576) (z:=(-76389)) (w:=(-101510)) s68_71 s71_74
private theorem s63_74 : Sum (candidate 4) 175937 2112 (-213292) := join (a:=175937) (n:=960) (m:=1152) (z:=(-35393)) (w:=(-177899)) s63_68 s68_74
private theorem s74_75 : Sum (candidate 4) 178049 192 (-34668) := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 4) 178241 192 (-40519) := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 4) 178049 384 (-75187) := join (a:=178049) (n:=192) (m:=192) (z:=(-34668)) (w:=(-40519)) s74_75 s75_76
private theorem s76_77 : Sum (candidate 4) 178433 192 (-44896) := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 4) 178625 192 (-37763) := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 4) 178817 192 (-29528) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 4) 178625 384 (-67291) := join (a:=178625) (n:=192) (m:=192) (z:=(-37763)) (w:=(-29528)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 4) 178433 576 (-112187) := join (a:=178433) (n:=192) (m:=384) (z:=(-44896)) (w:=(-67291)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 4) 178049 960 (-187374) := join (a:=178049) (n:=384) (m:=576) (z:=(-75187)) (w:=(-112187)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 4) 179009 192 (-17893) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 4) 179201 192 (-17816) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 4) 179393 192 (-16770) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 4) 179201 384 (-34586) := join (a:=179201) (n:=192) (m:=192) (z:=(-17816)) (w:=(-16770)) s80_81 s81_82
private theorem s79_82 : Sum (candidate 4) 179009 576 (-52479) := join (a:=179009) (n:=192) (m:=384) (z:=(-17893)) (w:=(-34586)) s79_80 s80_82
private theorem s82_83 : Sum (candidate 4) 179585 192 (-18686) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 4) 179777 192 (-22950) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 4) 179969 192 (-20138) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 4) 179777 384 (-43088) := join (a:=179777) (n:=192) (m:=192) (z:=(-22950)) (w:=(-20138)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 4) 179585 576 (-61774) := join (a:=179585) (n:=192) (m:=384) (z:=(-18686)) (w:=(-43088)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 4) 179009 1152 (-114253) := join (a:=179009) (n:=576) (m:=576) (z:=(-52479)) (w:=(-61774)) s79_82 s82_85
private theorem s74_85 : Sum (candidate 4) 178049 2112 (-301627) := join (a:=178049) (n:=960) (m:=1152) (z:=(-187374)) (w:=(-114253)) s74_79 s79_85
private theorem s63_85 : Sum (candidate 4) 175937 4224 (-514919) := join (a:=175937) (n:=2112) (m:=2112) (z:=(-213292)) (w:=(-301627)) s63_74 s74_85
private theorem s42_85 : Sum (candidate 4) 171905 8256 (-598789) := join (a:=171905) (n:=4032) (m:=4224) (z:=(-83870)) (w:=(-514919)) s42_63 s63_85
private theorem s0_85 : Sum (candidate 4) 163841 16320 (-2164189) := join (a:=163841) (n:=8064) (m:=8256) (z:=(-1565400)) (w:=(-598789)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 4) 180161 192 (-24404) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 4) 180353 192 (-19418) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 4) 180161 384 (-43822) := join (a:=180161) (n:=192) (m:=192) (z:=(-24404)) (w:=(-19418)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 4) 180545 192 (-14362) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 4) 180737 192 (-23946) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 4) 180929 192 (-22643) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 4) 180737 384 (-46589) := join (a:=180737) (n:=192) (m:=192) (z:=(-23946)) (w:=(-22643)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 4) 180545 576 (-60951) := join (a:=180545) (n:=192) (m:=384) (z:=(-14362)) (w:=(-46589)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 4) 180161 960 (-104773) := join (a:=180161) (n:=384) (m:=576) (z:=(-43822)) (w:=(-60951)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 4) 181121 192 (-19047) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 4) 181313 192 (-9264) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 4) 181121 384 (-28311) := join (a:=181121) (n:=192) (m:=192) (z:=(-19047)) (w:=(-9264)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 4) 181505 192 (-5027) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 4) 181697 192 (-9736) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 4) 181889 192 (-5413) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 4) 181697 384 (-15149) := join (a:=181697) (n:=192) (m:=192) (z:=(-9736)) (w:=(-5413)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 4) 181505 576 (-20176) := join (a:=181505) (n:=192) (m:=384) (z:=(-5027)) (w:=(-15149)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 4) 181121 960 (-48487) := join (a:=181121) (n:=384) (m:=576) (z:=(-28311)) (w:=(-20176)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 4) 180161 1920 (-153260) := join (a:=180161) (n:=960) (m:=960) (z:=(-104773)) (w:=(-48487)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 4) 182081 192 (-2060) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 4) 182273 192 (-3574) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 4) 182081 384 (-5634) := join (a:=182081) (n:=192) (m:=192) (z:=(-2060)) (w:=(-3574)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 4) 182465 192 (-3875) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 4) 182657 192 2379 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 4) 182849 192 3584 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 4) 182657 384 5963 := join (a:=182657) (n:=192) (m:=192) (z:=2379) (w:=3584) s98_99 s99_100
private theorem s97_100 : Sum (candidate 4) 182465 576 2088 := join (a:=182465) (n:=192) (m:=384) (z:=(-3875)) (w:=5963) s97_98 s98_100
private theorem s95_100 : Sum (candidate 4) 182081 960 (-3546) := join (a:=182081) (n:=384) (m:=576) (z:=(-5634)) (w:=2088) s95_97 s97_100
private theorem s100_101 : Sum (candidate 4) 183041 192 1348 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 4) 183233 192 218 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 4) 183425 192 1762 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 4) 183233 384 1980 := join (a:=183233) (n:=192) (m:=192) (z:=218) (w:=1762) s101_102 s102_103
private theorem s100_103 : Sum (candidate 4) 183041 576 3328 := join (a:=183041) (n:=192) (m:=384) (z:=1348) (w:=1980) s100_101 s101_103
private theorem s103_104 : Sum (candidate 4) 183617 192 (-312) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 4) 183809 192 687 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 4) 184001 192 (-1085) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 4) 183809 384 (-398) := join (a:=183809) (n:=192) (m:=192) (z:=687) (w:=(-1085)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 4) 183617 576 (-710) := join (a:=183617) (n:=192) (m:=384) (z:=(-312)) (w:=(-398)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 4) 183041 1152 2618 := join (a:=183041) (n:=576) (m:=576) (z:=3328) (w:=(-710)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 4) 182081 2112 (-928) := join (a:=182081) (n:=960) (m:=1152) (z:=(-3546)) (w:=2618) s95_100 s100_106
private theorem s85_106 : Sum (candidate 4) 180161 4032 (-154188) := join (a:=180161) (n:=1920) (m:=2112) (z:=(-153260)) (w:=(-928)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 4) 184193 192 (-7270) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 4) 184385 192 (-821) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 4) 184193 384 (-8091) := join (a:=184193) (n:=192) (m:=192) (z:=(-7270)) (w:=(-821)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 4) 184577 192 (-862) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 4) 184769 192 (-2416) := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 4) 184961 192 (-5832) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 4) 184769 384 (-8248) := join (a:=184769) (n:=192) (m:=192) (z:=(-2416)) (w:=(-5832)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 4) 184577 576 (-9110) := join (a:=184577) (n:=192) (m:=384) (z:=(-862)) (w:=(-8248)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 4) 184193 960 (-17201) := join (a:=184193) (n:=384) (m:=576) (z:=(-8091)) (w:=(-9110)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 4) 185153 192 (-10992) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 4) 185345 192 (-13606) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 4) 185537 192 (-17172) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 4) 185345 384 (-30778) := join (a:=185345) (n:=192) (m:=192) (z:=(-13606)) (w:=(-17172)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 4) 185153 576 (-41770) := join (a:=185153) (n:=192) (m:=384) (z:=(-10992)) (w:=(-30778)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 4) 185729 192 (-19754) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 4) 185921 192 (-23493) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 4) 186113 192 (-19816) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 4) 185921 384 (-43309) := join (a:=185921) (n:=192) (m:=192) (z:=(-23493)) (w:=(-19816)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 4) 185729 576 (-63063) := join (a:=185729) (n:=192) (m:=384) (z:=(-19754)) (w:=(-43309)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 4) 185153 1152 (-104833) := join (a:=185153) (n:=576) (m:=576) (z:=(-41770)) (w:=(-63063)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 4) 184193 2112 (-122034) := join (a:=184193) (n:=960) (m:=1152) (z:=(-17201)) (w:=(-104833)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 4) 186305 192 (-16027) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 4) 186497 192 (-9137) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 4) 186305 384 (-25164) := join (a:=186305) (n:=192) (m:=192) (z:=(-16027)) (w:=(-9137)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 4) 186689 192 (-5682) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 4) 186881 192 (-7437) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 4) 187073 192 (-1831) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 4) 186881 384 (-9268) := join (a:=186881) (n:=192) (m:=192) (z:=(-7437)) (w:=(-1831)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 4) 186689 576 (-14950) := join (a:=186689) (n:=192) (m:=384) (z:=(-5682)) (w:=(-9268)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 4) 186305 960 (-40114) := join (a:=186305) (n:=384) (m:=576) (z:=(-25164)) (w:=(-14950)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 4) 187265 192 (-7055) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 4) 187457 192 (-3552) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 4) 187649 192 943 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 4) 187457 384 (-2609) := join (a:=187457) (n:=192) (m:=192) (z:=(-3552)) (w:=943) s123_124 s124_125
private theorem s122_125 : Sum (candidate 4) 187265 576 (-9664) := join (a:=187265) (n:=192) (m:=384) (z:=(-7055)) (w:=(-2609)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 4) 187841 192 (-5213) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 4) 188033 192 (-13355) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 4) 188225 192 (-20306) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 4) 188033 384 (-33661) := join (a:=188033) (n:=192) (m:=192) (z:=(-13355)) (w:=(-20306)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 4) 187841 576 (-38874) := join (a:=187841) (n:=192) (m:=384) (z:=(-5213)) (w:=(-33661)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 4) 187265 1152 (-48538) := join (a:=187265) (n:=576) (m:=576) (z:=(-9664)) (w:=(-38874)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 4) 186305 2112 (-88652) := join (a:=186305) (n:=960) (m:=1152) (z:=(-40114)) (w:=(-48538)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 4) 184193 4224 (-210686) := join (a:=184193) (n:=2112) (m:=2112) (z:=(-122034)) (w:=(-88652)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 4) 180161 8256 (-364874) := join (a:=180161) (n:=4032) (m:=4224) (z:=(-154188)) (w:=(-210686)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 4) 188417 192 (-26635) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 4) 188609 192 (-25248) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 4) 188417 384 (-51883) := join (a:=188417) (n:=192) (m:=192) (z:=(-26635)) (w:=(-25248)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 4) 188801 192 (-27708) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 4) 188993 192 (-18668) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 4) 189185 192 (-15658) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 4) 188993 384 (-34326) := join (a:=188993) (n:=192) (m:=192) (z:=(-18668)) (w:=(-15658)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 4) 188801 576 (-62034) := join (a:=188801) (n:=192) (m:=384) (z:=(-27708)) (w:=(-34326)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 4) 188417 960 (-113917) := join (a:=188417) (n:=384) (m:=576) (z:=(-51883)) (w:=(-62034)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 4) 189377 192 (-22343) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 4) 189569 192 (-27419) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 4) 189377 384 (-49762) := join (a:=189377) (n:=192) (m:=192) (z:=(-22343)) (w:=(-27419)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 4) 189761 192 (-25783) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 4) 189953 192 (-21416) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 4) 190145 192 (-16151) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 4) 189953 384 (-37567) := join (a:=189953) (n:=192) (m:=192) (z:=(-21416)) (w:=(-16151)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 4) 189761 576 (-63350) := join (a:=189761) (n:=192) (m:=384) (z:=(-25783)) (w:=(-37567)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 4) 189377 960 (-113112) := join (a:=189377) (n:=384) (m:=576) (z:=(-49762)) (w:=(-63350)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 4) 188417 1920 (-227029) := join (a:=188417) (n:=960) (m:=960) (z:=(-113917)) (w:=(-113112)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 4) 190337 192 (-15666) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 4) 190529 192 (-18029) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 4) 190337 384 (-33695) := join (a:=190337) (n:=192) (m:=192) (z:=(-15666)) (w:=(-18029)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 4) 190721 192 (-16209) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 4) 190913 192 (-15835) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 4) 191105 192 (-17131) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 4) 190913 384 (-32966) := join (a:=190913) (n:=192) (m:=192) (z:=(-15835)) (w:=(-17131)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 4) 190721 576 (-49175) := join (a:=190721) (n:=192) (m:=384) (z:=(-16209)) (w:=(-32966)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 4) 190337 960 (-82870) := join (a:=190337) (n:=384) (m:=576) (z:=(-33695)) (w:=(-49175)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 4) 191297 192 (-20283) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 4) 191489 192 (-23555) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 4) 191681 192 (-22946) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 4) 191489 384 (-46501) := join (a:=191489) (n:=192) (m:=192) (z:=(-23555)) (w:=(-22946)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 4) 191297 576 (-66784) := join (a:=191297) (n:=192) (m:=384) (z:=(-20283)) (w:=(-46501)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 4) 191873 192 (-18877) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 4) 192065 192 (-17930) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 4) 192257 192 (-18051) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 4) 192065 384 (-35981) := join (a:=192065) (n:=192) (m:=192) (z:=(-17930)) (w:=(-18051)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 4) 191873 576 (-54858) := join (a:=191873) (n:=192) (m:=384) (z:=(-18877)) (w:=(-35981)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 4) 191297 1152 (-121642) := join (a:=191297) (n:=576) (m:=576) (z:=(-66784)) (w:=(-54858)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 4) 190337 2112 (-204512) := join (a:=190337) (n:=960) (m:=1152) (z:=(-82870)) (w:=(-121642)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 4) 188417 4032 (-431541) := join (a:=188417) (n:=1920) (m:=2112) (z:=(-227029)) (w:=(-204512)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 4) 192449 192 (-24498) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 4) 192641 192 (-22801) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 4) 192449 384 (-47299) := join (a:=192449) (n:=192) (m:=192) (z:=(-24498)) (w:=(-22801)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 4) 192833 192 (-23385) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 4) 193025 192 (-25210) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 4) 193217 192 (-33270) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 4) 193025 384 (-58480) := join (a:=193025) (n:=192) (m:=192) (z:=(-25210)) (w:=(-33270)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 4) 192833 576 (-81865) := join (a:=192833) (n:=192) (m:=384) (z:=(-23385)) (w:=(-58480)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 4) 192449 960 (-129164) := join (a:=192449) (n:=384) (m:=576) (z:=(-47299)) (w:=(-81865)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 4) 193409 192 (-34099) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 4) 193601 192 (-31897) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 4) 193793 192 (-35256) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 4) 193601 384 (-67153) := join (a:=193601) (n:=192) (m:=192) (z:=(-31897)) (w:=(-35256)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 4) 193409 576 (-101252) := join (a:=193409) (n:=192) (m:=384) (z:=(-34099)) (w:=(-67153)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 4) 193985 192 (-38445) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 4) 194177 192 (-39669) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 4) 194369 192 (-39866) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 4) 194177 384 (-79535) := join (a:=194177) (n:=192) (m:=192) (z:=(-39669)) (w:=(-39866)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 4) 193985 576 (-117980) := join (a:=193985) (n:=192) (m:=384) (z:=(-38445)) (w:=(-79535)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 4) 193409 1152 (-219232) := join (a:=193409) (n:=576) (m:=576) (z:=(-101252)) (w:=(-117980)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 4) 192449 2112 (-348396) := join (a:=192449) (n:=960) (m:=1152) (z:=(-129164)) (w:=(-219232)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 4) 194561 192 (-32488) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 4) 194753 192 (-31800) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 4) 194561 384 (-64288) := join (a:=194561) (n:=192) (m:=192) (z:=(-32488)) (w:=(-31800)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 4) 194945 192 (-31275) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 4) 195137 192 (-30756) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 4) 195329 192 (-28822) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 4) 195137 384 (-59578) := join (a:=195137) (n:=192) (m:=192) (z:=(-30756)) (w:=(-28822)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 4) 194945 576 (-90853) := join (a:=194945) (n:=192) (m:=384) (z:=(-31275)) (w:=(-59578)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 4) 194561 960 (-155141) := join (a:=194561) (n:=384) (m:=576) (z:=(-64288)) (w:=(-90853)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 4) 195521 192 (-24413) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 4) 195713 192 (-21759) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 4) 195905 192 (-19790) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 4) 195713 384 (-41549) := join (a:=195713) (n:=192) (m:=192) (z:=(-21759)) (w:=(-19790)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 4) 195521 576 (-65962) := join (a:=195521) (n:=192) (m:=384) (z:=(-24413)) (w:=(-41549)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 4) 196097 192 (-30557) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 4) 196289 192 (-30444) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 4) 196481 128 (-21832) := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 4) 196289 320 (-52276) := join (a:=196289) (n:=192) (m:=128) (z:=(-30444)) (w:=(-21832)) s169_170 s170_171
private theorem s168_171 : Sum (candidate 4) 196097 512 (-82833) := join (a:=196097) (n:=192) (m:=320) (z:=(-30557)) (w:=(-52276)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 4) 195521 1088 (-148795) := join (a:=195521) (n:=576) (m:=512) (z:=(-65962)) (w:=(-82833)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 4) 194561 2048 (-303936) := join (a:=194561) (n:=960) (m:=1088) (z:=(-155141)) (w:=(-148795)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 4) 192449 4160 (-652332) := join (a:=192449) (n:=2112) (m:=2048) (z:=(-348396)) (w:=(-303936)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 4) 188417 8192 (-1083873) := join (a:=188417) (n:=4032) (m:=4160) (z:=(-431541)) (w:=(-652332)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 4) 180161 16448 (-1448747) := join (a:=180161) (n:=8256) (m:=8192) (z:=(-364874)) (w:=(-1083873)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 4) 163841 32768 (-3612936) := join (a:=163841) (n:=16320) (m:=16448) (z:=(-2164189)) (w:=(-1448747)) s0_85 s85_171
public theorem bound : Sum (candidate 4) 163841 32768 (-3612936) := s0_171
end ButheNumeric.Rect.RectHead4Part05
