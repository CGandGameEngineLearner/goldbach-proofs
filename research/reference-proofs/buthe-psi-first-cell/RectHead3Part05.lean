module
public import RectOps
namespace ButheNumeric.Rect.RectHead3Part05
private theorem s0_1 : Sum (candidate 3) 163841 192 (-78401) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 3) 164033 192 (-69629) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 3) 163841 384 (-148030) := join (a:=163841) (n:=192) (m:=192) (z:=(-78401)) (w:=(-69629)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 3) 164225 192 (-61111) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 3) 164417 192 (-58136) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 3) 164609 192 (-68666) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 3) 164417 384 (-126802) := join (a:=164417) (n:=192) (m:=192) (z:=(-58136)) (w:=(-68666)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 3) 164225 576 (-187913) := join (a:=164225) (n:=192) (m:=384) (z:=(-61111)) (w:=(-126802)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 3) 163841 960 (-335943) := join (a:=163841) (n:=384) (m:=576) (z:=(-148030)) (w:=(-187913)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 3) 164801 192 (-66319) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 3) 164993 192 (-60453) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 3) 164801 384 (-126772) := join (a:=164801) (n:=192) (m:=192) (z:=(-66319)) (w:=(-60453)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 3) 165185 192 (-67687) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 3) 165377 192 (-68226) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 3) 165569 192 (-61866) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 3) 165377 384 (-130092) := join (a:=165377) (n:=192) (m:=192) (z:=(-68226)) (w:=(-61866)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 3) 165185 576 (-197779) := join (a:=165185) (n:=192) (m:=384) (z:=(-67687)) (w:=(-130092)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 3) 164801 960 (-324551) := join (a:=164801) (n:=384) (m:=576) (z:=(-126772)) (w:=(-197779)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 3) 163841 1920 (-660494) := join (a:=163841) (n:=960) (m:=960) (z:=(-335943)) (w:=(-324551)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 3) 165761 192 (-60853) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 3) 165953 192 (-55656) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 3) 165761 384 (-116509) := join (a:=165761) (n:=192) (m:=192) (z:=(-60853)) (w:=(-55656)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 3) 166145 192 (-54697) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 3) 166337 192 (-48249) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 3) 166529 192 (-47977) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 3) 166337 384 (-96226) := join (a:=166337) (n:=192) (m:=192) (z:=(-48249)) (w:=(-47977)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 3) 166145 576 (-150923) := join (a:=166145) (n:=192) (m:=384) (z:=(-54697)) (w:=(-96226)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 3) 165761 960 (-267432) := join (a:=165761) (n:=384) (m:=576) (z:=(-116509)) (w:=(-150923)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 3) 166721 192 (-48995) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 3) 166913 192 (-42458) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 3) 167105 192 (-43211) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 3) 166913 384 (-85669) := join (a:=166913) (n:=192) (m:=192) (z:=(-42458)) (w:=(-43211)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 3) 166721 576 (-134664) := join (a:=166721) (n:=192) (m:=384) (z:=(-48995)) (w:=(-85669)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 3) 167297 192 (-49423) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 3) 167489 192 (-55460) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 3) 167681 192 (-54807) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 3) 167489 384 (-110267) := join (a:=167489) (n:=192) (m:=192) (z:=(-55460)) (w:=(-54807)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 3) 167297 576 (-159690) := join (a:=167297) (n:=192) (m:=384) (z:=(-49423)) (w:=(-110267)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 3) 166721 1152 (-294354) := join (a:=166721) (n:=576) (m:=576) (z:=(-134664)) (w:=(-159690)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 3) 165761 2112 (-561786) := join (a:=165761) (n:=960) (m:=1152) (z:=(-267432)) (w:=(-294354)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 3) 163841 4032 (-1222280) := join (a:=163841) (n:=1920) (m:=2112) (z:=(-660494)) (w:=(-561786)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 3) 167873 192 (-48356) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 3) 168065 192 (-38863) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 3) 167873 384 (-87219) := join (a:=167873) (n:=192) (m:=192) (z:=(-48356)) (w:=(-38863)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 3) 168257 192 (-36863) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 3) 168449 192 (-32916) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 3) 168641 192 (-33150) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 3) 168449 384 (-66066) := join (a:=168449) (n:=192) (m:=192) (z:=(-32916)) (w:=(-33150)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 3) 168257 576 (-102929) := join (a:=168257) (n:=192) (m:=384) (z:=(-36863)) (w:=(-66066)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 3) 167873 960 (-190148) := join (a:=167873) (n:=384) (m:=576) (z:=(-87219)) (w:=(-102929)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 3) 168833 192 (-39344) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 3) 169025 192 (-43941) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 3) 168833 384 (-83285) := join (a:=168833) (n:=192) (m:=192) (z:=(-39344)) (w:=(-43941)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 3) 169217 192 (-51248) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 3) 169409 192 (-53388) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 3) 169601 192 (-55414) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 3) 169409 384 (-108802) := join (a:=169409) (n:=192) (m:=192) (z:=(-53388)) (w:=(-55414)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 3) 169217 576 (-160050) := join (a:=169217) (n:=192) (m:=384) (z:=(-51248)) (w:=(-108802)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 3) 168833 960 (-243335) := join (a:=168833) (n:=384) (m:=576) (z:=(-83285)) (w:=(-160050)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 3) 167873 1920 (-433483) := join (a:=167873) (n:=960) (m:=960) (z:=(-190148)) (w:=(-243335)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 3) 169793 192 (-57604) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 3) 169985 192 (-56415) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 3) 169793 384 (-114019) := join (a:=169793) (n:=192) (m:=192) (z:=(-57604)) (w:=(-56415)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 3) 170177 192 (-52194) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 3) 170369 192 (-55520) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 3) 170561 192 (-44378) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 3) 170369 384 (-99898) := join (a:=170369) (n:=192) (m:=192) (z:=(-55520)) (w:=(-44378)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 3) 170177 576 (-152092) := join (a:=170177) (n:=192) (m:=384) (z:=(-52194)) (w:=(-99898)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 3) 169793 960 (-266111) := join (a:=169793) (n:=384) (m:=576) (z:=(-114019)) (w:=(-152092)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 3) 170753 192 (-46228) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 3) 170945 192 (-49074) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 3) 171137 192 (-39440) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 3) 170945 384 (-88514) := join (a:=170945) (n:=192) (m:=192) (z:=(-49074)) (w:=(-39440)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 3) 170753 576 (-134742) := join (a:=170753) (n:=192) (m:=384) (z:=(-46228)) (w:=(-88514)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 3) 171329 192 (-32690) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 3) 171521 192 (-38405) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 3) 171713 192 (-42682) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 3) 171521 384 (-81087) := join (a:=171521) (n:=192) (m:=192) (z:=(-38405)) (w:=(-42682)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 3) 171329 576 (-113777) := join (a:=171329) (n:=192) (m:=384) (z:=(-32690)) (w:=(-81087)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 3) 170753 1152 (-248519) := join (a:=170753) (n:=576) (m:=576) (z:=(-134742)) (w:=(-113777)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 3) 169793 2112 (-514630) := join (a:=169793) (n:=960) (m:=1152) (z:=(-266111)) (w:=(-248519)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 3) 167873 4032 (-948113) := join (a:=167873) (n:=1920) (m:=2112) (z:=(-433483)) (w:=(-514630)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 3) 163841 8064 (-2170393) := join (a:=163841) (n:=4032) (m:=4032) (z:=(-1222280)) (w:=(-948113)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 3) 171905 192 (-45273) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 3) 172097 192 (-44501) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 3) 171905 384 (-89774) := join (a:=171905) (n:=192) (m:=192) (z:=(-45273)) (w:=(-44501)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 3) 172289 192 (-41560) := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 3) 172481 192 (-47288) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 3) 172673 192 (-42985) := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 3) 172481 384 (-90273) := join (a:=172481) (n:=192) (m:=192) (z:=(-47288)) (w:=(-42985)) s45_46 s46_47
private theorem s44_47 : Sum (candidate 3) 172289 576 (-131833) := join (a:=172289) (n:=192) (m:=384) (z:=(-41560)) (w:=(-90273)) s44_45 s45_47
private theorem s42_47 : Sum (candidate 3) 171905 960 (-221607) := join (a:=171905) (n:=384) (m:=576) (z:=(-89774)) (w:=(-131833)) s42_44 s44_47
private theorem s47_48 : Sum (candidate 3) 172865 192 (-34451) := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 3) 173057 192 (-27860) := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 3) 172865 384 (-62311) := join (a:=172865) (n:=192) (m:=192) (z:=(-34451)) (w:=(-27860)) s47_48 s48_49
private theorem s49_50 : Sum (candidate 3) 173249 192 (-30129) := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 3) 173441 192 (-30100) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 3) 173633 192 (-31973) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 3) 173441 384 (-62073) := join (a:=173441) (n:=192) (m:=192) (z:=(-30100)) (w:=(-31973)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 3) 173249 576 (-92202) := join (a:=173249) (n:=192) (m:=384) (z:=(-30129)) (w:=(-62073)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 3) 172865 960 (-154513) := join (a:=172865) (n:=384) (m:=576) (z:=(-62311)) (w:=(-92202)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 3) 171905 1920 (-376120) := join (a:=171905) (n:=960) (m:=960) (z:=(-221607)) (w:=(-154513)) s42_47 s47_52
private theorem s52_53 : Sum (candidate 3) 173825 192 (-26622) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 3) 174017 192 (-13180) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 3) 173825 384 (-39802) := join (a:=173825) (n:=192) (m:=192) (z:=(-26622)) (w:=(-13180)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 3) 174209 192 (-7024) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 3) 174401 192 2014 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 3) 174593 192 6867 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 3) 174401 384 8881 := join (a:=174401) (n:=192) (m:=192) (z:=2014) (w:=6867) s55_56 s56_57
private theorem s54_57 : Sum (candidate 3) 174209 576 1857 := join (a:=174209) (n:=192) (m:=384) (z:=(-7024)) (w:=8881) s54_55 s55_57
private theorem s52_57 : Sum (candidate 3) 173825 960 (-37945) := join (a:=173825) (n:=384) (m:=576) (z:=(-39802)) (w:=1857) s52_54 s54_57
private theorem s57_58 : Sum (candidate 3) 174785 192 8912 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 3) 174977 192 4895 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 3) 175169 192 1261 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 3) 174977 384 6156 := join (a:=174977) (n:=192) (m:=192) (z:=4895) (w:=1261) s58_59 s59_60
private theorem s57_60 : Sum (candidate 3) 174785 576 15068 := join (a:=174785) (n:=192) (m:=384) (z:=8912) (w:=6156) s57_58 s58_60
private theorem s60_61 : Sum (candidate 3) 175361 192 1744 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 3) 175553 192 5596 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 3) 175745 192 9187 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 3) 175553 384 14783 := join (a:=175553) (n:=192) (m:=192) (z:=5596) (w:=9187) s61_62 s62_63
private theorem s60_63 : Sum (candidate 3) 175361 576 16527 := join (a:=175361) (n:=192) (m:=384) (z:=1744) (w:=14783) s60_61 s61_63
private theorem s57_63 : Sum (candidate 3) 174785 1152 31595 := join (a:=174785) (n:=576) (m:=576) (z:=15068) (w:=16527) s57_60 s60_63
private theorem s52_63 : Sum (candidate 3) 173825 2112 (-6350) := join (a:=173825) (n:=960) (m:=1152) (z:=(-37945)) (w:=31595) s52_57 s57_63
private theorem s42_63 : Sum (candidate 3) 171905 4032 (-382470) := join (a:=171905) (n:=1920) (m:=2112) (z:=(-376120)) (w:=(-6350)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 3) 175937 192 7118 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 3) 176129 192 12455 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 3) 175937 384 19573 := join (a:=175937) (n:=192) (m:=192) (z:=7118) (w:=12455) s63_64 s64_65
private theorem s65_66 : Sum (candidate 3) 176321 192 16620 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 3) 176513 192 14229 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 3) 176705 192 16279 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 3) 176513 384 30508 := join (a:=176513) (n:=192) (m:=192) (z:=14229) (w:=16279) s66_67 s67_68
private theorem s65_68 : Sum (candidate 3) 176321 576 47128 := join (a:=176321) (n:=192) (m:=384) (z:=16620) (w:=30508) s65_66 s66_68
private theorem s63_68 : Sum (candidate 3) 175937 960 66701 := join (a:=175937) (n:=384) (m:=576) (z:=19573) (w:=47128) s63_65 s65_68
private theorem s68_69 : Sum (candidate 3) 176897 192 18369 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 3) 177089 192 21274 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 3) 177281 192 21636 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 3) 177089 384 42910 := join (a:=177089) (n:=192) (m:=192) (z:=21274) (w:=21636) s69_70 s70_71
private theorem s68_71 : Sum (candidate 3) 176897 576 61279 := join (a:=176897) (n:=192) (m:=384) (z:=18369) (w:=42910) s68_69 s69_71
private theorem s71_72 : Sum (candidate 3) 177473 192 27693 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 3) 177665 192 34389 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 3) 177857 192 28605 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 3) 177665 384 62994 := join (a:=177665) (n:=192) (m:=192) (z:=34389) (w:=28605) s72_73 s73_74
private theorem s71_74 : Sum (candidate 3) 177473 576 90687 := join (a:=177473) (n:=192) (m:=384) (z:=27693) (w:=62994) s71_72 s72_74
private theorem s68_74 : Sum (candidate 3) 176897 1152 151966 := join (a:=176897) (n:=576) (m:=576) (z:=61279) (w:=90687) s68_71 s71_74
private theorem s63_74 : Sum (candidate 3) 175937 2112 218667 := join (a:=175937) (n:=960) (m:=1152) (z:=66701) (w:=151966) s63_68 s68_74
private theorem s74_75 : Sum (candidate 3) 178049 192 25482 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 3) 178241 192 24100 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 3) 178049 384 49582 := join (a:=178049) (n:=192) (m:=192) (z:=25482) (w:=24100) s74_75 s75_76
private theorem s76_77 : Sum (candidate 3) 178433 192 26337 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 3) 178625 192 33331 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 3) 178817 192 35702 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 3) 178625 384 69033 := join (a:=178625) (n:=192) (m:=192) (z:=33331) (w:=35702) s77_78 s78_79
private theorem s76_79 : Sum (candidate 3) 178433 576 95370 := join (a:=178433) (n:=192) (m:=384) (z:=26337) (w:=69033) s76_77 s77_79
private theorem s74_79 : Sum (candidate 3) 178049 960 144952 := join (a:=178049) (n:=384) (m:=576) (z:=49582) (w:=95370) s74_76 s76_79
private theorem s79_80 : Sum (candidate 3) 179009 192 34026 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 3) 179201 192 35949 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 3) 179393 192 45184 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 3) 179201 384 81133 := join (a:=179201) (n:=192) (m:=192) (z:=35949) (w:=45184) s80_81 s81_82
private theorem s79_82 : Sum (candidate 3) 179009 576 115159 := join (a:=179009) (n:=192) (m:=384) (z:=34026) (w:=81133) s79_80 s80_82
private theorem s82_83 : Sum (candidate 3) 179585 192 58081 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 3) 179777 192 69071 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 3) 179969 192 71114 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 3) 179777 384 140185 := join (a:=179777) (n:=192) (m:=192) (z:=69071) (w:=71114) s83_84 s84_85
private theorem s82_85 : Sum (candidate 3) 179585 576 198266 := join (a:=179585) (n:=192) (m:=384) (z:=58081) (w:=140185) s82_83 s83_85
private theorem s79_85 : Sum (candidate 3) 179009 1152 313425 := join (a:=179009) (n:=576) (m:=576) (z:=115159) (w:=198266) s79_82 s82_85
private theorem s74_85 : Sum (candidate 3) 178049 2112 458377 := join (a:=178049) (n:=960) (m:=1152) (z:=144952) (w:=313425) s74_79 s79_85
private theorem s63_85 : Sum (candidate 3) 175937 4224 677044 := join (a:=175937) (n:=2112) (m:=2112) (z:=218667) (w:=458377) s63_74 s74_85
private theorem s42_85 : Sum (candidate 3) 171905 8256 294574 := join (a:=171905) (n:=4032) (m:=4224) (z:=(-382470)) (w:=677044) s42_63 s63_85
private theorem s0_85 : Sum (candidate 3) 163841 16320 (-1875819) := join (a:=163841) (n:=8064) (m:=8256) (z:=(-2170393)) (w:=294574) s0_42 s42_85
private theorem s85_86 : Sum (candidate 3) 180161 192 64434 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 3) 180353 192 64104 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 3) 180161 384 128538 := join (a:=180161) (n:=192) (m:=192) (z:=64434) (w:=64104) s85_86 s86_87
private theorem s87_88 : Sum (candidate 3) 180545 192 67051 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 3) 180737 192 66602 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 3) 180929 192 66229 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 3) 180737 384 132831 := join (a:=180737) (n:=192) (m:=192) (z:=66602) (w:=66229) s88_89 s89_90
private theorem s87_90 : Sum (candidate 3) 180545 576 199882 := join (a:=180545) (n:=192) (m:=384) (z:=67051) (w:=132831) s87_88 s88_90
private theorem s85_90 : Sum (candidate 3) 180161 960 328420 := join (a:=180161) (n:=384) (m:=576) (z:=128538) (w:=199882) s85_87 s87_90
private theorem s90_91 : Sum (candidate 3) 181121 192 63847 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 3) 181313 192 59135 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 3) 181121 384 122982 := join (a:=181121) (n:=192) (m:=192) (z:=63847) (w:=59135) s90_91 s91_92
private theorem s92_93 : Sum (candidate 3) 181505 192 47150 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 3) 181697 192 50633 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 3) 181889 192 53185 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 3) 181697 384 103818 := join (a:=181697) (n:=192) (m:=192) (z:=50633) (w:=53185) s93_94 s94_95
private theorem s92_95 : Sum (candidate 3) 181505 576 150968 := join (a:=181505) (n:=192) (m:=384) (z:=47150) (w:=103818) s92_93 s93_95
private theorem s90_95 : Sum (candidate 3) 181121 960 273950 := join (a:=181121) (n:=384) (m:=576) (z:=122982) (w:=150968) s90_92 s92_95
private theorem s85_95 : Sum (candidate 3) 180161 1920 602370 := join (a:=180161) (n:=960) (m:=960) (z:=328420) (w:=273950) s85_90 s90_95
private theorem s95_96 : Sum (candidate 3) 182081 192 56825 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 3) 182273 192 56673 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 3) 182081 384 113498 := join (a:=182081) (n:=192) (m:=192) (z:=56825) (w:=56673) s95_96 s96_97
private theorem s97_98 : Sum (candidate 3) 182465 192 60794 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 3) 182657 192 69368 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 3) 182849 192 76998 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 3) 182657 384 146366 := join (a:=182657) (n:=192) (m:=192) (z:=69368) (w:=76998) s98_99 s99_100
private theorem s97_100 : Sum (candidate 3) 182465 576 207160 := join (a:=182465) (n:=192) (m:=384) (z:=60794) (w:=146366) s97_98 s98_100
private theorem s95_100 : Sum (candidate 3) 182081 960 320658 := join (a:=182081) (n:=384) (m:=576) (z:=113498) (w:=207160) s95_97 s97_100
private theorem s100_101 : Sum (candidate 3) 183041 192 78510 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 3) 183233 192 70718 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 3) 183425 192 67393 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 3) 183233 384 138111 := join (a:=183233) (n:=192) (m:=192) (z:=70718) (w:=67393) s101_102 s102_103
private theorem s100_103 : Sum (candidate 3) 183041 576 216621 := join (a:=183041) (n:=192) (m:=384) (z:=78510) (w:=138111) s100_101 s101_103
private theorem s103_104 : Sum (candidate 3) 183617 192 71930 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 3) 183809 192 71815 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 3) 184001 192 71185 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 3) 183809 384 143000 := join (a:=183809) (n:=192) (m:=192) (z:=71815) (w:=71185) s104_105 s105_106
private theorem s103_106 : Sum (candidate 3) 183617 576 214930 := join (a:=183617) (n:=192) (m:=384) (z:=71930) (w:=143000) s103_104 s104_106
private theorem s100_106 : Sum (candidate 3) 183041 1152 431551 := join (a:=183041) (n:=576) (m:=576) (z:=216621) (w:=214930) s100_103 s103_106
private theorem s95_106 : Sum (candidate 3) 182081 2112 752209 := join (a:=182081) (n:=960) (m:=1152) (z:=320658) (w:=431551) s95_100 s100_106
private theorem s85_106 : Sum (candidate 3) 180161 4032 1354579 := join (a:=180161) (n:=1920) (m:=2112) (z:=602370) (w:=752209) s85_95 s95_106
private theorem s106_107 : Sum (candidate 3) 184193 192 72865 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 3) 184385 192 72071 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 3) 184193 384 144936 := join (a:=184193) (n:=192) (m:=192) (z:=72865) (w:=72071) s106_107 s107_108
private theorem s108_109 : Sum (candidate 3) 184577 192 78605 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 3) 184769 192 81470 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 3) 184961 192 80311 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 3) 184769 384 161781 := join (a:=184769) (n:=192) (m:=192) (z:=81470) (w:=80311) s109_110 s110_111
private theorem s108_111 : Sum (candidate 3) 184577 576 240386 := join (a:=184577) (n:=192) (m:=384) (z:=78605) (w:=161781) s108_109 s109_111
private theorem s106_111 : Sum (candidate 3) 184193 960 385322 := join (a:=184193) (n:=384) (m:=576) (z:=144936) (w:=240386) s106_108 s108_111
private theorem s111_112 : Sum (candidate 3) 185153 192 83385 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 3) 185345 192 97781 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 3) 185537 192 99219 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 3) 185345 384 197000 := join (a:=185345) (n:=192) (m:=192) (z:=97781) (w:=99219) s112_113 s113_114
private theorem s111_114 : Sum (candidate 3) 185153 576 280385 := join (a:=185153) (n:=192) (m:=384) (z:=83385) (w:=197000) s111_112 s112_114
private theorem s114_115 : Sum (candidate 3) 185729 192 101518 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 3) 185921 192 99163 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 3) 186113 192 99119 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 3) 185921 384 198282 := join (a:=185921) (n:=192) (m:=192) (z:=99163) (w:=99119) s115_116 s116_117
private theorem s114_117 : Sum (candidate 3) 185729 576 299800 := join (a:=185729) (n:=192) (m:=384) (z:=101518) (w:=198282) s114_115 s115_117
private theorem s111_117 : Sum (candidate 3) 185153 1152 580185 := join (a:=185153) (n:=576) (m:=576) (z:=280385) (w:=299800) s111_114 s114_117
private theorem s106_117 : Sum (candidate 3) 184193 2112 965507 := join (a:=184193) (n:=960) (m:=1152) (z:=385322) (w:=580185) s106_111 s111_117
private theorem s117_118 : Sum (candidate 3) 186305 192 93021 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 3) 186497 192 94627 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 3) 186305 384 187648 := join (a:=186305) (n:=192) (m:=192) (z:=93021) (w:=94627) s117_118 s118_119
private theorem s119_120 : Sum (candidate 3) 186689 192 85432 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 3) 186881 192 80322 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 3) 187073 192 85713 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 3) 186881 384 166035 := join (a:=186881) (n:=192) (m:=192) (z:=80322) (w:=85713) s120_121 s121_122
private theorem s119_122 : Sum (candidate 3) 186689 576 251467 := join (a:=186689) (n:=192) (m:=384) (z:=85432) (w:=166035) s119_120 s120_122
private theorem s117_122 : Sum (candidate 3) 186305 960 439115 := join (a:=186305) (n:=384) (m:=576) (z:=187648) (w:=251467) s117_119 s119_122
private theorem s122_123 : Sum (candidate 3) 187265 192 88998 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 3) 187457 192 88114 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 3) 187649 192 85822 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 3) 187457 384 173936 := join (a:=187457) (n:=192) (m:=192) (z:=88114) (w:=85822) s123_124 s124_125
private theorem s122_125 : Sum (candidate 3) 187265 576 262934 := join (a:=187265) (n:=192) (m:=384) (z:=88998) (w:=173936) s122_123 s123_125
private theorem s125_126 : Sum (candidate 3) 187841 192 89011 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 3) 188033 192 87882 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 3) 188225 192 84927 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 3) 188033 384 172809 := join (a:=188033) (n:=192) (m:=192) (z:=87882) (w:=84927) s126_127 s127_128
private theorem s125_128 : Sum (candidate 3) 187841 576 261820 := join (a:=187841) (n:=192) (m:=384) (z:=89011) (w:=172809) s125_126 s126_128
private theorem s122_128 : Sum (candidate 3) 187265 1152 524754 := join (a:=187265) (n:=576) (m:=576) (z:=262934) (w:=261820) s122_125 s125_128
private theorem s117_128 : Sum (candidate 3) 186305 2112 963869 := join (a:=186305) (n:=960) (m:=1152) (z:=439115) (w:=524754) s117_122 s122_128
private theorem s106_128 : Sum (candidate 3) 184193 4224 1929376 := join (a:=184193) (n:=2112) (m:=2112) (z:=965507) (w:=963869) s106_117 s117_128
private theorem s85_128 : Sum (candidate 3) 180161 8256 3283955 := join (a:=180161) (n:=4032) (m:=4224) (z:=1354579) (w:=1929376) s85_106 s106_128
private theorem s128_129 : Sum (candidate 3) 188417 192 84976 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 3) 188609 192 81642 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 3) 188417 384 166618 := join (a:=188417) (n:=192) (m:=192) (z:=84976) (w:=81642) s128_129 s129_130
private theorem s130_131 : Sum (candidate 3) 188801 192 84950 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 3) 188993 192 89018 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 3) 189185 192 78951 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 3) 188993 384 167969 := join (a:=188993) (n:=192) (m:=192) (z:=89018) (w:=78951) s131_132 s132_133
private theorem s130_133 : Sum (candidate 3) 188801 576 252919 := join (a:=188801) (n:=192) (m:=384) (z:=84950) (w:=167969) s130_131 s131_133
private theorem s128_133 : Sum (candidate 3) 188417 960 419537 := join (a:=188417) (n:=384) (m:=576) (z:=166618) (w:=252919) s128_130 s130_133
private theorem s133_134 : Sum (candidate 3) 189377 192 65222 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 3) 189569 192 57448 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 3) 189377 384 122670 := join (a:=189377) (n:=192) (m:=192) (z:=65222) (w:=57448) s133_134 s134_135
private theorem s135_136 : Sum (candidate 3) 189761 192 53832 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 3) 189953 192 52157 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 3) 190145 192 56443 := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 3) 189953 384 108600 := join (a:=189953) (n:=192) (m:=192) (z:=52157) (w:=56443) s136_137 s137_138
private theorem s135_138 : Sum (candidate 3) 189761 576 162432 := join (a:=189761) (n:=192) (m:=384) (z:=53832) (w:=108600) s135_136 s136_138
private theorem s133_138 : Sum (candidate 3) 189377 960 285102 := join (a:=189377) (n:=384) (m:=576) (z:=122670) (w:=162432) s133_135 s135_138
private theorem s128_138 : Sum (candidate 3) 188417 1920 704639 := join (a:=188417) (n:=960) (m:=960) (z:=419537) (w:=285102) s128_133 s133_138
private theorem s138_139 : Sum (candidate 3) 190337 192 52718 := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 3) 190529 192 53626 := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 3) 190337 384 106344 := join (a:=190337) (n:=192) (m:=192) (z:=52718) (w:=53626) s138_139 s139_140
private theorem s140_141 : Sum (candidate 3) 190721 192 62116 := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 3) 190913 192 70627 := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 3) 191105 192 62779 := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 3) 190913 384 133406 := join (a:=190913) (n:=192) (m:=192) (z:=70627) (w:=62779) s141_142 s142_143
private theorem s140_143 : Sum (candidate 3) 190721 576 195522 := join (a:=190721) (n:=192) (m:=384) (z:=62116) (w:=133406) s140_141 s141_143
private theorem s138_143 : Sum (candidate 3) 190337 960 301866 := join (a:=190337) (n:=384) (m:=576) (z:=106344) (w:=195522) s138_140 s140_143
private theorem s143_144 : Sum (candidate 3) 191297 192 61298 := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 3) 191489 192 65702 := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 3) 191681 192 68738 := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 3) 191489 384 134440 := join (a:=191489) (n:=192) (m:=192) (z:=65702) (w:=68738) s144_145 s145_146
private theorem s143_146 : Sum (candidate 3) 191297 576 195738 := join (a:=191297) (n:=192) (m:=384) (z:=61298) (w:=134440) s143_144 s144_146
private theorem s146_147 : Sum (candidate 3) 191873 192 64777 := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 3) 192065 192 59322 := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 3) 192257 192 57768 := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 3) 192065 384 117090 := join (a:=192065) (n:=192) (m:=192) (z:=59322) (w:=57768) s147_148 s148_149
private theorem s146_149 : Sum (candidate 3) 191873 576 181867 := join (a:=191873) (n:=192) (m:=384) (z:=64777) (w:=117090) s146_147 s147_149
private theorem s143_149 : Sum (candidate 3) 191297 1152 377605 := join (a:=191297) (n:=576) (m:=576) (z:=195738) (w:=181867) s143_146 s146_149
private theorem s138_149 : Sum (candidate 3) 190337 2112 679471 := join (a:=190337) (n:=960) (m:=1152) (z:=301866) (w:=377605) s138_143 s143_149
private theorem s128_149 : Sum (candidate 3) 188417 4032 1384110 := join (a:=188417) (n:=1920) (m:=2112) (z:=704639) (w:=679471) s128_138 s138_149
private theorem s149_150 : Sum (candidate 3) 192449 192 50408 := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 3) 192641 192 46480 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 3) 192449 384 96888 := join (a:=192449) (n:=192) (m:=192) (z:=50408) (w:=46480) s149_150 s150_151
private theorem s151_152 : Sum (candidate 3) 192833 192 40672 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 3) 193025 192 41810 := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 3) 193217 192 33453 := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 3) 193025 384 75263 := join (a:=193025) (n:=192) (m:=192) (z:=41810) (w:=33453) s152_153 s153_154
private theorem s151_154 : Sum (candidate 3) 192833 576 115935 := join (a:=192833) (n:=192) (m:=384) (z:=40672) (w:=75263) s151_152 s152_154
private theorem s149_154 : Sum (candidate 3) 192449 960 212823 := join (a:=192449) (n:=384) (m:=576) (z:=96888) (w:=115935) s149_151 s151_154
private theorem s154_155 : Sum (candidate 3) 193409 192 30616 := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 3) 193601 192 26395 := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 3) 193793 192 26261 := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 3) 193601 384 52656 := join (a:=193601) (n:=192) (m:=192) (z:=26395) (w:=26261) s155_156 s156_157
private theorem s154_157 : Sum (candidate 3) 193409 576 83272 := join (a:=193409) (n:=192) (m:=384) (z:=30616) (w:=52656) s154_155 s155_157
private theorem s157_158 : Sum (candidate 3) 193985 192 19370 := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 3) 194177 192 20323 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 3) 194369 192 26325 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 3) 194177 384 46648 := join (a:=194177) (n:=192) (m:=192) (z:=20323) (w:=26325) s158_159 s159_160
private theorem s157_160 : Sum (candidate 3) 193985 576 66018 := join (a:=193985) (n:=192) (m:=384) (z:=19370) (w:=46648) s157_158 s158_160
private theorem s154_160 : Sum (candidate 3) 193409 1152 149290 := join (a:=193409) (n:=576) (m:=576) (z:=83272) (w:=66018) s154_157 s157_160
private theorem s149_160 : Sum (candidate 3) 192449 2112 362113 := join (a:=192449) (n:=960) (m:=1152) (z:=212823) (w:=149290) s149_154 s154_160
private theorem s160_161 : Sum (candidate 3) 194561 192 18472 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 3) 194753 192 8106 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 3) 194561 384 26578 := join (a:=194561) (n:=192) (m:=192) (z:=18472) (w:=8106) s160_161 s161_162
private theorem s162_163 : Sum (candidate 3) 194945 192 7856 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 3) 195137 192 10313 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 3) 195329 192 18193 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 3) 195137 384 28506 := join (a:=195137) (n:=192) (m:=192) (z:=10313) (w:=18193) s163_164 s164_165
private theorem s162_165 : Sum (candidate 3) 194945 576 36362 := join (a:=194945) (n:=192) (m:=384) (z:=7856) (w:=28506) s162_163 s163_165
private theorem s160_165 : Sum (candidate 3) 194561 960 62940 := join (a:=194561) (n:=384) (m:=576) (z:=26578) (w:=36362) s160_162 s162_165
private theorem s165_166 : Sum (candidate 3) 195521 192 16981 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 3) 195713 192 10257 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 3) 195905 192 19858 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 3) 195713 384 30115 := join (a:=195713) (n:=192) (m:=192) (z:=10257) (w:=19858) s166_167 s167_168
private theorem s165_168 : Sum (candidate 3) 195521 576 47096 := join (a:=195521) (n:=192) (m:=384) (z:=16981) (w:=30115) s165_166 s166_168
private theorem s168_169 : Sum (candidate 3) 196097 192 25772 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 3) 196289 192 34998 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 3) 196481 128 24038 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 3) 196289 320 59036 := join (a:=196289) (n:=192) (m:=128) (z:=34998) (w:=24038) s169_170 s170_171
private theorem s168_171 : Sum (candidate 3) 196097 512 84808 := join (a:=196097) (n:=192) (m:=320) (z:=25772) (w:=59036) s168_169 s169_171
private theorem s165_171 : Sum (candidate 3) 195521 1088 131904 := join (a:=195521) (n:=576) (m:=512) (z:=47096) (w:=84808) s165_168 s168_171
private theorem s160_171 : Sum (candidate 3) 194561 2048 194844 := join (a:=194561) (n:=960) (m:=1088) (z:=62940) (w:=131904) s160_165 s165_171
private theorem s149_171 : Sum (candidate 3) 192449 4160 556957 := join (a:=192449) (n:=2112) (m:=2048) (z:=362113) (w:=194844) s149_160 s160_171
private theorem s128_171 : Sum (candidate 3) 188417 8192 1941067 := join (a:=188417) (n:=4032) (m:=4160) (z:=1384110) (w:=556957) s128_149 s149_171
private theorem s85_171 : Sum (candidate 3) 180161 16448 5225022 := join (a:=180161) (n:=8256) (m:=8192) (z:=3283955) (w:=1941067) s85_128 s128_171
private theorem s0_171 : Sum (candidate 3) 163841 32768 3349203 := join (a:=163841) (n:=16320) (m:=16448) (z:=(-1875819)) (w:=5225022) s0_85 s85_171
public theorem bound : Sum (candidate 3) 163841 32768 3349203 := s0_171
end ButheNumeric.Rect.RectHead3Part05
