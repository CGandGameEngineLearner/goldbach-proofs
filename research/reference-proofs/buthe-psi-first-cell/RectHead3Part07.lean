module
public import RectOps
namespace ButheNumeric.Rect.RectHead3Part07
private theorem s0_1 : Sum (candidate 3) 229377 192 (-4120) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 3) 229569 192 (-3886) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 3) 229377 384 (-8006) := join (a:=229377) (n:=192) (m:=192) (z:=(-4120)) (w:=(-3886)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 3) 229761 192 (-970) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 3) 229953 192 (-3720) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 3) 230145 192 (-8340) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 3) 229953 384 (-12060) := join (a:=229953) (n:=192) (m:=192) (z:=(-3720)) (w:=(-8340)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 3) 229761 576 (-13030) := join (a:=229761) (n:=192) (m:=384) (z:=(-970)) (w:=(-12060)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 3) 229377 960 (-21036) := join (a:=229377) (n:=384) (m:=576) (z:=(-8006)) (w:=(-13030)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 3) 230337 192 (-9680) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 3) 230529 192 (-12924) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 3) 230337 384 (-22604) := join (a:=230337) (n:=192) (m:=192) (z:=(-9680)) (w:=(-12924)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 3) 230721 192 (-13053) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 3) 230913 192 (-10086) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 3) 231105 192 (-17484) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 3) 230913 384 (-27570) := join (a:=230913) (n:=192) (m:=192) (z:=(-10086)) (w:=(-17484)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 3) 230721 576 (-40623) := join (a:=230721) (n:=192) (m:=384) (z:=(-13053)) (w:=(-27570)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 3) 230337 960 (-63227) := join (a:=230337) (n:=384) (m:=576) (z:=(-22604)) (w:=(-40623)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 3) 229377 1920 (-84263) := join (a:=229377) (n:=960) (m:=960) (z:=(-21036)) (w:=(-63227)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 3) 231297 192 (-19112) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 3) 231489 192 (-18110) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 3) 231297 384 (-37222) := join (a:=231297) (n:=192) (m:=192) (z:=(-19112)) (w:=(-18110)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 3) 231681 192 (-13275) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 3) 231873 192 (-12725) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 3) 232065 192 (-10973) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 3) 231873 384 (-23698) := join (a:=231873) (n:=192) (m:=192) (z:=(-12725)) (w:=(-10973)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 3) 231681 576 (-36973) := join (a:=231681) (n:=192) (m:=384) (z:=(-13275)) (w:=(-23698)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 3) 231297 960 (-74195) := join (a:=231297) (n:=384) (m:=576) (z:=(-37222)) (w:=(-36973)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 3) 232257 192 (-7009) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 3) 232449 192 (-9616) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 3) 232641 192 (-5413) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 3) 232449 384 (-15029) := join (a:=232449) (n:=192) (m:=192) (z:=(-9616)) (w:=(-5413)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 3) 232257 576 (-22038) := join (a:=232257) (n:=192) (m:=384) (z:=(-7009)) (w:=(-15029)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 3) 232833 192 3089 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 3) 233025 192 3121 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 3) 233217 192 8913 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 3) 233025 384 12034 := join (a:=233025) (n:=192) (m:=192) (z:=3121) (w:=8913) s19_20 s20_21
private theorem s18_21 : Sum (candidate 3) 232833 576 15123 := join (a:=232833) (n:=192) (m:=384) (z:=3089) (w:=12034) s18_19 s19_21
private theorem s15_21 : Sum (candidate 3) 232257 1152 (-6915) := join (a:=232257) (n:=576) (m:=576) (z:=(-22038)) (w:=15123) s15_18 s18_21
private theorem s10_21 : Sum (candidate 3) 231297 2112 (-81110) := join (a:=231297) (n:=960) (m:=1152) (z:=(-74195)) (w:=(-6915)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 3) 229377 4032 (-165373) := join (a:=229377) (n:=1920) (m:=2112) (z:=(-84263)) (w:=(-81110)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 3) 233409 192 9531 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 3) 233601 192 10376 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 3) 233409 384 19907 := join (a:=233409) (n:=192) (m:=192) (z:=9531) (w:=10376) s21_22 s22_23
private theorem s23_24 : Sum (candidate 3) 233793 192 10415 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 3) 233985 192 12172 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 3) 234177 192 10484 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 3) 233985 384 22656 := join (a:=233985) (n:=192) (m:=192) (z:=12172) (w:=10484) s24_25 s25_26
private theorem s23_26 : Sum (candidate 3) 233793 576 33071 := join (a:=233793) (n:=192) (m:=384) (z:=10415) (w:=22656) s23_24 s24_26
private theorem s21_26 : Sum (candidate 3) 233409 960 52978 := join (a:=233409) (n:=384) (m:=576) (z:=19907) (w:=33071) s21_23 s23_26
private theorem s26_27 : Sum (candidate 3) 234369 192 3912 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 3) 234561 192 (-402) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 3) 234369 384 3510 := join (a:=234369) (n:=192) (m:=192) (z:=3912) (w:=(-402)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 3) 234753 192 (-2704) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 3) 234945 192 (-8079) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 3) 235137 192 (-4725) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 3) 234945 384 (-12804) := join (a:=234945) (n:=192) (m:=192) (z:=(-8079)) (w:=(-4725)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 3) 234753 576 (-15508) := join (a:=234753) (n:=192) (m:=384) (z:=(-2704)) (w:=(-12804)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 3) 234369 960 (-11998) := join (a:=234369) (n:=384) (m:=576) (z:=3510) (w:=(-15508)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 3) 233409 1920 40980 := join (a:=233409) (n:=960) (m:=960) (z:=52978) (w:=(-11998)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 3) 235329 192 (-3089) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 3) 235521 192 (-12113) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 3) 235329 384 (-15202) := join (a:=235329) (n:=192) (m:=192) (z:=(-3089)) (w:=(-12113)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 3) 235713 192 (-21299) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 3) 235905 192 (-22170) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 3) 236097 192 (-23400) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 3) 235905 384 (-45570) := join (a:=235905) (n:=192) (m:=192) (z:=(-22170)) (w:=(-23400)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 3) 235713 576 (-66869) := join (a:=235713) (n:=192) (m:=384) (z:=(-21299)) (w:=(-45570)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 3) 235329 960 (-82071) := join (a:=235329) (n:=384) (m:=576) (z:=(-15202)) (w:=(-66869)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 3) 236289 192 (-27963) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 3) 236481 192 (-29592) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 3) 236673 192 (-33823) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 3) 236481 384 (-63415) := join (a:=236481) (n:=192) (m:=192) (z:=(-29592)) (w:=(-33823)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 3) 236289 576 (-91378) := join (a:=236289) (n:=192) (m:=384) (z:=(-27963)) (w:=(-63415)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 3) 236865 192 (-30367) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 3) 237057 192 (-35966) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 3) 237249 192 (-36950) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 3) 237057 384 (-72916) := join (a:=237057) (n:=192) (m:=192) (z:=(-35966)) (w:=(-36950)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 3) 236865 576 (-103283) := join (a:=236865) (n:=192) (m:=384) (z:=(-30367)) (w:=(-72916)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 3) 236289 1152 (-194661) := join (a:=236289) (n:=576) (m:=576) (z:=(-91378)) (w:=(-103283)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 3) 235329 2112 (-276732) := join (a:=235329) (n:=960) (m:=1152) (z:=(-82071)) (w:=(-194661)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 3) 233409 4032 (-235752) := join (a:=233409) (n:=1920) (m:=2112) (z:=40980) (w:=(-276732)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 3) 229377 8064 (-401125) := join (a:=229377) (n:=4032) (m:=4032) (z:=(-165373)) (w:=(-235752)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 3) 237441 192 (-33302) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 3) 237633 192 (-41024) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 3) 237441 384 (-74326) := join (a:=237441) (n:=192) (m:=192) (z:=(-33302)) (w:=(-41024)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 3) 237825 192 (-41560) := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 3) 238017 192 (-44742) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 3) 238209 192 (-37426) := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 3) 238017 384 (-82168) := join (a:=238017) (n:=192) (m:=192) (z:=(-44742)) (w:=(-37426)) s45_46 s46_47
private theorem s44_47 : Sum (candidate 3) 237825 576 (-123728) := join (a:=237825) (n:=192) (m:=384) (z:=(-41560)) (w:=(-82168)) s44_45 s45_47
private theorem s42_47 : Sum (candidate 3) 237441 960 (-198054) := join (a:=237441) (n:=384) (m:=576) (z:=(-74326)) (w:=(-123728)) s42_44 s44_47
private theorem s47_48 : Sum (candidate 3) 238401 192 (-32301) := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 3) 238593 192 (-22517) := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 3) 238401 384 (-54818) := join (a:=238401) (n:=192) (m:=192) (z:=(-32301)) (w:=(-22517)) s47_48 s48_49
private theorem s49_50 : Sum (candidate 3) 238785 192 (-16261) := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 3) 238977 192 (-17917) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 3) 239169 192 (-16951) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 3) 238977 384 (-34868) := join (a:=238977) (n:=192) (m:=192) (z:=(-17917)) (w:=(-16951)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 3) 238785 576 (-51129) := join (a:=238785) (n:=192) (m:=384) (z:=(-16261)) (w:=(-34868)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 3) 238401 960 (-105947) := join (a:=238401) (n:=384) (m:=576) (z:=(-54818)) (w:=(-51129)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 3) 237441 1920 (-304001) := join (a:=237441) (n:=960) (m:=960) (z:=(-198054)) (w:=(-105947)) s42_47 s47_52
private theorem s52_53 : Sum (candidate 3) 239361 192 (-16940) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 3) 239553 192 (-19857) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 3) 239361 384 (-36797) := join (a:=239361) (n:=192) (m:=192) (z:=(-16940)) (w:=(-19857)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 3) 239745 192 (-24026) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 3) 239937 192 (-20735) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 3) 240129 192 (-21537) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 3) 239937 384 (-42272) := join (a:=239937) (n:=192) (m:=192) (z:=(-20735)) (w:=(-21537)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 3) 239745 576 (-66298) := join (a:=239745) (n:=192) (m:=384) (z:=(-24026)) (w:=(-42272)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 3) 239361 960 (-103095) := join (a:=239361) (n:=384) (m:=576) (z:=(-36797)) (w:=(-66298)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 3) 240321 192 (-24770) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 3) 240513 192 (-18867) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 3) 240705 192 (-13415) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 3) 240513 384 (-32282) := join (a:=240513) (n:=192) (m:=192) (z:=(-18867)) (w:=(-13415)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 3) 240321 576 (-57052) := join (a:=240321) (n:=192) (m:=384) (z:=(-24770)) (w:=(-32282)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 3) 240897 192 (-18822) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 3) 241089 192 (-26548) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 3) 241281 192 (-21874) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 3) 241089 384 (-48422) := join (a:=241089) (n:=192) (m:=192) (z:=(-26548)) (w:=(-21874)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 3) 240897 576 (-67244) := join (a:=240897) (n:=192) (m:=384) (z:=(-18822)) (w:=(-48422)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 3) 240321 1152 (-124296) := join (a:=240321) (n:=576) (m:=576) (z:=(-57052)) (w:=(-67244)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 3) 239361 2112 (-227391) := join (a:=239361) (n:=960) (m:=1152) (z:=(-103095)) (w:=(-124296)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 3) 237441 4032 (-531392) := join (a:=237441) (n:=1920) (m:=2112) (z:=(-304001)) (w:=(-227391)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 3) 241473 192 (-19768) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 3) 241665 192 (-14481) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 3) 241473 384 (-34249) := join (a:=241473) (n:=192) (m:=192) (z:=(-19768)) (w:=(-14481)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 3) 241857 192 (-6673) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 3) 242049 192 (-4999) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 3) 242241 192 (-8666) := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 3) 242049 384 (-13665) := join (a:=242049) (n:=192) (m:=192) (z:=(-4999)) (w:=(-8666)) s66_67 s67_68
private theorem s65_68 : Sum (candidate 3) 241857 576 (-20338) := join (a:=241857) (n:=192) (m:=384) (z:=(-6673)) (w:=(-13665)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 3) 241473 960 (-54587) := join (a:=241473) (n:=384) (m:=576) (z:=(-34249)) (w:=(-20338)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 3) 242433 192 (-8792) := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 3) 242625 192 (-3353) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 3) 242817 192 (-2177) := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 3) 242625 384 (-5530) := join (a:=242625) (n:=192) (m:=192) (z:=(-3353)) (w:=(-2177)) s69_70 s70_71
private theorem s68_71 : Sum (candidate 3) 242433 576 (-14322) := join (a:=242433) (n:=192) (m:=384) (z:=(-8792)) (w:=(-5530)) s68_69 s69_71
private theorem s71_72 : Sum (candidate 3) 243009 192 (-4485) := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 3) 243201 192 (-3229) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 3) 243393 192 (-2943) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 3) 243201 384 (-6172) := join (a:=243201) (n:=192) (m:=192) (z:=(-3229)) (w:=(-2943)) s72_73 s73_74
private theorem s71_74 : Sum (candidate 3) 243009 576 (-10657) := join (a:=243009) (n:=192) (m:=384) (z:=(-4485)) (w:=(-6172)) s71_72 s72_74
private theorem s68_74 : Sum (candidate 3) 242433 1152 (-24979) := join (a:=242433) (n:=576) (m:=576) (z:=(-14322)) (w:=(-10657)) s68_71 s71_74
private theorem s63_74 : Sum (candidate 3) 241473 2112 (-79566) := join (a:=241473) (n:=960) (m:=1152) (z:=(-54587)) (w:=(-24979)) s63_68 s68_74
private theorem s74_75 : Sum (candidate 3) 243585 192 3053 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 3) 243777 192 3846 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 3) 243585 384 6899 := join (a:=243585) (n:=192) (m:=192) (z:=3053) (w:=3846) s74_75 s75_76
private theorem s76_77 : Sum (candidate 3) 243969 192 2046 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 3) 244161 192 1006 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 3) 244353 192 233 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 3) 244161 384 1239 := join (a:=244161) (n:=192) (m:=192) (z:=1006) (w:=233) s77_78 s78_79
private theorem s76_79 : Sum (candidate 3) 243969 576 3285 := join (a:=243969) (n:=192) (m:=384) (z:=2046) (w:=1239) s76_77 s77_79
private theorem s74_79 : Sum (candidate 3) 243585 960 10184 := join (a:=243585) (n:=384) (m:=576) (z:=6899) (w:=3285) s74_76 s76_79
private theorem s79_80 : Sum (candidate 3) 244545 192 1745 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 3) 244737 192 96 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 3) 244929 192 908 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 3) 244737 384 1004 := join (a:=244737) (n:=192) (m:=192) (z:=96) (w:=908) s80_81 s81_82
private theorem s79_82 : Sum (candidate 3) 244545 576 2749 := join (a:=244545) (n:=192) (m:=384) (z:=1745) (w:=1004) s79_80 s80_82
private theorem s82_83 : Sum (candidate 3) 245121 192 313 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 3) 245313 192 (-137) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 3) 245505 192 (-5691) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 3) 245313 384 (-5828) := join (a:=245313) (n:=192) (m:=192) (z:=(-137)) (w:=(-5691)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 3) 245121 576 (-5515) := join (a:=245121) (n:=192) (m:=384) (z:=313) (w:=(-5828)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 3) 244545 1152 (-2766) := join (a:=244545) (n:=576) (m:=576) (z:=2749) (w:=(-5515)) s79_82 s82_85
private theorem s74_85 : Sum (candidate 3) 243585 2112 7418 := join (a:=243585) (n:=960) (m:=1152) (z:=10184) (w:=(-2766)) s74_79 s79_85
private theorem s63_85 : Sum (candidate 3) 241473 4224 (-72148) := join (a:=241473) (n:=2112) (m:=2112) (z:=(-79566)) (w:=7418) s63_74 s74_85
private theorem s42_85 : Sum (candidate 3) 237441 8256 (-603540) := join (a:=237441) (n:=4032) (m:=4224) (z:=(-531392)) (w:=(-72148)) s42_63 s63_85
private theorem s0_85 : Sum (candidate 3) 229377 16320 (-1004665) := join (a:=229377) (n:=8064) (m:=8256) (z:=(-401125)) (w:=(-603540)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 3) 245697 192 (-6088) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 3) 245889 192 (-431) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 3) 245697 384 (-6519) := join (a:=245697) (n:=192) (m:=192) (z:=(-6088)) (w:=(-431)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 3) 246081 192 (-862) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 3) 246273 192 (-597) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 3) 246465 192 (-4654) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 3) 246273 384 (-5251) := join (a:=246273) (n:=192) (m:=192) (z:=(-597)) (w:=(-4654)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 3) 246081 576 (-6113) := join (a:=246081) (n:=192) (m:=384) (z:=(-862)) (w:=(-5251)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 3) 245697 960 (-12632) := join (a:=245697) (n:=384) (m:=576) (z:=(-6519)) (w:=(-6113)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 3) 246657 192 (-5649) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 3) 246849 192 (-9144) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 3) 246657 384 (-14793) := join (a:=246657) (n:=192) (m:=192) (z:=(-5649)) (w:=(-9144)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 3) 247041 192 (-12586) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 3) 247233 192 (-15242) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 3) 247425 192 (-16993) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 3) 247233 384 (-32235) := join (a:=247233) (n:=192) (m:=192) (z:=(-15242)) (w:=(-16993)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 3) 247041 576 (-44821) := join (a:=247041) (n:=192) (m:=384) (z:=(-12586)) (w:=(-32235)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 3) 246657 960 (-59614) := join (a:=246657) (n:=384) (m:=576) (z:=(-14793)) (w:=(-44821)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 3) 245697 1920 (-72246) := join (a:=245697) (n:=960) (m:=960) (z:=(-12632)) (w:=(-59614)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 3) 247617 192 (-20862) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 3) 247809 192 (-19097) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 3) 247617 384 (-39959) := join (a:=247617) (n:=192) (m:=192) (z:=(-20862)) (w:=(-19097)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 3) 248001 192 (-25075) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 3) 248193 192 (-19238) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 3) 248385 192 (-16190) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 3) 248193 384 (-35428) := join (a:=248193) (n:=192) (m:=192) (z:=(-19238)) (w:=(-16190)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 3) 248001 576 (-60503) := join (a:=248001) (n:=192) (m:=384) (z:=(-25075)) (w:=(-35428)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 3) 247617 960 (-100462) := join (a:=247617) (n:=384) (m:=576) (z:=(-39959)) (w:=(-60503)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 3) 248577 192 (-15016) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 3) 248769 192 (-5464) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 3) 248961 192 (-5644) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 3) 248769 384 (-11108) := join (a:=248769) (n:=192) (m:=192) (z:=(-5464)) (w:=(-5644)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 3) 248577 576 (-26124) := join (a:=248577) (n:=192) (m:=384) (z:=(-15016)) (w:=(-11108)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 3) 249153 192 (-8547) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 3) 249345 192 (-3696) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 3) 249537 192 (-2087) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 3) 249345 384 (-5783) := join (a:=249345) (n:=192) (m:=192) (z:=(-3696)) (w:=(-2087)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 3) 249153 576 (-14330) := join (a:=249153) (n:=192) (m:=384) (z:=(-8547)) (w:=(-5783)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 3) 248577 1152 (-40454) := join (a:=248577) (n:=576) (m:=576) (z:=(-26124)) (w:=(-14330)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 3) 247617 2112 (-140916) := join (a:=247617) (n:=960) (m:=1152) (z:=(-100462)) (w:=(-40454)) s95_100 s100_106
private theorem s85_106 : Sum (candidate 3) 245697 4032 (-213162) := join (a:=245697) (n:=1920) (m:=2112) (z:=(-72246)) (w:=(-140916)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 3) 249729 192 (-7717) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 3) 249921 192 (-5521) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 3) 249729 384 (-13238) := join (a:=249729) (n:=192) (m:=192) (z:=(-7717)) (w:=(-5521)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 3) 250113 192 335 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 3) 250305 192 1231 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 3) 250497 192 (-6216) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 3) 250305 384 (-4985) := join (a:=250305) (n:=192) (m:=192) (z:=1231) (w:=(-6216)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 3) 250113 576 (-4650) := join (a:=250113) (n:=192) (m:=384) (z:=335) (w:=(-4985)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 3) 249729 960 (-17888) := join (a:=249729) (n:=384) (m:=576) (z:=(-13238)) (w:=(-4650)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 3) 250689 192 (-12531) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 3) 250881 192 (-15830) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 3) 251073 192 (-22368) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 3) 250881 384 (-38198) := join (a:=250881) (n:=192) (m:=192) (z:=(-15830)) (w:=(-22368)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 3) 250689 576 (-50729) := join (a:=250689) (n:=192) (m:=384) (z:=(-12531)) (w:=(-38198)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 3) 251265 192 (-27201) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 3) 251457 192 (-25505) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 3) 251649 192 (-28868) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 3) 251457 384 (-54373) := join (a:=251457) (n:=192) (m:=192) (z:=(-25505)) (w:=(-28868)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 3) 251265 576 (-81574) := join (a:=251265) (n:=192) (m:=384) (z:=(-27201)) (w:=(-54373)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 3) 250689 1152 (-132303) := join (a:=250689) (n:=576) (m:=576) (z:=(-50729)) (w:=(-81574)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 3) 249729 2112 (-150191) := join (a:=249729) (n:=960) (m:=1152) (z:=(-17888)) (w:=(-132303)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 3) 251841 192 (-24362) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 3) 252033 192 (-18184) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 3) 251841 384 (-42546) := join (a:=251841) (n:=192) (m:=192) (z:=(-24362)) (w:=(-18184)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 3) 252225 192 (-13795) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 3) 252417 192 (-19913) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 3) 252609 192 (-24161) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 3) 252417 384 (-44074) := join (a:=252417) (n:=192) (m:=192) (z:=(-19913)) (w:=(-24161)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 3) 252225 576 (-57869) := join (a:=252225) (n:=192) (m:=384) (z:=(-13795)) (w:=(-44074)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 3) 251841 960 (-100415) := join (a:=251841) (n:=384) (m:=576) (z:=(-42546)) (w:=(-57869)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 3) 252801 192 (-28217) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 3) 252993 192 (-26723) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 3) 253185 192 (-22968) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 3) 252993 384 (-49691) := join (a:=252993) (n:=192) (m:=192) (z:=(-26723)) (w:=(-22968)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 3) 252801 576 (-77908) := join (a:=252801) (n:=192) (m:=384) (z:=(-28217)) (w:=(-49691)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 3) 253377 192 (-21386) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 3) 253569 192 (-15125) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 3) 253761 192 (-14389) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 3) 253569 384 (-29514) := join (a:=253569) (n:=192) (m:=192) (z:=(-15125)) (w:=(-14389)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 3) 253377 576 (-50900) := join (a:=253377) (n:=192) (m:=384) (z:=(-21386)) (w:=(-29514)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 3) 252801 1152 (-128808) := join (a:=252801) (n:=576) (m:=576) (z:=(-77908)) (w:=(-50900)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 3) 251841 2112 (-229223) := join (a:=251841) (n:=960) (m:=1152) (z:=(-100415)) (w:=(-128808)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 3) 249729 4224 (-379414) := join (a:=249729) (n:=2112) (m:=2112) (z:=(-150191)) (w:=(-229223)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 3) 245697 8256 (-592576) := join (a:=245697) (n:=4032) (m:=4224) (z:=(-213162)) (w:=(-379414)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 3) 253953 192 (-16860) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 3) 254145 192 (-19069) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 3) 253953 384 (-35929) := join (a:=253953) (n:=192) (m:=192) (z:=(-16860)) (w:=(-19069)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 3) 254337 192 (-15905) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 3) 254529 192 (-16656) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 3) 254721 192 (-14753) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 3) 254529 384 (-31409) := join (a:=254529) (n:=192) (m:=192) (z:=(-16656)) (w:=(-14753)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 3) 254337 576 (-47314) := join (a:=254337) (n:=192) (m:=384) (z:=(-15905)) (w:=(-31409)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 3) 253953 960 (-83243) := join (a:=253953) (n:=384) (m:=576) (z:=(-35929)) (w:=(-47314)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 3) 254913 192 (-18964) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 3) 255105 192 (-20064) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 3) 254913 384 (-39028) := join (a:=254913) (n:=192) (m:=192) (z:=(-18964)) (w:=(-20064)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 3) 255297 192 (-21442) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 3) 255489 192 (-25696) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 3) 255681 192 (-21311) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 3) 255489 384 (-47007) := join (a:=255489) (n:=192) (m:=192) (z:=(-25696)) (w:=(-21311)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 3) 255297 576 (-68449) := join (a:=255297) (n:=192) (m:=384) (z:=(-21442)) (w:=(-47007)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 3) 254913 960 (-107477) := join (a:=254913) (n:=384) (m:=576) (z:=(-39028)) (w:=(-68449)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 3) 253953 1920 (-190720) := join (a:=253953) (n:=960) (m:=960) (z:=(-83243)) (w:=(-107477)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 3) 255873 192 (-18878) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 3) 256065 192 (-18048) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 3) 255873 384 (-36926) := join (a:=255873) (n:=192) (m:=192) (z:=(-18878)) (w:=(-18048)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 3) 256257 192 (-16619) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 3) 256449 192 (-20666) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 3) 256641 192 (-24276) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 3) 256449 384 (-44942) := join (a:=256449) (n:=192) (m:=192) (z:=(-20666)) (w:=(-24276)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 3) 256257 576 (-61561) := join (a:=256257) (n:=192) (m:=384) (z:=(-16619)) (w:=(-44942)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 3) 255873 960 (-98487) := join (a:=255873) (n:=384) (m:=576) (z:=(-36926)) (w:=(-61561)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 3) 256833 192 (-24487) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 3) 257025 192 (-21126) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 3) 257217 192 (-24329) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 3) 257025 384 (-45455) := join (a:=257025) (n:=192) (m:=192) (z:=(-21126)) (w:=(-24329)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 3) 256833 576 (-69942) := join (a:=256833) (n:=192) (m:=384) (z:=(-24487)) (w:=(-45455)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 3) 257409 192 (-25347) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 3) 257601 192 (-32316) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 3) 257793 192 (-33871) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 3) 257601 384 (-66187) := join (a:=257601) (n:=192) (m:=192) (z:=(-32316)) (w:=(-33871)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 3) 257409 576 (-91534) := join (a:=257409) (n:=192) (m:=384) (z:=(-25347)) (w:=(-66187)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 3) 256833 1152 (-161476) := join (a:=256833) (n:=576) (m:=576) (z:=(-69942)) (w:=(-91534)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 3) 255873 2112 (-259963) := join (a:=255873) (n:=960) (m:=1152) (z:=(-98487)) (w:=(-161476)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 3) 253953 4032 (-450683) := join (a:=253953) (n:=1920) (m:=2112) (z:=(-190720)) (w:=(-259963)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 3) 257985 192 (-34611) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 3) 258177 192 (-31394) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 3) 257985 384 (-66005) := join (a:=257985) (n:=192) (m:=192) (z:=(-34611)) (w:=(-31394)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 3) 258369 192 (-33788) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 3) 258561 192 (-36770) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 3) 258753 192 (-39876) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 3) 258561 384 (-76646) := join (a:=258561) (n:=192) (m:=192) (z:=(-36770)) (w:=(-39876)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 3) 258369 576 (-110434) := join (a:=258369) (n:=192) (m:=384) (z:=(-33788)) (w:=(-76646)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 3) 257985 960 (-176439) := join (a:=257985) (n:=384) (m:=576) (z:=(-66005)) (w:=(-110434)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 3) 258945 192 (-39294) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 3) 259137 192 (-41236) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 3) 259329 192 (-35202) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 3) 259137 384 (-76438) := join (a:=259137) (n:=192) (m:=192) (z:=(-41236)) (w:=(-35202)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 3) 258945 576 (-115732) := join (a:=258945) (n:=192) (m:=384) (z:=(-39294)) (w:=(-76438)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 3) 259521 192 (-31523) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 3) 259713 192 (-31957) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 3) 259905 192 (-31861) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 3) 259713 384 (-63818) := join (a:=259713) (n:=192) (m:=192) (z:=(-31957)) (w:=(-31861)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 3) 259521 576 (-95341) := join (a:=259521) (n:=192) (m:=384) (z:=(-31523)) (w:=(-63818)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 3) 258945 1152 (-211073) := join (a:=258945) (n:=576) (m:=576) (z:=(-115732)) (w:=(-95341)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 3) 257985 2112 (-387512) := join (a:=257985) (n:=960) (m:=1152) (z:=(-176439)) (w:=(-211073)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 3) 260097 192 (-29330) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 3) 260289 192 (-32543) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 3) 260097 384 (-61873) := join (a:=260097) (n:=192) (m:=192) (z:=(-29330)) (w:=(-32543)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 3) 260481 192 (-27792) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 3) 260673 192 (-25425) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 3) 260865 192 (-22752) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 3) 260673 384 (-48177) := join (a:=260673) (n:=192) (m:=192) (z:=(-25425)) (w:=(-22752)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 3) 260481 576 (-75969) := join (a:=260481) (n:=192) (m:=384) (z:=(-27792)) (w:=(-48177)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 3) 260097 960 (-137842) := join (a:=260097) (n:=384) (m:=576) (z:=(-61873)) (w:=(-75969)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 3) 261057 192 (-20866) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 3) 261249 192 (-19195) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 3) 261441 192 (-29205) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 3) 261249 384 (-48400) := join (a:=261249) (n:=192) (m:=192) (z:=(-19195)) (w:=(-29205)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 3) 261057 576 (-69266) := join (a:=261057) (n:=192) (m:=384) (z:=(-20866)) (w:=(-48400)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 3) 261633 192 (-31520) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 3) 261825 192 (-30182) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 3) 262017 128 (-22371) := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 3) 261825 320 (-52553) := join (a:=261825) (n:=192) (m:=128) (z:=(-30182)) (w:=(-22371)) s169_170 s170_171
private theorem s168_171 : Sum (candidate 3) 261633 512 (-84073) := join (a:=261633) (n:=192) (m:=320) (z:=(-31520)) (w:=(-52553)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 3) 261057 1088 (-153339) := join (a:=261057) (n:=576) (m:=512) (z:=(-69266)) (w:=(-84073)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 3) 260097 2048 (-291181) := join (a:=260097) (n:=960) (m:=1088) (z:=(-137842)) (w:=(-153339)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 3) 257985 4160 (-678693) := join (a:=257985) (n:=2112) (m:=2048) (z:=(-387512)) (w:=(-291181)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 3) 253953 8192 (-1129376) := join (a:=253953) (n:=4032) (m:=4160) (z:=(-450683)) (w:=(-678693)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 3) 245697 16448 (-1721952) := join (a:=245697) (n:=8256) (m:=8192) (z:=(-592576)) (w:=(-1129376)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 3) 229377 32768 (-2726617) := join (a:=229377) (n:=16320) (m:=16448) (z:=(-1004665)) (w:=(-1721952)) s0_85 s85_171
public theorem bound : Sum (candidate 3) 229377 32768 (-2726617) := s0_171
end ButheNumeric.Rect.RectHead3Part07
