module
public import RectOps
namespace ButheNumeric.Rect.RectHead4Part06
private theorem s0_1 : Sum (candidate 4) 196609 192 (-36593) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 4) 196801 192 (-36470) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 4) 196609 384 (-73063) := join (a:=196609) (n:=192) (m:=192) (z:=(-36593)) (w:=(-36470)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 4) 196993 192 (-41481) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 4) 197185 192 (-39147) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 4) 197377 192 (-33067) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 4) 197185 384 (-72214) := join (a:=197185) (n:=192) (m:=192) (z:=(-39147)) (w:=(-33067)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 4) 196993 576 (-113695) := join (a:=196993) (n:=192) (m:=384) (z:=(-41481)) (w:=(-72214)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 4) 196609 960 (-186758) := join (a:=196609) (n:=384) (m:=576) (z:=(-73063)) (w:=(-113695)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 4) 197569 192 (-22874) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 4) 197761 192 (-28935) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 4) 197569 384 (-51809) := join (a:=197569) (n:=192) (m:=192) (z:=(-22874)) (w:=(-28935)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 4) 197953 192 (-31166) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 4) 198145 192 (-25960) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 4) 198337 192 (-19348) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 4) 198145 384 (-45308) := join (a:=198145) (n:=192) (m:=192) (z:=(-25960)) (w:=(-19348)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 4) 197953 576 (-76474) := join (a:=197953) (n:=192) (m:=384) (z:=(-31166)) (w:=(-45308)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 4) 197569 960 (-128283) := join (a:=197569) (n:=384) (m:=576) (z:=(-51809)) (w:=(-76474)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 4) 196609 1920 (-315041) := join (a:=196609) (n:=960) (m:=960) (z:=(-186758)) (w:=(-128283)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 4) 198529 192 (-17211) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 4) 198721 192 (-16233) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 4) 198529 384 (-33444) := join (a:=198529) (n:=192) (m:=192) (z:=(-17211)) (w:=(-16233)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 4) 198913 192 (-12926) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 4) 199105 192 (-11145) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 4) 199297 192 (-9198) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 4) 199105 384 (-20343) := join (a:=199105) (n:=192) (m:=192) (z:=(-11145)) (w:=(-9198)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 4) 198913 576 (-33269) := join (a:=198913) (n:=192) (m:=384) (z:=(-12926)) (w:=(-20343)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 4) 198529 960 (-66713) := join (a:=198529) (n:=384) (m:=576) (z:=(-33444)) (w:=(-33269)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 4) 199489 192 (-9071) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 4) 199681 192 (-5316) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 4) 199873 192 (-3337) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 4) 199681 384 (-8653) := join (a:=199681) (n:=192) (m:=192) (z:=(-5316)) (w:=(-3337)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 4) 199489 576 (-17724) := join (a:=199489) (n:=192) (m:=384) (z:=(-9071)) (w:=(-8653)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 4) 200065 192 322 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 4) 200257 192 512 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 4) 200449 192 2617 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 4) 200257 384 3129 := join (a:=200257) (n:=192) (m:=192) (z:=512) (w:=2617) s19_20 s20_21
private theorem s18_21 : Sum (candidate 4) 200065 576 3451 := join (a:=200065) (n:=192) (m:=384) (z:=322) (w:=3129) s18_19 s19_21
private theorem s15_21 : Sum (candidate 4) 199489 1152 (-14273) := join (a:=199489) (n:=576) (m:=576) (z:=(-17724)) (w:=3451) s15_18 s18_21
private theorem s10_21 : Sum (candidate 4) 198529 2112 (-80986) := join (a:=198529) (n:=960) (m:=1152) (z:=(-66713)) (w:=(-14273)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 4) 196609 4032 (-396027) := join (a:=196609) (n:=1920) (m:=2112) (z:=(-315041)) (w:=(-80986)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 4) 200641 192 8683 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 4) 200833 192 8730 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 4) 200641 384 17413 := join (a:=200641) (n:=192) (m:=192) (z:=8683) (w:=8730) s21_22 s22_23
private theorem s23_24 : Sum (candidate 4) 201025 192 11167 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 4) 201217 192 9665 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 4) 201409 192 6767 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 4) 201217 384 16432 := join (a:=201217) (n:=192) (m:=192) (z:=9665) (w:=6767) s24_25 s25_26
private theorem s23_26 : Sum (candidate 4) 201025 576 27599 := join (a:=201025) (n:=192) (m:=384) (z:=11167) (w:=16432) s23_24 s24_26
private theorem s21_26 : Sum (candidate 4) 200641 960 45012 := join (a:=200641) (n:=384) (m:=576) (z:=17413) (w:=27599) s21_23 s23_26
private theorem s26_27 : Sum (candidate 4) 201601 192 6839 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 4) 201793 192 13421 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 4) 201601 384 20260 := join (a:=201601) (n:=192) (m:=192) (z:=6839) (w:=13421) s26_27 s27_28
private theorem s28_29 : Sum (candidate 4) 201985 192 14179 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 4) 202177 192 12841 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 4) 202369 192 5512 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 4) 202177 384 18353 := join (a:=202177) (n:=192) (m:=192) (z:=12841) (w:=5512) s29_30 s30_31
private theorem s28_31 : Sum (candidate 4) 201985 576 32532 := join (a:=201985) (n:=192) (m:=384) (z:=14179) (w:=18353) s28_29 s29_31
private theorem s26_31 : Sum (candidate 4) 201601 960 52792 := join (a:=201601) (n:=384) (m:=576) (z:=20260) (w:=32532) s26_28 s28_31
private theorem s21_31 : Sum (candidate 4) 200641 1920 97804 := join (a:=200641) (n:=960) (m:=960) (z:=45012) (w:=52792) s21_26 s26_31
private theorem s31_32 : Sum (candidate 4) 202561 192 (-7695) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 4) 202753 192 (-17311) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 4) 202561 384 (-25006) := join (a:=202561) (n:=192) (m:=192) (z:=(-7695)) (w:=(-17311)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 4) 202945 192 (-14686) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 4) 203137 192 (-13268) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 4) 203329 192 (-10384) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 4) 203137 384 (-23652) := join (a:=203137) (n:=192) (m:=192) (z:=(-13268)) (w:=(-10384)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 4) 202945 576 (-38338) := join (a:=202945) (n:=192) (m:=384) (z:=(-14686)) (w:=(-23652)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 4) 202561 960 (-63344) := join (a:=202561) (n:=384) (m:=576) (z:=(-25006)) (w:=(-38338)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 4) 203521 192 (-11873) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 4) 203713 192 (-18025) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 4) 203905 192 (-13289) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 4) 203713 384 (-31314) := join (a:=203713) (n:=192) (m:=192) (z:=(-18025)) (w:=(-13289)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 4) 203521 576 (-43187) := join (a:=203521) (n:=192) (m:=384) (z:=(-11873)) (w:=(-31314)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 4) 204097 192 (-6864) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 4) 204289 192 (-12161) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 4) 204481 192 (-16408) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 4) 204289 384 (-28569) := join (a:=204289) (n:=192) (m:=192) (z:=(-12161)) (w:=(-16408)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 4) 204097 576 (-35433) := join (a:=204097) (n:=192) (m:=384) (z:=(-6864)) (w:=(-28569)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 4) 203521 1152 (-78620) := join (a:=203521) (n:=576) (m:=576) (z:=(-43187)) (w:=(-35433)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 4) 202561 2112 (-141964) := join (a:=202561) (n:=960) (m:=1152) (z:=(-63344)) (w:=(-78620)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 4) 200641 4032 (-44160) := join (a:=200641) (n:=1920) (m:=2112) (z:=97804) (w:=(-141964)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 4) 196609 8064 (-440187) := join (a:=196609) (n:=4032) (m:=4032) (z:=(-396027)) (w:=(-44160)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 4) 204673 192 (-22246) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 4) 204865 192 (-19189) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 4) 204673 384 (-41435) := join (a:=204673) (n:=192) (m:=192) (z:=(-22246)) (w:=(-19189)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 4) 205057 192 (-19522) := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 4) 205249 192 (-20281) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 4) 205441 192 (-19028) := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 4) 205249 384 (-39309) := join (a:=205249) (n:=192) (m:=192) (z:=(-20281)) (w:=(-19028)) s45_46 s46_47
private theorem s44_47 : Sum (candidate 4) 205057 576 (-58831) := join (a:=205057) (n:=192) (m:=384) (z:=(-19522)) (w:=(-39309)) s44_45 s45_47
private theorem s42_47 : Sum (candidate 4) 204673 960 (-100266) := join (a:=204673) (n:=384) (m:=576) (z:=(-41435)) (w:=(-58831)) s42_44 s44_47
private theorem s47_48 : Sum (candidate 4) 205633 192 (-18707) := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 4) 205825 192 (-11461) := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 4) 205633 384 (-30168) := join (a:=205633) (n:=192) (m:=192) (z:=(-18707)) (w:=(-11461)) s47_48 s48_49
private theorem s49_50 : Sum (candidate 4) 206017 192 (-10142) := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 4) 206209 192 (-10663) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 4) 206401 192 (-4091) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 4) 206209 384 (-14754) := join (a:=206209) (n:=192) (m:=192) (z:=(-10663)) (w:=(-4091)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 4) 206017 576 (-24896) := join (a:=206017) (n:=192) (m:=384) (z:=(-10142)) (w:=(-14754)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 4) 205633 960 (-55064) := join (a:=205633) (n:=384) (m:=576) (z:=(-30168)) (w:=(-24896)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 4) 204673 1920 (-155330) := join (a:=204673) (n:=960) (m:=960) (z:=(-100266)) (w:=(-55064)) s42_47 s47_52
private theorem s52_53 : Sum (candidate 4) 206593 192 (-2654) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 4) 206785 192 (-1232) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 4) 206593 384 (-3886) := join (a:=206593) (n:=192) (m:=192) (z:=(-2654)) (w:=(-1232)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 4) 206977 192 (-7650) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 4) 207169 192 (-10036) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 4) 207361 192 (-13636) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 4) 207169 384 (-23672) := join (a:=207169) (n:=192) (m:=192) (z:=(-10036)) (w:=(-13636)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 4) 206977 576 (-31322) := join (a:=206977) (n:=192) (m:=384) (z:=(-7650)) (w:=(-23672)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 4) 206593 960 (-35208) := join (a:=206593) (n:=384) (m:=576) (z:=(-3886)) (w:=(-31322)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 4) 207553 192 (-23010) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 4) 207745 192 (-23720) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 4) 207937 192 (-21558) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 4) 207745 384 (-45278) := join (a:=207745) (n:=192) (m:=192) (z:=(-23720)) (w:=(-21558)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 4) 207553 576 (-68288) := join (a:=207553) (n:=192) (m:=384) (z:=(-23010)) (w:=(-45278)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 4) 208129 192 (-24121) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 4) 208321 192 (-29473) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 4) 208513 192 (-29292) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 4) 208321 384 (-58765) := join (a:=208321) (n:=192) (m:=192) (z:=(-29473)) (w:=(-29292)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 4) 208129 576 (-82886) := join (a:=208129) (n:=192) (m:=384) (z:=(-24121)) (w:=(-58765)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 4) 207553 1152 (-151174) := join (a:=207553) (n:=576) (m:=576) (z:=(-68288)) (w:=(-82886)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 4) 206593 2112 (-186382) := join (a:=206593) (n:=960) (m:=1152) (z:=(-35208)) (w:=(-151174)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 4) 204673 4032 (-341712) := join (a:=204673) (n:=1920) (m:=2112) (z:=(-155330)) (w:=(-186382)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 4) 208705 192 (-27172) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 4) 208897 192 (-25728) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 4) 208705 384 (-52900) := join (a:=208705) (n:=192) (m:=192) (z:=(-27172)) (w:=(-25728)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 4) 209089 192 (-31070) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 4) 209281 192 (-32369) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 4) 209473 192 (-31555) := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 4) 209281 384 (-63924) := join (a:=209281) (n:=192) (m:=192) (z:=(-32369)) (w:=(-31555)) s66_67 s67_68
private theorem s65_68 : Sum (candidate 4) 209089 576 (-94994) := join (a:=209089) (n:=192) (m:=384) (z:=(-31070)) (w:=(-63924)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 4) 208705 960 (-147894) := join (a:=208705) (n:=384) (m:=576) (z:=(-52900)) (w:=(-94994)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 4) 209665 192 (-31994) := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 4) 209857 192 (-27068) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 4) 210049 192 (-31725) := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 4) 209857 384 (-58793) := join (a:=209857) (n:=192) (m:=192) (z:=(-27068)) (w:=(-31725)) s69_70 s70_71
private theorem s68_71 : Sum (candidate 4) 209665 576 (-90787) := join (a:=209665) (n:=192) (m:=384) (z:=(-31994)) (w:=(-58793)) s68_69 s69_71
private theorem s71_72 : Sum (candidate 4) 210241 192 (-34696) := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 4) 210433 192 (-25633) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 4) 210625 192 (-27933) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 4) 210433 384 (-53566) := join (a:=210433) (n:=192) (m:=192) (z:=(-25633)) (w:=(-27933)) s72_73 s73_74
private theorem s71_74 : Sum (candidate 4) 210241 576 (-88262) := join (a:=210241) (n:=192) (m:=384) (z:=(-34696)) (w:=(-53566)) s71_72 s72_74
private theorem s68_74 : Sum (candidate 4) 209665 1152 (-179049) := join (a:=209665) (n:=576) (m:=576) (z:=(-90787)) (w:=(-88262)) s68_71 s71_74
private theorem s63_74 : Sum (candidate 4) 208705 2112 (-326943) := join (a:=208705) (n:=960) (m:=1152) (z:=(-147894)) (w:=(-179049)) s63_68 s68_74
private theorem s74_75 : Sum (candidate 4) 210817 192 (-27586) := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 4) 211009 192 (-32775) := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 4) 210817 384 (-60361) := join (a:=210817) (n:=192) (m:=192) (z:=(-27586)) (w:=(-32775)) s74_75 s75_76
private theorem s76_77 : Sum (candidate 4) 211201 192 (-29275) := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 4) 211393 192 (-20271) := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 4) 211585 192 (-14803) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 4) 211393 384 (-35074) := join (a:=211393) (n:=192) (m:=192) (z:=(-20271)) (w:=(-14803)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 4) 211201 576 (-64349) := join (a:=211201) (n:=192) (m:=384) (z:=(-29275)) (w:=(-35074)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 4) 210817 960 (-124710) := join (a:=210817) (n:=384) (m:=576) (z:=(-60361)) (w:=(-64349)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 4) 211777 192 (-11692) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 4) 211969 192 (-3909) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 4) 212161 192 432 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 4) 211969 384 (-3477) := join (a:=211969) (n:=192) (m:=192) (z:=(-3909)) (w:=432) s80_81 s81_82
private theorem s79_82 : Sum (candidate 4) 211777 576 (-15169) := join (a:=211777) (n:=192) (m:=384) (z:=(-11692)) (w:=(-3477)) s79_80 s80_82
private theorem s82_83 : Sum (candidate 4) 212353 192 882 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 4) 212545 192 2971 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 4) 212737 192 3341 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 4) 212545 384 6312 := join (a:=212545) (n:=192) (m:=192) (z:=2971) (w:=3341) s83_84 s84_85
private theorem s82_85 : Sum (candidate 4) 212353 576 7194 := join (a:=212353) (n:=192) (m:=384) (z:=882) (w:=6312) s82_83 s83_85
private theorem s79_85 : Sum (candidate 4) 211777 1152 (-7975) := join (a:=211777) (n:=576) (m:=576) (z:=(-15169)) (w:=7194) s79_82 s82_85
private theorem s74_85 : Sum (candidate 4) 210817 2112 (-132685) := join (a:=210817) (n:=960) (m:=1152) (z:=(-124710)) (w:=(-7975)) s74_79 s79_85
private theorem s63_85 : Sum (candidate 4) 208705 4224 (-459628) := join (a:=208705) (n:=2112) (m:=2112) (z:=(-326943)) (w:=(-132685)) s63_74 s74_85
private theorem s42_85 : Sum (candidate 4) 204673 8256 (-801340) := join (a:=204673) (n:=4032) (m:=4224) (z:=(-341712)) (w:=(-459628)) s42_63 s63_85
private theorem s0_85 : Sum (candidate 4) 196609 16320 (-1241527) := join (a:=196609) (n:=8064) (m:=8256) (z:=(-440187)) (w:=(-801340)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 4) 212929 192 1307 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 4) 213121 192 (-6030) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 4) 212929 384 (-4723) := join (a:=212929) (n:=192) (m:=192) (z:=1307) (w:=(-6030)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 4) 213313 192 (-7635) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 4) 213505 192 (-11022) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 4) 213697 192 (-12434) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 4) 213505 384 (-23456) := join (a:=213505) (n:=192) (m:=192) (z:=(-11022)) (w:=(-12434)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 4) 213313 576 (-31091) := join (a:=213313) (n:=192) (m:=384) (z:=(-7635)) (w:=(-23456)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 4) 212929 960 (-35814) := join (a:=212929) (n:=384) (m:=576) (z:=(-4723)) (w:=(-31091)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 4) 213889 192 (-8718) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 4) 214081 192 (-10497) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 4) 213889 384 (-19215) := join (a:=213889) (n:=192) (m:=192) (z:=(-8718)) (w:=(-10497)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 4) 214273 192 (-13835) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 4) 214465 192 (-11658) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 4) 214657 192 (-8309) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 4) 214465 384 (-19967) := join (a:=214465) (n:=192) (m:=192) (z:=(-11658)) (w:=(-8309)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 4) 214273 576 (-33802) := join (a:=214273) (n:=192) (m:=384) (z:=(-13835)) (w:=(-19967)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 4) 213889 960 (-53017) := join (a:=213889) (n:=384) (m:=576) (z:=(-19215)) (w:=(-33802)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 4) 212929 1920 (-88831) := join (a:=212929) (n:=960) (m:=960) (z:=(-35814)) (w:=(-53017)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 4) 214849 192 (-6141) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 4) 215041 192 (-2350) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 4) 214849 384 (-8491) := join (a:=214849) (n:=192) (m:=192) (z:=(-6141)) (w:=(-2350)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 4) 215233 192 2993 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 4) 215425 192 11203 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 4) 215617 192 9486 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 4) 215425 384 20689 := join (a:=215425) (n:=192) (m:=192) (z:=11203) (w:=9486) s98_99 s99_100
private theorem s97_100 : Sum (candidate 4) 215233 576 23682 := join (a:=215233) (n:=192) (m:=384) (z:=2993) (w:=20689) s97_98 s98_100
private theorem s95_100 : Sum (candidate 4) 214849 960 15191 := join (a:=214849) (n:=384) (m:=576) (z:=(-8491)) (w:=23682) s95_97 s97_100
private theorem s100_101 : Sum (candidate 4) 215809 192 12791 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 4) 216001 192 11843 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 4) 216193 192 15820 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 4) 216001 384 27663 := join (a:=216001) (n:=192) (m:=192) (z:=11843) (w:=15820) s101_102 s102_103
private theorem s100_103 : Sum (candidate 4) 215809 576 40454 := join (a:=215809) (n:=192) (m:=384) (z:=12791) (w:=27663) s100_101 s101_103
private theorem s103_104 : Sum (candidate 4) 216385 192 17001 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 4) 216577 192 14136 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 4) 216769 192 15880 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 4) 216577 384 30016 := join (a:=216577) (n:=192) (m:=192) (z:=14136) (w:=15880) s104_105 s105_106
private theorem s103_106 : Sum (candidate 4) 216385 576 47017 := join (a:=216385) (n:=192) (m:=384) (z:=17001) (w:=30016) s103_104 s104_106
private theorem s100_106 : Sum (candidate 4) 215809 1152 87471 := join (a:=215809) (n:=576) (m:=576) (z:=40454) (w:=47017) s100_103 s103_106
private theorem s95_106 : Sum (candidate 4) 214849 2112 102662 := join (a:=214849) (n:=960) (m:=1152) (z:=15191) (w:=87471) s95_100 s100_106
private theorem s85_106 : Sum (candidate 4) 212929 4032 13831 := join (a:=212929) (n:=1920) (m:=2112) (z:=(-88831)) (w:=102662) s85_95 s95_106
private theorem s106_107 : Sum (candidate 4) 216961 192 10834 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 4) 217153 192 9411 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 4) 216961 384 20245 := join (a:=216961) (n:=192) (m:=192) (z:=10834) (w:=9411) s106_107 s107_108
private theorem s108_109 : Sum (candidate 4) 217345 192 11018 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 4) 217537 192 12658 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 4) 217729 192 6172 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 4) 217537 384 18830 := join (a:=217537) (n:=192) (m:=192) (z:=12658) (w:=6172) s109_110 s110_111
private theorem s108_111 : Sum (candidate 4) 217345 576 29848 := join (a:=217345) (n:=192) (m:=384) (z:=11018) (w:=18830) s108_109 s109_111
private theorem s106_111 : Sum (candidate 4) 216961 960 50093 := join (a:=216961) (n:=384) (m:=576) (z:=20245) (w:=29848) s106_108 s108_111
private theorem s111_112 : Sum (candidate 4) 217921 192 9621 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 4) 218113 192 10652 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 4) 218305 192 3174 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 4) 218113 384 13826 := join (a:=218113) (n:=192) (m:=192) (z:=10652) (w:=3174) s112_113 s113_114
private theorem s111_114 : Sum (candidate 4) 217921 576 23447 := join (a:=217921) (n:=192) (m:=384) (z:=9621) (w:=13826) s111_112 s112_114
private theorem s114_115 : Sum (candidate 4) 218497 192 (-1734) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 4) 218689 192 (-498) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 4) 218881 192 (-1608) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 4) 218689 384 (-2106) := join (a:=218689) (n:=192) (m:=192) (z:=(-498)) (w:=(-1608)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 4) 218497 576 (-3840) := join (a:=218497) (n:=192) (m:=384) (z:=(-1734)) (w:=(-2106)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 4) 217921 1152 19607 := join (a:=217921) (n:=576) (m:=576) (z:=23447) (w:=(-3840)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 4) 216961 2112 69700 := join (a:=216961) (n:=960) (m:=1152) (z:=50093) (w:=19607) s106_111 s111_117
private theorem s117_118 : Sum (candidate 4) 219073 192 (-2154) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 4) 219265 192 (-5131) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 4) 219073 384 (-7285) := join (a:=219073) (n:=192) (m:=192) (z:=(-2154)) (w:=(-5131)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 4) 219457 192 (-6475) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 4) 219649 192 (-10532) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 4) 219841 192 (-8255) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 4) 219649 384 (-18787) := join (a:=219649) (n:=192) (m:=192) (z:=(-10532)) (w:=(-8255)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 4) 219457 576 (-25262) := join (a:=219457) (n:=192) (m:=384) (z:=(-6475)) (w:=(-18787)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 4) 219073 960 (-32547) := join (a:=219073) (n:=384) (m:=576) (z:=(-7285)) (w:=(-25262)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 4) 220033 192 (-8804) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 4) 220225 192 (-4311) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 4) 220417 192 (-1685) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 4) 220225 384 (-5996) := join (a:=220225) (n:=192) (m:=192) (z:=(-4311)) (w:=(-1685)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 4) 220033 576 (-14800) := join (a:=220033) (n:=192) (m:=384) (z:=(-8804)) (w:=(-5996)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 4) 220609 192 2503 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 4) 220801 192 7090 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 4) 220993 192 8649 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 4) 220801 384 15739 := join (a:=220801) (n:=192) (m:=192) (z:=7090) (w:=8649) s126_127 s127_128
private theorem s125_128 : Sum (candidate 4) 220609 576 18242 := join (a:=220609) (n:=192) (m:=384) (z:=2503) (w:=15739) s125_126 s126_128
private theorem s122_128 : Sum (candidate 4) 220033 1152 3442 := join (a:=220033) (n:=576) (m:=576) (z:=(-14800)) (w:=18242) s122_125 s125_128
private theorem s117_128 : Sum (candidate 4) 219073 2112 (-29105) := join (a:=219073) (n:=960) (m:=1152) (z:=(-32547)) (w:=3442) s117_122 s122_128
private theorem s106_128 : Sum (candidate 4) 216961 4224 40595 := join (a:=216961) (n:=2112) (m:=2112) (z:=69700) (w:=(-29105)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 4) 212929 8256 54426 := join (a:=212929) (n:=4032) (m:=4224) (z:=13831) (w:=40595) s85_106 s106_128
private theorem s128_129 : Sum (candidate 4) 221185 192 10680 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 4) 221377 192 14840 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 4) 221185 384 25520 := join (a:=221185) (n:=192) (m:=192) (z:=10680) (w:=14840) s128_129 s129_130
private theorem s130_131 : Sum (candidate 4) 221569 192 11285 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 4) 221761 192 12591 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 4) 221953 192 12628 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 4) 221761 384 25219 := join (a:=221761) (n:=192) (m:=192) (z:=12591) (w:=12628) s131_132 s132_133
private theorem s130_133 : Sum (candidate 4) 221569 576 36504 := join (a:=221569) (n:=192) (m:=384) (z:=11285) (w:=25219) s130_131 s131_133
private theorem s128_133 : Sum (candidate 4) 221185 960 62024 := join (a:=221185) (n:=384) (m:=576) (z:=25520) (w:=36504) s128_130 s130_133
private theorem s133_134 : Sum (candidate 4) 222145 192 8864 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 4) 222337 192 5282 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 4) 222145 384 14146 := join (a:=222145) (n:=192) (m:=192) (z:=8864) (w:=5282) s133_134 s134_135
private theorem s135_136 : Sum (candidate 4) 222529 192 10440 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 4) 222721 192 8730 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 4) 222913 192 6769 := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 4) 222721 384 15499 := join (a:=222721) (n:=192) (m:=192) (z:=8730) (w:=6769) s136_137 s137_138
private theorem s135_138 : Sum (candidate 4) 222529 576 25939 := join (a:=222529) (n:=192) (m:=384) (z:=10440) (w:=15499) s135_136 s136_138
private theorem s133_138 : Sum (candidate 4) 222145 960 40085 := join (a:=222145) (n:=384) (m:=576) (z:=14146) (w:=25939) s133_135 s135_138
private theorem s128_138 : Sum (candidate 4) 221185 1920 102109 := join (a:=221185) (n:=960) (m:=960) (z:=62024) (w:=40085) s128_133 s133_138
private theorem s138_139 : Sum (candidate 4) 223105 192 9768 := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 4) 223297 192 3069 := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 4) 223105 384 12837 := join (a:=223105) (n:=192) (m:=192) (z:=9768) (w:=3069) s138_139 s139_140
private theorem s140_141 : Sum (candidate 4) 223489 192 (-2659) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 4) 223681 192 (-2013) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 4) 223873 192 (-4942) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 4) 223681 384 (-6955) := join (a:=223681) (n:=192) (m:=192) (z:=(-2013)) (w:=(-4942)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 4) 223489 576 (-9614) := join (a:=223489) (n:=192) (m:=384) (z:=(-2659)) (w:=(-6955)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 4) 223105 960 3223 := join (a:=223105) (n:=384) (m:=576) (z:=12837) (w:=(-9614)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 4) 224065 192 (-6086) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 4) 224257 192 2159 := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 4) 224449 192 3620 := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 4) 224257 384 5779 := join (a:=224257) (n:=192) (m:=192) (z:=2159) (w:=3620) s144_145 s145_146
private theorem s143_146 : Sum (candidate 4) 224065 576 (-307) := join (a:=224065) (n:=192) (m:=384) (z:=(-6086)) (w:=5779) s143_144 s144_146
private theorem s146_147 : Sum (candidate 4) 224641 192 5949 := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 4) 224833 192 11328 := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 4) 225025 192 19309 := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 4) 224833 384 30637 := join (a:=224833) (n:=192) (m:=192) (z:=11328) (w:=19309) s147_148 s148_149
private theorem s146_149 : Sum (candidate 4) 224641 576 36586 := join (a:=224641) (n:=192) (m:=384) (z:=5949) (w:=30637) s146_147 s147_149
private theorem s143_149 : Sum (candidate 4) 224065 1152 36279 := join (a:=224065) (n:=576) (m:=576) (z:=(-307)) (w:=36586) s143_146 s146_149
private theorem s138_149 : Sum (candidate 4) 223105 2112 39502 := join (a:=223105) (n:=960) (m:=1152) (z:=3223) (w:=36279) s138_143 s143_149
private theorem s128_149 : Sum (candidate 4) 221185 4032 141611 := join (a:=221185) (n:=1920) (m:=2112) (z:=102109) (w:=39502) s128_138 s138_149
private theorem s149_150 : Sum (candidate 4) 225217 192 17504 := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 4) 225409 192 24186 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 4) 225217 384 41690 := join (a:=225217) (n:=192) (m:=192) (z:=17504) (w:=24186) s149_150 s150_151
private theorem s151_152 : Sum (candidate 4) 225601 192 28177 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 4) 225793 192 26858 := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 4) 225985 192 29366 := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 4) 225793 384 56224 := join (a:=225793) (n:=192) (m:=192) (z:=26858) (w:=29366) s152_153 s153_154
private theorem s151_154 : Sum (candidate 4) 225601 576 84401 := join (a:=225601) (n:=192) (m:=384) (z:=28177) (w:=56224) s151_152 s152_154
private theorem s149_154 : Sum (candidate 4) 225217 960 126091 := join (a:=225217) (n:=384) (m:=576) (z:=41690) (w:=84401) s149_151 s151_154
private theorem s154_155 : Sum (candidate 4) 226177 192 30531 := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 4) 226369 192 35112 := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 4) 226561 192 36921 := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 4) 226369 384 72033 := join (a:=226369) (n:=192) (m:=192) (z:=35112) (w:=36921) s155_156 s156_157
private theorem s154_157 : Sum (candidate 4) 226177 576 102564 := join (a:=226177) (n:=192) (m:=384) (z:=30531) (w:=72033) s154_155 s155_157
private theorem s157_158 : Sum (candidate 4) 226753 192 39505 := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 4) 226945 192 38321 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 4) 227137 192 37738 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 4) 226945 384 76059 := join (a:=226945) (n:=192) (m:=192) (z:=38321) (w:=37738) s158_159 s159_160
private theorem s157_160 : Sum (candidate 4) 226753 576 115564 := join (a:=226753) (n:=192) (m:=384) (z:=39505) (w:=76059) s157_158 s158_160
private theorem s154_160 : Sum (candidate 4) 226177 1152 218128 := join (a:=226177) (n:=576) (m:=576) (z:=102564) (w:=115564) s154_157 s157_160
private theorem s149_160 : Sum (candidate 4) 225217 2112 344219 := join (a:=225217) (n:=960) (m:=1152) (z:=126091) (w:=218128) s149_154 s154_160
private theorem s160_161 : Sum (candidate 4) 227329 192 44118 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 4) 227521 192 37436 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 4) 227329 384 81554 := join (a:=227329) (n:=192) (m:=192) (z:=44118) (w:=37436) s160_161 s161_162
private theorem s162_163 : Sum (candidate 4) 227713 192 30487 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 4) 227905 192 26091 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 4) 228097 192 28284 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 4) 227905 384 54375 := join (a:=227905) (n:=192) (m:=192) (z:=26091) (w:=28284) s163_164 s164_165
private theorem s162_165 : Sum (candidate 4) 227713 576 84862 := join (a:=227713) (n:=192) (m:=384) (z:=30487) (w:=54375) s162_163 s163_165
private theorem s160_165 : Sum (candidate 4) 227329 960 166416 := join (a:=227329) (n:=384) (m:=576) (z:=81554) (w:=84862) s160_162 s162_165
private theorem s165_166 : Sum (candidate 4) 228289 192 28335 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 4) 228481 192 33901 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 4) 228673 192 40086 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 4) 228481 384 73987 := join (a:=228481) (n:=192) (m:=192) (z:=33901) (w:=40086) s166_167 s167_168
private theorem s165_168 : Sum (candidate 4) 228289 576 102322 := join (a:=228289) (n:=192) (m:=384) (z:=28335) (w:=73987) s165_166 s166_168
private theorem s168_169 : Sum (candidate 4) 228865 192 43473 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 4) 229057 192 53127 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 4) 229249 128 33929 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 4) 229057 320 87056 := join (a:=229057) (n:=192) (m:=128) (z:=53127) (w:=33929) s169_170 s170_171
private theorem s168_171 : Sum (candidate 4) 228865 512 130529 := join (a:=228865) (n:=192) (m:=320) (z:=43473) (w:=87056) s168_169 s169_171
private theorem s165_171 : Sum (candidate 4) 228289 1088 232851 := join (a:=228289) (n:=576) (m:=512) (z:=102322) (w:=130529) s165_168 s168_171
private theorem s160_171 : Sum (candidate 4) 227329 2048 399267 := join (a:=227329) (n:=960) (m:=1088) (z:=166416) (w:=232851) s160_165 s165_171
private theorem s149_171 : Sum (candidate 4) 225217 4160 743486 := join (a:=225217) (n:=2112) (m:=2048) (z:=344219) (w:=399267) s149_160 s160_171
private theorem s128_171 : Sum (candidate 4) 221185 8192 885097 := join (a:=221185) (n:=4032) (m:=4160) (z:=141611) (w:=743486) s128_149 s149_171
private theorem s85_171 : Sum (candidate 4) 212929 16448 939523 := join (a:=212929) (n:=8256) (m:=8192) (z:=54426) (w:=885097) s85_128 s128_171
private theorem s0_171 : Sum (candidate 4) 196609 32768 (-302004) := join (a:=196609) (n:=16320) (m:=16448) (z:=(-1241527)) (w:=939523) s0_85 s85_171
public theorem bound : Sum (candidate 4) 196609 32768 (-302004) := s0_171
end ButheNumeric.Rect.RectHead4Part06
