module
public import RectOps
namespace ButheNumeric.Rect.RectHead5Part04
private theorem s0_1 : Sum (candidate 5) 131073 192 (-51841) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 5) 131265 192 (-47684) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 5) 131073 384 (-99525) := join (a:=131073) (n:=192) (m:=192) (z:=(-51841)) (w:=(-47684)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 5) 131457 192 (-54915) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 5) 131649 192 (-62632) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 5) 131841 192 (-61078) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 5) 131649 384 (-123710) := join (a:=131649) (n:=192) (m:=192) (z:=(-62632)) (w:=(-61078)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 5) 131457 576 (-178625) := join (a:=131457) (n:=192) (m:=384) (z:=(-54915)) (w:=(-123710)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 5) 131073 960 (-278150) := join (a:=131073) (n:=384) (m:=576) (z:=(-99525)) (w:=(-178625)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 5) 132033 192 (-61896) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 5) 132225 192 (-63334) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 5) 132033 384 (-125230) := join (a:=132033) (n:=192) (m:=192) (z:=(-61896)) (w:=(-63334)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 5) 132417 192 (-63095) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 5) 132609 192 (-58869) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 5) 132801 192 (-54809) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 5) 132609 384 (-113678) := join (a:=132609) (n:=192) (m:=192) (z:=(-58869)) (w:=(-54809)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 5) 132417 576 (-176773) := join (a:=132417) (n:=192) (m:=384) (z:=(-63095)) (w:=(-113678)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 5) 132033 960 (-302003) := join (a:=132033) (n:=384) (m:=576) (z:=(-125230)) (w:=(-176773)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 5) 131073 1920 (-580153) := join (a:=131073) (n:=960) (m:=960) (z:=(-278150)) (w:=(-302003)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 5) 132993 192 (-61175) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 5) 133185 192 (-62152) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 5) 132993 384 (-123327) := join (a:=132993) (n:=192) (m:=192) (z:=(-61175)) (w:=(-62152)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 5) 133377 192 (-63801) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 5) 133569 192 (-69640) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 5) 133761 192 (-58545) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 5) 133569 384 (-128185) := join (a:=133569) (n:=192) (m:=192) (z:=(-69640)) (w:=(-58545)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 5) 133377 576 (-191986) := join (a:=133377) (n:=192) (m:=384) (z:=(-63801)) (w:=(-128185)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 5) 132993 960 (-315313) := join (a:=132993) (n:=384) (m:=576) (z:=(-123327)) (w:=(-191986)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 5) 133953 192 (-52716) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 5) 134145 192 (-44694) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 5) 134337 192 (-26909) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 5) 134145 384 (-71603) := join (a:=134145) (n:=192) (m:=192) (z:=(-44694)) (w:=(-26909)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 5) 133953 576 (-124319) := join (a:=133953) (n:=192) (m:=384) (z:=(-52716)) (w:=(-71603)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 5) 134529 192 (-23411) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 5) 134721 192 (-23559) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 5) 134913 192 (-22945) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 5) 134721 384 (-46504) := join (a:=134721) (n:=192) (m:=192) (z:=(-23559)) (w:=(-22945)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 5) 134529 576 (-69915) := join (a:=134529) (n:=192) (m:=384) (z:=(-23411)) (w:=(-46504)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 5) 133953 1152 (-194234) := join (a:=133953) (n:=576) (m:=576) (z:=(-124319)) (w:=(-69915)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 5) 132993 2112 (-509547) := join (a:=132993) (n:=960) (m:=1152) (z:=(-315313)) (w:=(-194234)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 5) 131073 4032 (-1089700) := join (a:=131073) (n:=1920) (m:=2112) (z:=(-580153)) (w:=(-509547)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 5) 135105 192 (-13886) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 5) 135297 192 (-9281) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 5) 135105 384 (-23167) := join (a:=135105) (n:=192) (m:=192) (z:=(-13886)) (w:=(-9281)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 5) 135489 192 (-10236) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 5) 135681 192 (-7459) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 5) 135873 192 (-3866) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 5) 135681 384 (-11325) := join (a:=135681) (n:=192) (m:=192) (z:=(-7459)) (w:=(-3866)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 5) 135489 576 (-21561) := join (a:=135489) (n:=192) (m:=384) (z:=(-10236)) (w:=(-11325)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 5) 135105 960 (-44728) := join (a:=135105) (n:=384) (m:=576) (z:=(-23167)) (w:=(-21561)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 5) 136065 192 (-13533) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 5) 136257 192 (-16306) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 5) 136065 384 (-29839) := join (a:=136065) (n:=192) (m:=192) (z:=(-13533)) (w:=(-16306)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 5) 136449 192 (-13330) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 5) 136641 192 (-16793) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 5) 136833 192 (-11781) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 5) 136641 384 (-28574) := join (a:=136641) (n:=192) (m:=192) (z:=(-16793)) (w:=(-11781)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 5) 136449 576 (-41904) := join (a:=136449) (n:=192) (m:=384) (z:=(-13330)) (w:=(-28574)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 5) 136065 960 (-71743) := join (a:=136065) (n:=384) (m:=576) (z:=(-29839)) (w:=(-41904)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 5) 135105 1920 (-116471) := join (a:=135105) (n:=960) (m:=960) (z:=(-44728)) (w:=(-71743)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 5) 137025 192 (-17568) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 5) 137217 192 (-21846) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 5) 137025 384 (-39414) := join (a:=137025) (n:=192) (m:=192) (z:=(-17568)) (w:=(-21846)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 5) 137409 192 (-8448) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 5) 137601 192 (-3970) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 5) 137793 192 (-1626) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 5) 137601 384 (-5596) := join (a:=137601) (n:=192) (m:=192) (z:=(-3970)) (w:=(-1626)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 5) 137409 576 (-14044) := join (a:=137409) (n:=192) (m:=384) (z:=(-8448)) (w:=(-5596)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 5) 137025 960 (-53458) := join (a:=137025) (n:=384) (m:=576) (z:=(-39414)) (w:=(-14044)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 5) 137985 192 (-6104) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 5) 138177 192 (-10540) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 5) 138369 192 (-12754) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 5) 138177 384 (-23294) := join (a:=138177) (n:=192) (m:=192) (z:=(-10540)) (w:=(-12754)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 5) 137985 576 (-29398) := join (a:=137985) (n:=192) (m:=384) (z:=(-6104)) (w:=(-23294)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 5) 138561 192 (-13249) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 5) 138753 192 (-19094) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 5) 138945 192 (-14589) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 5) 138753 384 (-33683) := join (a:=138753) (n:=192) (m:=192) (z:=(-19094)) (w:=(-14589)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 5) 138561 576 (-46932) := join (a:=138561) (n:=192) (m:=384) (z:=(-13249)) (w:=(-33683)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 5) 137985 1152 (-76330) := join (a:=137985) (n:=576) (m:=576) (z:=(-29398)) (w:=(-46932)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 5) 137025 2112 (-129788) := join (a:=137025) (n:=960) (m:=1152) (z:=(-53458)) (w:=(-76330)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 5) 135105 4032 (-246259) := join (a:=135105) (n:=1920) (m:=2112) (z:=(-116471)) (w:=(-129788)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 5) 131073 8064 (-1335959) := join (a:=131073) (n:=4032) (m:=4032) (z:=(-1089700)) (w:=(-246259)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 5) 139137 192 (-12094) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 5) 139329 192 (-7255) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 5) 139137 384 (-19349) := join (a:=139137) (n:=192) (m:=192) (z:=(-12094)) (w:=(-7255)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 5) 139521 192 (-7499) := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 5) 139713 192 3211 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 5) 139905 192 8459 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 5) 139713 384 11670 := join (a:=139713) (n:=192) (m:=192) (z:=3211) (w:=8459) s45_46 s46_47
private theorem s44_47 : Sum (candidate 5) 139521 576 4171 := join (a:=139521) (n:=192) (m:=384) (z:=(-7499)) (w:=11670) s44_45 s45_47
private theorem s42_47 : Sum (candidate 5) 139137 960 (-15178) := join (a:=139137) (n:=384) (m:=576) (z:=(-19349)) (w:=4171) s42_44 s44_47
private theorem s47_48 : Sum (candidate 5) 140097 192 10493 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 5) 140289 192 11222 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 5) 140097 384 21715 := join (a:=140097) (n:=192) (m:=192) (z:=10493) (w:=11222) s47_48 s48_49
private theorem s49_50 : Sum (candidate 5) 140481 192 9069 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 5) 140673 192 588 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 5) 140865 192 (-5485) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 5) 140673 384 (-4897) := join (a:=140673) (n:=192) (m:=192) (z:=588) (w:=(-5485)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 5) 140481 576 4172 := join (a:=140481) (n:=192) (m:=384) (z:=9069) (w:=(-4897)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 5) 140097 960 25887 := join (a:=140097) (n:=384) (m:=576) (z:=21715) (w:=4172) s47_49 s49_52
private theorem s42_52 : Sum (candidate 5) 139137 1920 10709 := join (a:=139137) (n:=960) (m:=960) (z:=(-15178)) (w:=25887) s42_47 s47_52
private theorem s52_53 : Sum (candidate 5) 141057 192 (-4135) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 5) 141249 192 (-9873) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 5) 141057 384 (-14008) := join (a:=141057) (n:=192) (m:=192) (z:=(-4135)) (w:=(-9873)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 5) 141441 192 (-21769) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 5) 141633 192 (-24048) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 5) 141825 192 (-29732) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 5) 141633 384 (-53780) := join (a:=141633) (n:=192) (m:=192) (z:=(-24048)) (w:=(-29732)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 5) 141441 576 (-75549) := join (a:=141441) (n:=192) (m:=384) (z:=(-21769)) (w:=(-53780)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 5) 141057 960 (-89557) := join (a:=141057) (n:=384) (m:=576) (z:=(-14008)) (w:=(-75549)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 5) 142017 192 (-32071) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 5) 142209 192 (-35352) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 5) 142401 192 (-35397) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 5) 142209 384 (-70749) := join (a:=142209) (n:=192) (m:=192) (z:=(-35352)) (w:=(-35397)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 5) 142017 576 (-102820) := join (a:=142017) (n:=192) (m:=384) (z:=(-32071)) (w:=(-70749)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 5) 142593 192 (-41059) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 5) 142785 192 (-42686) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 5) 142977 192 (-33476) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 5) 142785 384 (-76162) := join (a:=142785) (n:=192) (m:=192) (z:=(-42686)) (w:=(-33476)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 5) 142593 576 (-117221) := join (a:=142593) (n:=192) (m:=384) (z:=(-41059)) (w:=(-76162)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 5) 142017 1152 (-220041) := join (a:=142017) (n:=576) (m:=576) (z:=(-102820)) (w:=(-117221)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 5) 141057 2112 (-309598) := join (a:=141057) (n:=960) (m:=1152) (z:=(-89557)) (w:=(-220041)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 5) 139137 4032 (-298889) := join (a:=139137) (n:=1920) (m:=2112) (z:=10709) (w:=(-309598)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 5) 143169 192 (-19259) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 5) 143361 192 (-17561) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 5) 143169 384 (-36820) := join (a:=143169) (n:=192) (m:=192) (z:=(-19259)) (w:=(-17561)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 5) 143553 192 (-17049) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 5) 143745 192 (-22015) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 5) 143937 192 (-20438) := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 5) 143745 384 (-42453) := join (a:=143745) (n:=192) (m:=192) (z:=(-22015)) (w:=(-20438)) s66_67 s67_68
private theorem s65_68 : Sum (candidate 5) 143553 576 (-59502) := join (a:=143553) (n:=192) (m:=384) (z:=(-17049)) (w:=(-42453)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 5) 143169 960 (-96322) := join (a:=143169) (n:=384) (m:=576) (z:=(-36820)) (w:=(-59502)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 5) 144129 192 (-24404) := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 5) 144321 192 (-15977) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 5) 144513 192 (-20094) := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 5) 144321 384 (-36071) := join (a:=144321) (n:=192) (m:=192) (z:=(-15977)) (w:=(-20094)) s69_70 s70_71
private theorem s68_71 : Sum (candidate 5) 144129 576 (-60475) := join (a:=144129) (n:=192) (m:=384) (z:=(-24404)) (w:=(-36071)) s68_69 s69_71
private theorem s71_72 : Sum (candidate 5) 144705 192 (-23310) := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 5) 144897 192 (-17992) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 5) 145089 192 (-6453) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 5) 144897 384 (-24445) := join (a:=144897) (n:=192) (m:=192) (z:=(-17992)) (w:=(-6453)) s72_73 s73_74
private theorem s71_74 : Sum (candidate 5) 144705 576 (-47755) := join (a:=144705) (n:=192) (m:=384) (z:=(-23310)) (w:=(-24445)) s71_72 s72_74
private theorem s68_74 : Sum (candidate 5) 144129 1152 (-108230) := join (a:=144129) (n:=576) (m:=576) (z:=(-60475)) (w:=(-47755)) s68_71 s71_74
private theorem s63_74 : Sum (candidate 5) 143169 2112 (-204552) := join (a:=143169) (n:=960) (m:=1152) (z:=(-96322)) (w:=(-108230)) s63_68 s68_74
private theorem s74_75 : Sum (candidate 5) 145281 192 (-7838) := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 5) 145473 192 (-6496) := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 5) 145281 384 (-14334) := join (a:=145281) (n:=192) (m:=192) (z:=(-7838)) (w:=(-6496)) s74_75 s75_76
private theorem s76_77 : Sum (candidate 5) 145665 192 (-2316) := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 5) 145857 192 (-3992) := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 5) 146049 192 88 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 5) 145857 384 (-3904) := join (a:=145857) (n:=192) (m:=192) (z:=(-3992)) (w:=88) s77_78 s78_79
private theorem s76_79 : Sum (candidate 5) 145665 576 (-6220) := join (a:=145665) (n:=192) (m:=384) (z:=(-2316)) (w:=(-3904)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 5) 145281 960 (-20554) := join (a:=145281) (n:=384) (m:=576) (z:=(-14334)) (w:=(-6220)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 5) 146241 192 3374 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 5) 146433 192 1157 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 5) 146625 192 684 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 5) 146433 384 1841 := join (a:=146433) (n:=192) (m:=192) (z:=1157) (w:=684) s80_81 s81_82
private theorem s79_82 : Sum (candidate 5) 146241 576 5215 := join (a:=146241) (n:=192) (m:=384) (z:=3374) (w:=1841) s79_80 s80_82
private theorem s82_83 : Sum (candidate 5) 146817 192 44 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 5) 147009 192 1109 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 5) 147201 192 (-2337) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 5) 147009 384 (-1228) := join (a:=147009) (n:=192) (m:=192) (z:=1109) (w:=(-2337)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 5) 146817 576 (-1184) := join (a:=146817) (n:=192) (m:=384) (z:=44) (w:=(-1228)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 5) 146241 1152 4031 := join (a:=146241) (n:=576) (m:=576) (z:=5215) (w:=(-1184)) s79_82 s82_85
private theorem s74_85 : Sum (candidate 5) 145281 2112 (-16523) := join (a:=145281) (n:=960) (m:=1152) (z:=(-20554)) (w:=4031) s74_79 s79_85
private theorem s63_85 : Sum (candidate 5) 143169 4224 (-221075) := join (a:=143169) (n:=2112) (m:=2112) (z:=(-204552)) (w:=(-16523)) s63_74 s74_85
private theorem s42_85 : Sum (candidate 5) 139137 8256 (-519964) := join (a:=139137) (n:=4032) (m:=4224) (z:=(-298889)) (w:=(-221075)) s42_63 s63_85
private theorem s0_85 : Sum (candidate 5) 131073 16320 (-1855923) := join (a:=131073) (n:=8064) (m:=8256) (z:=(-1335959)) (w:=(-519964)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 5) 147393 192 (-4489) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 5) 147585 192 (-1094) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 5) 147393 384 (-5583) := join (a:=147393) (n:=192) (m:=192) (z:=(-4489)) (w:=(-1094)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 5) 147777 192 (-2077) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 5) 147969 192 (-6167) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 5) 148161 192 (-12026) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 5) 147969 384 (-18193) := join (a:=147969) (n:=192) (m:=192) (z:=(-6167)) (w:=(-12026)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 5) 147777 576 (-20270) := join (a:=147777) (n:=192) (m:=384) (z:=(-2077)) (w:=(-18193)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 5) 147393 960 (-25853) := join (a:=147393) (n:=384) (m:=576) (z:=(-5583)) (w:=(-20270)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 5) 148353 192 (-16199) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 5) 148545 192 (-19504) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 5) 148353 384 (-35703) := join (a:=148353) (n:=192) (m:=192) (z:=(-16199)) (w:=(-19504)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 5) 148737 192 (-23270) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 5) 148929 192 (-17652) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 5) 149121 192 (-12920) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 5) 148929 384 (-30572) := join (a:=148929) (n:=192) (m:=192) (z:=(-17652)) (w:=(-12920)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 5) 148737 576 (-53842) := join (a:=148737) (n:=192) (m:=384) (z:=(-23270)) (w:=(-30572)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 5) 148353 960 (-89545) := join (a:=148353) (n:=384) (m:=576) (z:=(-35703)) (w:=(-53842)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 5) 147393 1920 (-115398) := join (a:=147393) (n:=960) (m:=960) (z:=(-25853)) (w:=(-89545)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 5) 149313 192 (-5500) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 5) 149505 192 (-6619) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 5) 149313 384 (-12119) := join (a:=149313) (n:=192) (m:=192) (z:=(-5500)) (w:=(-6619)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 5) 149697 192 (-3776) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 5) 149889 192 (-5674) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 5) 150081 192 905 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 5) 149889 384 (-4769) := join (a:=149889) (n:=192) (m:=192) (z:=(-5674)) (w:=905) s98_99 s99_100
private theorem s97_100 : Sum (candidate 5) 149697 576 (-8545) := join (a:=149697) (n:=192) (m:=384) (z:=(-3776)) (w:=(-4769)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 5) 149313 960 (-20664) := join (a:=149313) (n:=384) (m:=576) (z:=(-12119)) (w:=(-8545)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 5) 150273 192 (-6212) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 5) 150465 192 (-15873) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 5) 150657 192 (-24385) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 5) 150465 384 (-40258) := join (a:=150465) (n:=192) (m:=192) (z:=(-15873)) (w:=(-24385)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 5) 150273 576 (-46470) := join (a:=150273) (n:=192) (m:=384) (z:=(-6212)) (w:=(-40258)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 5) 150849 192 (-26104) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 5) 151041 192 (-26443) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 5) 151233 192 (-15774) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 5) 151041 384 (-42217) := join (a:=151041) (n:=192) (m:=192) (z:=(-26443)) (w:=(-15774)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 5) 150849 576 (-68321) := join (a:=150849) (n:=192) (m:=384) (z:=(-26104)) (w:=(-42217)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 5) 150273 1152 (-114791) := join (a:=150273) (n:=576) (m:=576) (z:=(-46470)) (w:=(-68321)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 5) 149313 2112 (-135455) := join (a:=149313) (n:=960) (m:=1152) (z:=(-20664)) (w:=(-114791)) s95_100 s100_106
private theorem s85_106 : Sum (candidate 5) 147393 4032 (-250853) := join (a:=147393) (n:=1920) (m:=2112) (z:=(-115398)) (w:=(-135455)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 5) 151425 192 (-20182) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 5) 151617 192 (-27051) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 5) 151425 384 (-47233) := join (a:=151425) (n:=192) (m:=192) (z:=(-20182)) (w:=(-27051)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 5) 151809 192 (-25182) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 5) 152001 192 (-20779) := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 5) 152193 192 (-13771) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 5) 152001 384 (-34550) := join (a:=152001) (n:=192) (m:=192) (z:=(-20779)) (w:=(-13771)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 5) 151809 576 (-59732) := join (a:=151809) (n:=192) (m:=384) (z:=(-25182)) (w:=(-34550)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 5) 151425 960 (-106965) := join (a:=151425) (n:=384) (m:=576) (z:=(-47233)) (w:=(-59732)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 5) 152385 192 (-17924) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 5) 152577 192 (-16300) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 5) 152769 192 (-15579) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 5) 152577 384 (-31879) := join (a:=152577) (n:=192) (m:=192) (z:=(-16300)) (w:=(-15579)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 5) 152385 576 (-49803) := join (a:=152385) (n:=192) (m:=384) (z:=(-17924)) (w:=(-31879)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 5) 152961 192 (-19706) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 5) 153153 192 (-22855) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 5) 153345 192 (-22124) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 5) 153153 384 (-44979) := join (a:=153153) (n:=192) (m:=192) (z:=(-22855)) (w:=(-22124)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 5) 152961 576 (-64685) := join (a:=152961) (n:=192) (m:=384) (z:=(-19706)) (w:=(-44979)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 5) 152385 1152 (-114488) := join (a:=152385) (n:=576) (m:=576) (z:=(-49803)) (w:=(-64685)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 5) 151425 2112 (-221453) := join (a:=151425) (n:=960) (m:=1152) (z:=(-106965)) (w:=(-114488)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 5) 153537 192 (-18464) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 5) 153729 192 (-17347) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 5) 153537 384 (-35811) := join (a:=153537) (n:=192) (m:=192) (z:=(-18464)) (w:=(-17347)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 5) 153921 192 (-23987) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 5) 154113 192 (-22386) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 5) 154305 192 (-24471) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 5) 154113 384 (-46857) := join (a:=154113) (n:=192) (m:=192) (z:=(-22386)) (w:=(-24471)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 5) 153921 576 (-70844) := join (a:=153921) (n:=192) (m:=384) (z:=(-23987)) (w:=(-46857)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 5) 153537 960 (-106655) := join (a:=153537) (n:=384) (m:=576) (z:=(-35811)) (w:=(-70844)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 5) 154497 192 (-30185) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 5) 154689 192 (-33968) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 5) 154881 192 (-32159) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 5) 154689 384 (-66127) := join (a:=154689) (n:=192) (m:=192) (z:=(-33968)) (w:=(-32159)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 5) 154497 576 (-96312) := join (a:=154497) (n:=192) (m:=384) (z:=(-30185)) (w:=(-66127)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 5) 155073 192 (-36473) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 5) 155265 192 (-39420) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 5) 155457 192 (-40077) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 5) 155265 384 (-79497) := join (a:=155265) (n:=192) (m:=192) (z:=(-39420)) (w:=(-40077)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 5) 155073 576 (-115970) := join (a:=155073) (n:=192) (m:=384) (z:=(-36473)) (w:=(-79497)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 5) 154497 1152 (-212282) := join (a:=154497) (n:=576) (m:=576) (z:=(-96312)) (w:=(-115970)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 5) 153537 2112 (-318937) := join (a:=153537) (n:=960) (m:=1152) (z:=(-106655)) (w:=(-212282)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 5) 151425 4224 (-540390) := join (a:=151425) (n:=2112) (m:=2112) (z:=(-221453)) (w:=(-318937)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 5) 147393 8256 (-791243) := join (a:=147393) (n:=4032) (m:=4224) (z:=(-250853)) (w:=(-540390)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 5) 155649 192 (-32107) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 5) 155841 192 (-32174) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 5) 155649 384 (-64281) := join (a:=155649) (n:=192) (m:=192) (z:=(-32107)) (w:=(-32174)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 5) 156033 192 (-29999) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 5) 156225 192 (-29807) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 5) 156417 192 (-24324) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 5) 156225 384 (-54131) := join (a:=156225) (n:=192) (m:=192) (z:=(-29807)) (w:=(-24324)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 5) 156033 576 (-84130) := join (a:=156033) (n:=192) (m:=384) (z:=(-29999)) (w:=(-54131)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 5) 155649 960 (-148411) := join (a:=155649) (n:=384) (m:=576) (z:=(-64281)) (w:=(-84130)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 5) 156609 192 (-19680) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 5) 156801 192 (-26772) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 5) 156609 384 (-46452) := join (a:=156609) (n:=192) (m:=192) (z:=(-19680)) (w:=(-26772)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 5) 156993 192 (-30786) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 5) 157185 192 (-34650) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 5) 157377 192 (-36292) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 5) 157185 384 (-70942) := join (a:=157185) (n:=192) (m:=192) (z:=(-34650)) (w:=(-36292)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 5) 156993 576 (-101728) := join (a:=156993) (n:=192) (m:=384) (z:=(-30786)) (w:=(-70942)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 5) 156609 960 (-148180) := join (a:=156609) (n:=384) (m:=576) (z:=(-46452)) (w:=(-101728)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 5) 155649 1920 (-296591) := join (a:=155649) (n:=960) (m:=960) (z:=(-148411)) (w:=(-148180)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 5) 157569 192 (-40807) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 5) 157761 192 (-38419) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 5) 157569 384 (-79226) := join (a:=157569) (n:=192) (m:=192) (z:=(-40807)) (w:=(-38419)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 5) 157953 192 (-27628) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 5) 158145 192 (-26630) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 5) 158337 192 (-30631) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 5) 158145 384 (-57261) := join (a:=158145) (n:=192) (m:=192) (z:=(-26630)) (w:=(-30631)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 5) 157953 576 (-84889) := join (a:=157953) (n:=192) (m:=384) (z:=(-27628)) (w:=(-57261)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 5) 157569 960 (-164115) := join (a:=157569) (n:=384) (m:=576) (z:=(-79226)) (w:=(-84889)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 5) 158529 192 (-24983) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 5) 158721 192 (-17849) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 5) 158913 192 (-16411) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 5) 158721 384 (-34260) := join (a:=158721) (n:=192) (m:=192) (z:=(-17849)) (w:=(-16411)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 5) 158529 576 (-59243) := join (a:=158529) (n:=192) (m:=384) (z:=(-24983)) (w:=(-34260)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 5) 159105 192 (-13169) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 5) 159297 192 (-10541) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 5) 159489 192 (-9359) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 5) 159297 384 (-19900) := join (a:=159297) (n:=192) (m:=192) (z:=(-10541)) (w:=(-9359)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 5) 159105 576 (-33069) := join (a:=159105) (n:=192) (m:=384) (z:=(-13169)) (w:=(-19900)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 5) 158529 1152 (-92312) := join (a:=158529) (n:=576) (m:=576) (z:=(-59243)) (w:=(-33069)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 5) 157569 2112 (-256427) := join (a:=157569) (n:=960) (m:=1152) (z:=(-164115)) (w:=(-92312)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 5) 155649 4032 (-553018) := join (a:=155649) (n:=1920) (m:=2112) (z:=(-296591)) (w:=(-256427)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 5) 159681 192 (-6453) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 5) 159873 192 (-3344) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 5) 159681 384 (-9797) := join (a:=159681) (n:=192) (m:=192) (z:=(-6453)) (w:=(-3344)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 5) 160065 192 599 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 5) 160257 192 163 := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 5) 160449 192 8214 := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 5) 160257 384 8377 := join (a:=160257) (n:=192) (m:=192) (z:=163) (w:=8214) s152_153 s153_154
private theorem s151_154 : Sum (candidate 5) 160065 576 8976 := join (a:=160065) (n:=192) (m:=384) (z:=599) (w:=8377) s151_152 s152_154
private theorem s149_154 : Sum (candidate 5) 159681 960 (-821) := join (a:=159681) (n:=384) (m:=576) (z:=(-9797)) (w:=8976) s149_151 s151_154
private theorem s154_155 : Sum (candidate 5) 160641 192 8496 := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 5) 160833 192 11429 := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 5) 161025 192 8554 := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 5) 160833 384 19983 := join (a:=160833) (n:=192) (m:=192) (z:=11429) (w:=8554) s155_156 s156_157
private theorem s154_157 : Sum (candidate 5) 160641 576 28479 := join (a:=160641) (n:=192) (m:=384) (z:=8496) (w:=19983) s154_155 s155_157
private theorem s157_158 : Sum (candidate 5) 161217 192 5557 := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 5) 161409 192 12788 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 5) 161601 192 14445 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 5) 161409 384 27233 := join (a:=161409) (n:=192) (m:=192) (z:=12788) (w:=14445) s158_159 s159_160
private theorem s157_160 : Sum (candidate 5) 161217 576 32790 := join (a:=161217) (n:=192) (m:=384) (z:=5557) (w:=27233) s157_158 s158_160
private theorem s154_160 : Sum (candidate 5) 160641 1152 61269 := join (a:=160641) (n:=576) (m:=576) (z:=28479) (w:=32790) s154_157 s157_160
private theorem s149_160 : Sum (candidate 5) 159681 2112 60448 := join (a:=159681) (n:=960) (m:=1152) (z:=(-821)) (w:=61269) s149_154 s154_160
private theorem s160_161 : Sum (candidate 5) 161793 192 10277 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 5) 161985 192 (-4168) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 5) 161793 384 6109 := join (a:=161793) (n:=192) (m:=192) (z:=10277) (w:=(-4168)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 5) 162177 192 (-16266) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 5) 162369 192 (-14485) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 5) 162561 192 (-12459) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 5) 162369 384 (-26944) := join (a:=162369) (n:=192) (m:=192) (z:=(-14485)) (w:=(-12459)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 5) 162177 576 (-43210) := join (a:=162177) (n:=192) (m:=384) (z:=(-16266)) (w:=(-26944)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 5) 161793 960 (-37101) := join (a:=161793) (n:=384) (m:=576) (z:=6109) (w:=(-43210)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 5) 162753 192 (-10119) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 5) 162945 192 (-17708) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 5) 163137 192 (-10413) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 5) 162945 384 (-28121) := join (a:=162945) (n:=192) (m:=192) (z:=(-17708)) (w:=(-10413)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 5) 162753 576 (-38240) := join (a:=162753) (n:=192) (m:=384) (z:=(-10119)) (w:=(-28121)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 5) 163329 192 (-9941) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 5) 163521 192 (-14664) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 5) 163713 128 (-14478) := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 5) 163521 320 (-29142) := join (a:=163521) (n:=192) (m:=128) (z:=(-14664)) (w:=(-14478)) s169_170 s170_171
private theorem s168_171 : Sum (candidate 5) 163329 512 (-39083) := join (a:=163329) (n:=192) (m:=320) (z:=(-9941)) (w:=(-29142)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 5) 162753 1088 (-77323) := join (a:=162753) (n:=576) (m:=512) (z:=(-38240)) (w:=(-39083)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 5) 161793 2048 (-114424) := join (a:=161793) (n:=960) (m:=1088) (z:=(-37101)) (w:=(-77323)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 5) 159681 4160 (-53976) := join (a:=159681) (n:=2112) (m:=2048) (z:=60448) (w:=(-114424)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 5) 155649 8192 (-606994) := join (a:=155649) (n:=4032) (m:=4160) (z:=(-553018)) (w:=(-53976)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 5) 147393 16448 (-1398237) := join (a:=147393) (n:=8256) (m:=8192) (z:=(-791243)) (w:=(-606994)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 5) 131073 32768 (-3254160) := join (a:=131073) (n:=16320) (m:=16448) (z:=(-1855923)) (w:=(-1398237)) s0_85 s85_171
public theorem bound : Sum (candidate 5) 131073 32768 (-3254160) := s0_171
end ButheNumeric.Rect.RectHead5Part04
