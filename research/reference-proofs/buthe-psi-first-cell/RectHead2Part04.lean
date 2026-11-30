module
public import RectOps
namespace ButheNumeric.Rect.RectHead2Part04
private theorem s0_1 : Sum (candidate 2) 131073 192 30069 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 2) 131265 192 35432 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 2) 131073 384 65501 := join (a:=131073) (n:=192) (m:=192) (z:=30069) (w:=35432) s0_1 s1_2
private theorem s2_3 : Sum (candidate 2) 131457 192 32590 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 2) 131649 192 33251 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 2) 131841 192 32583 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 2) 131649 384 65834 := join (a:=131649) (n:=192) (m:=192) (z:=33251) (w:=32583) s3_4 s4_5
private theorem s2_5 : Sum (candidate 2) 131457 576 98424 := join (a:=131457) (n:=192) (m:=384) (z:=32590) (w:=65834) s2_3 s3_5
private theorem s0_5 : Sum (candidate 2) 131073 960 163925 := join (a:=131073) (n:=384) (m:=576) (z:=65501) (w:=98424) s0_2 s2_5
private theorem s5_6 : Sum (candidate 2) 132033 192 34669 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 2) 132225 192 26582 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 2) 132033 384 61251 := join (a:=132033) (n:=192) (m:=192) (z:=34669) (w:=26582) s5_6 s6_7
private theorem s7_8 : Sum (candidate 2) 132417 192 24987 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 2) 132609 192 12224 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 2) 132801 192 (-277) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 2) 132609 384 11947 := join (a:=132609) (n:=192) (m:=192) (z:=12224) (w:=(-277)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 2) 132417 576 36934 := join (a:=132417) (n:=192) (m:=384) (z:=24987) (w:=11947) s7_8 s8_10
private theorem s5_10 : Sum (candidate 2) 132033 960 98185 := join (a:=132033) (n:=384) (m:=576) (z:=61251) (w:=36934) s5_7 s7_10
private theorem s0_10 : Sum (candidate 2) 131073 1920 262110 := join (a:=131073) (n:=960) (m:=960) (z:=163925) (w:=98185) s0_5 s5_10
private theorem s10_11 : Sum (candidate 2) 132993 192 (-19012) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 2) 133185 192 (-27226) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 2) 132993 384 (-46238) := join (a:=132993) (n:=192) (m:=192) (z:=(-19012)) (w:=(-27226)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 2) 133377 192 (-18537) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 2) 133569 192 (-24640) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 2) 133761 192 (-31983) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 2) 133569 384 (-56623) := join (a:=133569) (n:=192) (m:=192) (z:=(-24640)) (w:=(-31983)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 2) 133377 576 (-75160) := join (a:=133377) (n:=192) (m:=384) (z:=(-18537)) (w:=(-56623)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 2) 132993 960 (-121398) := join (a:=132993) (n:=384) (m:=576) (z:=(-46238)) (w:=(-75160)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 2) 133953 192 (-30753) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 2) 134145 192 (-14112) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 2) 134337 192 (-2936) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 2) 134145 384 (-17048) := join (a:=134145) (n:=192) (m:=192) (z:=(-14112)) (w:=(-2936)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 2) 133953 576 (-47801) := join (a:=133953) (n:=192) (m:=384) (z:=(-30753)) (w:=(-17048)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 2) 134529 192 (-3977) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 2) 134721 192 (-6014) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 2) 134913 192 (-9963) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 2) 134721 384 (-15977) := join (a:=134721) (n:=192) (m:=192) (z:=(-6014)) (w:=(-9963)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 2) 134529 576 (-19954) := join (a:=134529) (n:=192) (m:=384) (z:=(-3977)) (w:=(-15977)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 2) 133953 1152 (-67755) := join (a:=133953) (n:=576) (m:=576) (z:=(-47801)) (w:=(-19954)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 2) 132993 2112 (-189153) := join (a:=132993) (n:=960) (m:=1152) (z:=(-121398)) (w:=(-67755)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 2) 131073 4032 72957 := join (a:=131073) (n:=1920) (m:=2112) (z:=262110) (w:=(-189153)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 2) 135105 192 7206 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 2) 135297 192 6903 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 2) 135105 384 14109 := join (a:=135105) (n:=192) (m:=192) (z:=7206) (w:=6903) s21_22 s22_23
private theorem s23_24 : Sum (candidate 2) 135489 192 7174 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 2) 135681 192 7200 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 2) 135873 192 18360 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 2) 135681 384 25560 := join (a:=135681) (n:=192) (m:=192) (z:=7200) (w:=18360) s24_25 s25_26
private theorem s23_26 : Sum (candidate 2) 135489 576 32734 := join (a:=135489) (n:=192) (m:=384) (z:=7174) (w:=25560) s23_24 s24_26
private theorem s21_26 : Sum (candidate 2) 135105 960 46843 := join (a:=135105) (n:=384) (m:=576) (z:=14109) (w:=32734) s21_23 s23_26
private theorem s26_27 : Sum (candidate 2) 136065 192 28091 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 2) 136257 192 33786 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 2) 136065 384 61877 := join (a:=136065) (n:=192) (m:=192) (z:=28091) (w:=33786) s26_27 s27_28
private theorem s28_29 : Sum (candidate 2) 136449 192 43118 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 2) 136641 192 35331 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 2) 136833 192 31211 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 2) 136641 384 66542 := join (a:=136641) (n:=192) (m:=192) (z:=35331) (w:=31211) s29_30 s30_31
private theorem s28_31 : Sum (candidate 2) 136449 576 109660 := join (a:=136449) (n:=192) (m:=384) (z:=43118) (w:=66542) s28_29 s29_31
private theorem s26_31 : Sum (candidate 2) 136065 960 171537 := join (a:=136065) (n:=384) (m:=576) (z:=61877) (w:=109660) s26_28 s28_31
private theorem s21_31 : Sum (candidate 2) 135105 1920 218380 := join (a:=135105) (n:=960) (m:=960) (z:=46843) (w:=171537) s21_26 s26_31
private theorem s31_32 : Sum (candidate 2) 137025 192 11825 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 2) 137217 192 1409 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 2) 137025 384 13234 := join (a:=137025) (n:=192) (m:=192) (z:=11825) (w:=1409) s31_32 s32_33
private theorem s33_34 : Sum (candidate 2) 137409 192 692 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 2) 137601 192 (-6478) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 2) 137793 192 (-3975) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 2) 137601 384 (-10453) := join (a:=137601) (n:=192) (m:=192) (z:=(-6478)) (w:=(-3975)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 2) 137409 576 (-9761) := join (a:=137409) (n:=192) (m:=384) (z:=692) (w:=(-10453)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 2) 137025 960 3473 := join (a:=137025) (n:=384) (m:=576) (z:=13234) (w:=(-9761)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 2) 137985 192 4340 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 2) 138177 192 5517 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 2) 138369 192 20351 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 2) 138177 384 25868 := join (a:=138177) (n:=192) (m:=192) (z:=5517) (w:=20351) s37_38 s38_39
private theorem s36_39 : Sum (candidate 2) 137985 576 30208 := join (a:=137985) (n:=192) (m:=384) (z:=4340) (w:=25868) s36_37 s37_39
private theorem s39_40 : Sum (candidate 2) 138561 192 28535 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 2) 138753 192 34776 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 2) 138945 192 34420 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 2) 138753 384 69196 := join (a:=138753) (n:=192) (m:=192) (z:=34776) (w:=34420) s40_41 s41_42
private theorem s39_42 : Sum (candidate 2) 138561 576 97731 := join (a:=138561) (n:=192) (m:=384) (z:=28535) (w:=69196) s39_40 s40_42
private theorem s36_42 : Sum (candidate 2) 137985 1152 127939 := join (a:=137985) (n:=576) (m:=576) (z:=30208) (w:=97731) s36_39 s39_42
private theorem s31_42 : Sum (candidate 2) 137025 2112 131412 := join (a:=137025) (n:=960) (m:=1152) (z:=3473) (w:=127939) s31_36 s36_42
private theorem s21_42 : Sum (candidate 2) 135105 4032 349792 := join (a:=135105) (n:=1920) (m:=2112) (z:=218380) (w:=131412) s21_31 s31_42
private theorem s0_42 : Sum (candidate 2) 131073 8064 422749 := join (a:=131073) (n:=4032) (m:=4032) (z:=72957) (w:=349792) s0_21 s21_42
private theorem s42_43 : Sum (candidate 2) 139137 192 30755 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 2) 139329 192 35092 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 2) 139137 384 65847 := join (a:=139137) (n:=192) (m:=192) (z:=30755) (w:=35092) s42_43 s43_44
private theorem s44_45 : Sum (candidate 2) 139521 192 38019 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 2) 139713 192 37278 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 2) 139905 192 34987 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 2) 139713 384 72265 := join (a:=139713) (n:=192) (m:=192) (z:=37278) (w:=34987) s45_46 s46_47
private theorem s44_47 : Sum (candidate 2) 139521 576 110284 := join (a:=139521) (n:=192) (m:=384) (z:=38019) (w:=72265) s44_45 s45_47
private theorem s42_47 : Sum (candidate 2) 139137 960 176131 := join (a:=139137) (n:=384) (m:=576) (z:=65847) (w:=110284) s42_44 s44_47
private theorem s47_48 : Sum (candidate 2) 140097 192 48041 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 2) 140289 192 41859 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 2) 140097 384 89900 := join (a:=140097) (n:=192) (m:=192) (z:=48041) (w:=41859) s47_48 s48_49
private theorem s49_50 : Sum (candidate 2) 140481 192 36949 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 2) 140673 192 46724 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 2) 140865 192 31720 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 2) 140673 384 78444 := join (a:=140673) (n:=192) (m:=192) (z:=46724) (w:=31720) s50_51 s51_52
private theorem s49_52 : Sum (candidate 2) 140481 576 115393 := join (a:=140481) (n:=192) (m:=384) (z:=36949) (w:=78444) s49_50 s50_52
private theorem s47_52 : Sum (candidate 2) 140097 960 205293 := join (a:=140097) (n:=384) (m:=576) (z:=89900) (w:=115393) s47_49 s49_52
private theorem s42_52 : Sum (candidate 2) 139137 1920 381424 := join (a:=139137) (n:=960) (m:=960) (z:=176131) (w:=205293) s42_47 s47_52
private theorem s52_53 : Sum (candidate 2) 141057 192 18872 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 2) 141249 192 4703 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 2) 141057 384 23575 := join (a:=141057) (n:=192) (m:=192) (z:=18872) (w:=4703) s52_53 s53_54
private theorem s54_55 : Sum (candidate 2) 141441 192 (-4382) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 2) 141633 192 (-10615) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 2) 141825 192 (-27036) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 2) 141633 384 (-37651) := join (a:=141633) (n:=192) (m:=192) (z:=(-10615)) (w:=(-27036)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 2) 141441 576 (-42033) := join (a:=141441) (n:=192) (m:=384) (z:=(-4382)) (w:=(-37651)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 2) 141057 960 (-18458) := join (a:=141057) (n:=384) (m:=576) (z:=23575) (w:=(-42033)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 2) 142017 192 (-17762) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 2) 142209 192 (-11393) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 2) 142401 192 (-6235) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 2) 142209 384 (-17628) := join (a:=142209) (n:=192) (m:=192) (z:=(-11393)) (w:=(-6235)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 2) 142017 576 (-35390) := join (a:=142017) (n:=192) (m:=384) (z:=(-17762)) (w:=(-17628)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 2) 142593 192 (-17119) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 2) 142785 192 (-23952) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 2) 142977 192 (-39789) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 2) 142785 384 (-63741) := join (a:=142785) (n:=192) (m:=192) (z:=(-23952)) (w:=(-39789)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 2) 142593 576 (-80860) := join (a:=142593) (n:=192) (m:=384) (z:=(-17119)) (w:=(-63741)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 2) 142017 1152 (-116250) := join (a:=142017) (n:=576) (m:=576) (z:=(-35390)) (w:=(-80860)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 2) 141057 2112 (-134708) := join (a:=141057) (n:=960) (m:=1152) (z:=(-18458)) (w:=(-116250)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 2) 139137 4032 246716 := join (a:=139137) (n:=1920) (m:=2112) (z:=381424) (w:=(-134708)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 2) 143169 192 (-45966) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 2) 143361 192 (-53744) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 2) 143169 384 (-99710) := join (a:=143169) (n:=192) (m:=192) (z:=(-45966)) (w:=(-53744)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 2) 143553 192 (-71236) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 2) 143745 192 (-89487) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 2) 143937 192 (-90633) := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 2) 143745 384 (-180120) := join (a:=143745) (n:=192) (m:=192) (z:=(-89487)) (w:=(-90633)) s66_67 s67_68
private theorem s65_68 : Sum (candidate 2) 143553 576 (-251356) := join (a:=143553) (n:=192) (m:=384) (z:=(-71236)) (w:=(-180120)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 2) 143169 960 (-351066) := join (a:=143169) (n:=384) (m:=576) (z:=(-99710)) (w:=(-251356)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 2) 144129 192 (-98218) := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 2) 144321 192 (-92722) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 2) 144513 192 (-99670) := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 2) 144321 384 (-192392) := join (a:=144321) (n:=192) (m:=192) (z:=(-92722)) (w:=(-99670)) s69_70 s70_71
private theorem s68_71 : Sum (candidate 2) 144129 576 (-290610) := join (a:=144129) (n:=192) (m:=384) (z:=(-98218)) (w:=(-192392)) s68_69 s69_71
private theorem s71_72 : Sum (candidate 2) 144705 192 (-98433) := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 2) 144897 192 (-104031) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 2) 145089 192 (-97250) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 2) 144897 384 (-201281) := join (a:=144897) (n:=192) (m:=192) (z:=(-104031)) (w:=(-97250)) s72_73 s73_74
private theorem s71_74 : Sum (candidate 2) 144705 576 (-299714) := join (a:=144705) (n:=192) (m:=384) (z:=(-98433)) (w:=(-201281)) s71_72 s72_74
private theorem s68_74 : Sum (candidate 2) 144129 1152 (-590324) := join (a:=144129) (n:=576) (m:=576) (z:=(-290610)) (w:=(-299714)) s68_71 s71_74
private theorem s63_74 : Sum (candidate 2) 143169 2112 (-941390) := join (a:=143169) (n:=960) (m:=1152) (z:=(-351066)) (w:=(-590324)) s63_68 s68_74
private theorem s74_75 : Sum (candidate 2) 145281 192 (-93315) := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 2) 145473 192 (-77520) := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 2) 145281 384 (-170835) := join (a:=145281) (n:=192) (m:=192) (z:=(-93315)) (w:=(-77520)) s74_75 s75_76
private theorem s76_77 : Sum (candidate 2) 145665 192 (-75554) := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 2) 145857 192 (-75980) := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 2) 146049 192 (-67471) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 2) 145857 384 (-143451) := join (a:=145857) (n:=192) (m:=192) (z:=(-75980)) (w:=(-67471)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 2) 145665 576 (-219005) := join (a:=145665) (n:=192) (m:=384) (z:=(-75554)) (w:=(-143451)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 2) 145281 960 (-389840) := join (a:=145281) (n:=384) (m:=576) (z:=(-170835)) (w:=(-219005)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 2) 146241 192 (-66258) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 2) 146433 192 (-59155) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 2) 146625 192 (-49549) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 2) 146433 384 (-108704) := join (a:=146433) (n:=192) (m:=192) (z:=(-59155)) (w:=(-49549)) s80_81 s81_82
private theorem s79_82 : Sum (candidate 2) 146241 576 (-174962) := join (a:=146241) (n:=192) (m:=384) (z:=(-66258)) (w:=(-108704)) s79_80 s80_82
private theorem s82_83 : Sum (candidate 2) 146817 192 (-56839) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 2) 147009 192 (-63309) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 2) 147201 192 (-68750) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 2) 147009 384 (-132059) := join (a:=147009) (n:=192) (m:=192) (z:=(-63309)) (w:=(-68750)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 2) 146817 576 (-188898) := join (a:=146817) (n:=192) (m:=384) (z:=(-56839)) (w:=(-132059)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 2) 146241 1152 (-363860) := join (a:=146241) (n:=576) (m:=576) (z:=(-174962)) (w:=(-188898)) s79_82 s82_85
private theorem s74_85 : Sum (candidate 2) 145281 2112 (-753700) := join (a:=145281) (n:=960) (m:=1152) (z:=(-389840)) (w:=(-363860)) s74_79 s79_85
private theorem s63_85 : Sum (candidate 2) 143169 4224 (-1695090) := join (a:=143169) (n:=2112) (m:=2112) (z:=(-941390)) (w:=(-753700)) s63_74 s74_85
private theorem s42_85 : Sum (candidate 2) 139137 8256 (-1448374) := join (a:=139137) (n:=4032) (m:=4224) (z:=246716) (w:=(-1695090)) s42_63 s63_85
private theorem s0_85 : Sum (candidate 2) 131073 16320 (-1025625) := join (a:=131073) (n:=8064) (m:=8256) (z:=422749) (w:=(-1448374)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 2) 147393 192 (-76562) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 2) 147585 192 (-70392) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 2) 147393 384 (-146954) := join (a:=147393) (n:=192) (m:=192) (z:=(-76562)) (w:=(-70392)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 2) 147777 192 (-61878) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 2) 147969 192 (-60711) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 2) 148161 192 (-57118) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 2) 147969 384 (-117829) := join (a:=147969) (n:=192) (m:=192) (z:=(-60711)) (w:=(-57118)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 2) 147777 576 (-179707) := join (a:=147777) (n:=192) (m:=384) (z:=(-61878)) (w:=(-117829)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 2) 147393 960 (-326661) := join (a:=147393) (n:=384) (m:=576) (z:=(-146954)) (w:=(-179707)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 2) 148353 192 (-54084) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 2) 148545 192 (-36367) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 2) 148353 384 (-90451) := join (a:=148353) (n:=192) (m:=192) (z:=(-54084)) (w:=(-36367)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 2) 148737 192 (-45270) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 2) 148929 192 (-54436) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 2) 149121 192 (-64413) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 2) 148929 384 (-118849) := join (a:=148929) (n:=192) (m:=192) (z:=(-54436)) (w:=(-64413)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 2) 148737 576 (-164119) := join (a:=148737) (n:=192) (m:=384) (z:=(-45270)) (w:=(-118849)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 2) 148353 960 (-254570) := join (a:=148353) (n:=384) (m:=576) (z:=(-90451)) (w:=(-164119)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 2) 147393 1920 (-581231) := join (a:=147393) (n:=960) (m:=960) (z:=(-326661)) (w:=(-254570)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 2) 149313 192 (-65437) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 2) 149505 192 (-73128) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 2) 149313 384 (-138565) := join (a:=149313) (n:=192) (m:=192) (z:=(-65437)) (w:=(-73128)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 2) 149697 192 (-61222) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 2) 149889 192 (-71101) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 2) 150081 192 (-80508) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 2) 149889 384 (-151609) := join (a:=149889) (n:=192) (m:=192) (z:=(-71101)) (w:=(-80508)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 2) 149697 576 (-212831) := join (a:=149697) (n:=192) (m:=384) (z:=(-61222)) (w:=(-151609)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 2) 149313 960 (-351396) := join (a:=149313) (n:=384) (m:=576) (z:=(-138565)) (w:=(-212831)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 2) 150273 192 (-84480) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 2) 150465 192 (-83285) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 2) 150657 192 (-91126) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 2) 150465 384 (-174411) := join (a:=150465) (n:=192) (m:=192) (z:=(-83285)) (w:=(-91126)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 2) 150273 576 (-258891) := join (a:=150273) (n:=192) (m:=384) (z:=(-84480)) (w:=(-174411)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 2) 150849 192 (-98961) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 2) 151041 192 (-106938) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 2) 151233 192 (-102330) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 2) 151041 384 (-209268) := join (a:=151041) (n:=192) (m:=192) (z:=(-106938)) (w:=(-102330)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 2) 150849 576 (-308229) := join (a:=150849) (n:=192) (m:=384) (z:=(-98961)) (w:=(-209268)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 2) 150273 1152 (-567120) := join (a:=150273) (n:=576) (m:=576) (z:=(-258891)) (w:=(-308229)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 2) 149313 2112 (-918516) := join (a:=149313) (n:=960) (m:=1152) (z:=(-351396)) (w:=(-567120)) s95_100 s100_106
private theorem s85_106 : Sum (candidate 2) 147393 4032 (-1499747) := join (a:=147393) (n:=1920) (m:=2112) (z:=(-581231)) (w:=(-918516)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 2) 151425 192 (-108752) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 2) 151617 192 (-118046) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 2) 151425 384 (-226798) := join (a:=151425) (n:=192) (m:=192) (z:=(-108752)) (w:=(-118046)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 2) 151809 192 (-117881) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 2) 152001 192 (-108832) := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 2) 152193 192 (-111531) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 2) 152001 384 (-220363) := join (a:=152001) (n:=192) (m:=192) (z:=(-108832)) (w:=(-111531)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 2) 151809 576 (-338244) := join (a:=151809) (n:=192) (m:=384) (z:=(-117881)) (w:=(-220363)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 2) 151425 960 (-565042) := join (a:=151425) (n:=384) (m:=576) (z:=(-226798)) (w:=(-338244)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 2) 152385 192 (-116297) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 2) 152577 192 (-106050) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 2) 152769 192 (-107678) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 2) 152577 384 (-213728) := join (a:=152577) (n:=192) (m:=192) (z:=(-106050)) (w:=(-107678)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 2) 152385 576 (-330025) := join (a:=152385) (n:=192) (m:=384) (z:=(-116297)) (w:=(-213728)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 2) 152961 192 (-109780) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 2) 153153 192 (-118926) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 2) 153345 192 (-114295) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 2) 153153 384 (-233221) := join (a:=153153) (n:=192) (m:=192) (z:=(-118926)) (w:=(-114295)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 2) 152961 576 (-343001) := join (a:=152961) (n:=192) (m:=384) (z:=(-109780)) (w:=(-233221)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 2) 152385 1152 (-673026) := join (a:=152385) (n:=576) (m:=576) (z:=(-330025)) (w:=(-343001)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 2) 151425 2112 (-1238068) := join (a:=151425) (n:=960) (m:=1152) (z:=(-565042)) (w:=(-673026)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 2) 153537 192 (-120196) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 2) 153729 192 (-122041) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 2) 153537 384 (-242237) := join (a:=153537) (n:=192) (m:=192) (z:=(-120196)) (w:=(-122041)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 2) 153921 192 (-122343) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 2) 154113 192 (-124014) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 2) 154305 192 (-124434) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 2) 154113 384 (-248448) := join (a:=154113) (n:=192) (m:=192) (z:=(-124014)) (w:=(-124434)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 2) 153921 576 (-370791) := join (a:=153921) (n:=192) (m:=384) (z:=(-122343)) (w:=(-248448)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 2) 153537 960 (-613028) := join (a:=153537) (n:=384) (m:=576) (z:=(-242237)) (w:=(-370791)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 2) 154497 192 (-124003) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 2) 154689 192 (-117159) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 2) 154881 192 (-114348) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 2) 154689 384 (-231507) := join (a:=154689) (n:=192) (m:=192) (z:=(-117159)) (w:=(-114348)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 2) 154497 576 (-355510) := join (a:=154497) (n:=192) (m:=384) (z:=(-124003)) (w:=(-231507)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 2) 155073 192 (-118551) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 2) 155265 192 (-115231) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 2) 155457 192 (-104742) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 2) 155265 384 (-219973) := join (a:=155265) (n:=192) (m:=192) (z:=(-115231)) (w:=(-104742)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 2) 155073 576 (-338524) := join (a:=155073) (n:=192) (m:=384) (z:=(-118551)) (w:=(-219973)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 2) 154497 1152 (-694034) := join (a:=154497) (n:=576) (m:=576) (z:=(-355510)) (w:=(-338524)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 2) 153537 2112 (-1307062) := join (a:=153537) (n:=960) (m:=1152) (z:=(-613028)) (w:=(-694034)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 2) 151425 4224 (-2545130) := join (a:=151425) (n:=2112) (m:=2112) (z:=(-1238068)) (w:=(-1307062)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 2) 147393 8256 (-4044877) := join (a:=147393) (n:=4032) (m:=4224) (z:=(-1499747)) (w:=(-2545130)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 2) 155649 192 (-94905) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 2) 155841 192 (-92585) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 2) 155649 384 (-187490) := join (a:=155649) (n:=192) (m:=192) (z:=(-94905)) (w:=(-92585)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 2) 156033 192 (-95716) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 2) 156225 192 (-84499) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 2) 156417 192 (-66486) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 2) 156225 384 (-150985) := join (a:=156225) (n:=192) (m:=192) (z:=(-84499)) (w:=(-66486)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 2) 156033 576 (-246701) := join (a:=156033) (n:=192) (m:=384) (z:=(-95716)) (w:=(-150985)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 2) 155649 960 (-434191) := join (a:=155649) (n:=384) (m:=576) (z:=(-187490)) (w:=(-246701)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 2) 156609 192 (-54280) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 2) 156801 192 (-57207) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 2) 156609 384 (-111487) := join (a:=156609) (n:=192) (m:=192) (z:=(-54280)) (w:=(-57207)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 2) 156993 192 (-47258) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 2) 157185 192 (-45813) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 2) 157377 192 (-46813) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 2) 157185 384 (-92626) := join (a:=157185) (n:=192) (m:=192) (z:=(-45813)) (w:=(-46813)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 2) 156993 576 (-139884) := join (a:=156993) (n:=192) (m:=384) (z:=(-47258)) (w:=(-92626)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 2) 156609 960 (-251371) := join (a:=156609) (n:=384) (m:=576) (z:=(-111487)) (w:=(-139884)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 2) 155649 1920 (-685562) := join (a:=155649) (n:=960) (m:=960) (z:=(-434191)) (w:=(-251371)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 2) 157569 192 (-39292) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 2) 157761 192 (-32422) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 2) 157569 384 (-71714) := join (a:=157569) (n:=192) (m:=192) (z:=(-39292)) (w:=(-32422)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 2) 157953 192 (-20546) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 2) 158145 192 (-23051) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 2) 158337 192 (-24515) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 2) 158145 384 (-47566) := join (a:=158145) (n:=192) (m:=192) (z:=(-23051)) (w:=(-24515)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 2) 157953 576 (-68112) := join (a:=157953) (n:=192) (m:=384) (z:=(-20546)) (w:=(-47566)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 2) 157569 960 (-139826) := join (a:=157569) (n:=384) (m:=576) (z:=(-71714)) (w:=(-68112)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 2) 158529 192 (-12840) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 2) 158721 192 (-3611) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 2) 158913 192 (-10653) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 2) 158721 384 (-14264) := join (a:=158721) (n:=192) (m:=192) (z:=(-3611)) (w:=(-10653)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 2) 158529 576 (-27104) := join (a:=158529) (n:=192) (m:=384) (z:=(-12840)) (w:=(-14264)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 2) 159105 192 (-13591) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 2) 159297 192 (-1543) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 2) 159489 192 4576 := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 2) 159297 384 3033 := join (a:=159297) (n:=192) (m:=192) (z:=(-1543)) (w:=4576) s147_148 s148_149
private theorem s146_149 : Sum (candidate 2) 159105 576 (-10558) := join (a:=159105) (n:=192) (m:=384) (z:=(-13591)) (w:=3033) s146_147 s147_149
private theorem s143_149 : Sum (candidate 2) 158529 1152 (-37662) := join (a:=158529) (n:=576) (m:=576) (z:=(-27104)) (w:=(-10558)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 2) 157569 2112 (-177488) := join (a:=157569) (n:=960) (m:=1152) (z:=(-139826)) (w:=(-37662)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 2) 155649 4032 (-863050) := join (a:=155649) (n:=1920) (m:=2112) (z:=(-685562)) (w:=(-177488)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 2) 159681 192 5471 := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 2) 159873 192 9884 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 2) 159681 384 15355 := join (a:=159681) (n:=192) (m:=192) (z:=5471) (w:=9884) s149_150 s150_151
private theorem s151_152 : Sum (candidate 2) 160065 192 13182 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 2) 160257 192 11309 := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 2) 160449 192 25561 := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 2) 160257 384 36870 := join (a:=160257) (n:=192) (m:=192) (z:=11309) (w:=25561) s152_153 s153_154
private theorem s151_154 : Sum (candidate 2) 160065 576 50052 := join (a:=160065) (n:=192) (m:=384) (z:=13182) (w:=36870) s151_152 s152_154
private theorem s149_154 : Sum (candidate 2) 159681 960 65407 := join (a:=159681) (n:=384) (m:=576) (z:=15355) (w:=50052) s149_151 s151_154
private theorem s154_155 : Sum (candidate 2) 160641 192 24413 := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 2) 160833 192 33161 := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 2) 161025 192 38649 := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 2) 160833 384 71810 := join (a:=160833) (n:=192) (m:=192) (z:=33161) (w:=38649) s155_156 s156_157
private theorem s154_157 : Sum (candidate 2) 160641 576 96223 := join (a:=160641) (n:=192) (m:=384) (z:=24413) (w:=71810) s154_155 s155_157
private theorem s157_158 : Sum (candidate 2) 161217 192 36212 := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 2) 161409 192 35201 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 2) 161601 192 36994 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 2) 161409 384 72195 := join (a:=161409) (n:=192) (m:=192) (z:=35201) (w:=36994) s158_159 s159_160
private theorem s157_160 : Sum (candidate 2) 161217 576 108407 := join (a:=161217) (n:=192) (m:=384) (z:=36212) (w:=72195) s157_158 s158_160
private theorem s154_160 : Sum (candidate 2) 160641 1152 204630 := join (a:=160641) (n:=576) (m:=576) (z:=96223) (w:=108407) s154_157 s157_160
private theorem s149_160 : Sum (candidate 2) 159681 2112 270037 := join (a:=159681) (n:=960) (m:=1152) (z:=65407) (w:=204630) s149_154 s154_160
private theorem s160_161 : Sum (candidate 2) 161793 192 43154 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 2) 161985 192 41861 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 2) 161793 384 85015 := join (a:=161793) (n:=192) (m:=192) (z:=43154) (w:=41861) s160_161 s161_162
private theorem s162_163 : Sum (candidate 2) 162177 192 42444 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 2) 162369 192 51725 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 2) 162561 192 58902 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 2) 162369 384 110627 := join (a:=162369) (n:=192) (m:=192) (z:=51725) (w:=58902) s163_164 s164_165
private theorem s162_165 : Sum (candidate 2) 162177 576 153071 := join (a:=162177) (n:=192) (m:=384) (z:=42444) (w:=110627) s162_163 s163_165
private theorem s160_165 : Sum (candidate 2) 161793 960 238086 := join (a:=161793) (n:=384) (m:=576) (z:=85015) (w:=153071) s160_162 s162_165
private theorem s165_166 : Sum (candidate 2) 162753 192 65306 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 2) 162945 192 74540 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 2) 163137 192 73044 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 2) 162945 384 147584 := join (a:=162945) (n:=192) (m:=192) (z:=74540) (w:=73044) s166_167 s167_168
private theorem s165_168 : Sum (candidate 2) 162753 576 212890 := join (a:=162753) (n:=192) (m:=384) (z:=65306) (w:=147584) s165_166 s166_168
private theorem s168_169 : Sum (candidate 2) 163329 192 76229 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 2) 163521 192 73905 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 2) 163713 128 49606 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 2) 163521 320 123511 := join (a:=163521) (n:=192) (m:=128) (z:=73905) (w:=49606) s169_170 s170_171
private theorem s168_171 : Sum (candidate 2) 163329 512 199740 := join (a:=163329) (n:=192) (m:=320) (z:=76229) (w:=123511) s168_169 s169_171
private theorem s165_171 : Sum (candidate 2) 162753 1088 412630 := join (a:=162753) (n:=576) (m:=512) (z:=212890) (w:=199740) s165_168 s168_171
private theorem s160_171 : Sum (candidate 2) 161793 2048 650716 := join (a:=161793) (n:=960) (m:=1088) (z:=238086) (w:=412630) s160_165 s165_171
private theorem s149_171 : Sum (candidate 2) 159681 4160 920753 := join (a:=159681) (n:=2112) (m:=2048) (z:=270037) (w:=650716) s149_160 s160_171
private theorem s128_171 : Sum (candidate 2) 155649 8192 57703 := join (a:=155649) (n:=4032) (m:=4160) (z:=(-863050)) (w:=920753) s128_149 s149_171
private theorem s85_171 : Sum (candidate 2) 147393 16448 (-3987174) := join (a:=147393) (n:=8256) (m:=8192) (z:=(-4044877)) (w:=57703) s85_128 s128_171
private theorem s0_171 : Sum (candidate 2) 131073 32768 (-5012799) := join (a:=131073) (n:=16320) (m:=16448) (z:=(-1025625)) (w:=(-3987174)) s0_85 s85_171
public theorem bound : Sum (candidate 2) 131073 32768 (-5012799) := s0_171
end ButheNumeric.Rect.RectHead2Part04
