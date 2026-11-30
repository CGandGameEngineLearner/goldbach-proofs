module
public import RectOps
namespace ButheNumeric.Rect.RectHead3Part08
private theorem s0_1 : Sum (candidate 3) 262145 192 (-36743) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 3) 262337 192 (-35596) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 3) 262145 384 (-72339) := join (a:=262145) (n:=192) (m:=192) (z:=(-36743)) (w:=(-35596)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 3) 262529 192 (-38200) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 3) 262721 192 (-42192) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 3) 262913 192 (-40242) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 3) 262721 384 (-82434) := join (a:=262721) (n:=192) (m:=192) (z:=(-42192)) (w:=(-40242)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 3) 262529 576 (-120634) := join (a:=262529) (n:=192) (m:=384) (z:=(-38200)) (w:=(-82434)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 3) 262145 960 (-192973) := join (a:=262145) (n:=384) (m:=576) (z:=(-72339)) (w:=(-120634)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 3) 263105 192 (-35728) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 3) 263297 192 (-29005) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 3) 263105 384 (-64733) := join (a:=263105) (n:=192) (m:=192) (z:=(-35728)) (w:=(-29005)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 3) 263489 192 (-21777) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 3) 263681 192 (-29037) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 3) 263873 192 (-29930) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 3) 263681 384 (-58967) := join (a:=263681) (n:=192) (m:=192) (z:=(-29037)) (w:=(-29930)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 3) 263489 576 (-80744) := join (a:=263489) (n:=192) (m:=384) (z:=(-21777)) (w:=(-58967)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 3) 263105 960 (-145477) := join (a:=263105) (n:=384) (m:=576) (z:=(-64733)) (w:=(-80744)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 3) 262145 1920 (-338450) := join (a:=262145) (n:=960) (m:=960) (z:=(-192973)) (w:=(-145477)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 3) 264065 192 (-30337) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 3) 264257 192 (-25445) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 3) 264065 384 (-55782) := join (a:=264065) (n:=192) (m:=192) (z:=(-30337)) (w:=(-25445)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 3) 264449 192 (-20318) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 3) 264641 192 (-17558) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 3) 264833 192 (-16125) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 3) 264641 384 (-33683) := join (a:=264641) (n:=192) (m:=192) (z:=(-17558)) (w:=(-16125)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 3) 264449 576 (-54001) := join (a:=264449) (n:=192) (m:=384) (z:=(-20318)) (w:=(-33683)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 3) 264065 960 (-109783) := join (a:=264065) (n:=384) (m:=576) (z:=(-55782)) (w:=(-54001)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 3) 265025 192 (-16415) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 3) 265217 192 (-12662) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 3) 265409 192 (-12351) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 3) 265217 384 (-25013) := join (a:=265217) (n:=192) (m:=192) (z:=(-12662)) (w:=(-12351)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 3) 265025 576 (-41428) := join (a:=265025) (n:=192) (m:=384) (z:=(-16415)) (w:=(-25013)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 3) 265601 192 (-10379) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 3) 265793 192 (-8944) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 3) 265985 192 (-9260) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 3) 265793 384 (-18204) := join (a:=265793) (n:=192) (m:=192) (z:=(-8944)) (w:=(-9260)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 3) 265601 576 (-28583) := join (a:=265601) (n:=192) (m:=384) (z:=(-10379)) (w:=(-18204)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 3) 265025 1152 (-70011) := join (a:=265025) (n:=576) (m:=576) (z:=(-41428)) (w:=(-28583)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 3) 264065 2112 (-179794) := join (a:=264065) (n:=960) (m:=1152) (z:=(-109783)) (w:=(-70011)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 3) 262145 4032 (-518244) := join (a:=262145) (n:=1920) (m:=2112) (z:=(-338450)) (w:=(-179794)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 3) 266177 192 (-6610) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 3) 266369 192 (-4268) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 3) 266177 384 (-10878) := join (a:=266177) (n:=192) (m:=192) (z:=(-6610)) (w:=(-4268)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 3) 266561 192 (-3482) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 3) 266753 192 356 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 3) 266945 192 285 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 3) 266753 384 641 := join (a:=266753) (n:=192) (m:=192) (z:=356) (w:=285) s24_25 s25_26
private theorem s23_26 : Sum (candidate 3) 266561 576 (-2841) := join (a:=266561) (n:=192) (m:=384) (z:=(-3482)) (w:=641) s23_24 s24_26
private theorem s21_26 : Sum (candidate 3) 266177 960 (-13719) := join (a:=266177) (n:=384) (m:=576) (z:=(-10878)) (w:=(-2841)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 3) 267137 192 157 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 3) 267329 192 3783 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 3) 267137 384 3940 := join (a:=267137) (n:=192) (m:=192) (z:=157) (w:=3783) s26_27 s27_28
private theorem s28_29 : Sum (candidate 3) 267521 192 9360 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 3) 267713 192 8907 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 3) 267905 192 8656 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 3) 267713 384 17563 := join (a:=267713) (n:=192) (m:=192) (z:=8907) (w:=8656) s29_30 s30_31
private theorem s28_31 : Sum (candidate 3) 267521 576 26923 := join (a:=267521) (n:=192) (m:=384) (z:=9360) (w:=17563) s28_29 s29_31
private theorem s26_31 : Sum (candidate 3) 267137 960 30863 := join (a:=267137) (n:=384) (m:=576) (z:=3940) (w:=26923) s26_28 s28_31
private theorem s21_31 : Sum (candidate 3) 266177 1920 17144 := join (a:=266177) (n:=960) (m:=960) (z:=(-13719)) (w:=30863) s21_26 s26_31
private theorem s31_32 : Sum (candidate 3) 268097 192 11200 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 3) 268289 192 9893 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 3) 268097 384 21093 := join (a:=268097) (n:=192) (m:=192) (z:=11200) (w:=9893) s31_32 s32_33
private theorem s33_34 : Sum (candidate 3) 268481 192 8647 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 3) 268673 192 4675 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 3) 268865 192 7801 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 3) 268673 384 12476 := join (a:=268673) (n:=192) (m:=192) (z:=4675) (w:=7801) s34_35 s35_36
private theorem s33_36 : Sum (candidate 3) 268481 576 21123 := join (a:=268481) (n:=192) (m:=384) (z:=8647) (w:=12476) s33_34 s34_36
private theorem s31_36 : Sum (candidate 3) 268097 960 42216 := join (a:=268097) (n:=384) (m:=576) (z:=21093) (w:=21123) s31_33 s33_36
private theorem s36_37 : Sum (candidate 3) 269057 192 13711 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 3) 269249 192 12711 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 3) 269441 192 15133 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 3) 269249 384 27844 := join (a:=269249) (n:=192) (m:=192) (z:=12711) (w:=15133) s37_38 s38_39
private theorem s36_39 : Sum (candidate 3) 269057 576 41555 := join (a:=269057) (n:=192) (m:=384) (z:=13711) (w:=27844) s36_37 s37_39
private theorem s39_40 : Sum (candidate 3) 269633 192 12363 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 3) 269825 192 7049 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 3) 270017 192 (-3288) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 3) 269825 384 3761 := join (a:=269825) (n:=192) (m:=192) (z:=7049) (w:=(-3288)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 3) 269633 576 16124 := join (a:=269633) (n:=192) (m:=384) (z:=12363) (w:=3761) s39_40 s40_42
private theorem s36_42 : Sum (candidate 3) 269057 1152 57679 := join (a:=269057) (n:=576) (m:=576) (z:=41555) (w:=16124) s36_39 s39_42
private theorem s31_42 : Sum (candidate 3) 268097 2112 99895 := join (a:=268097) (n:=960) (m:=1152) (z:=42216) (w:=57679) s31_36 s36_42
private theorem s21_42 : Sum (candidate 3) 266177 4032 117039 := join (a:=266177) (n:=1920) (m:=2112) (z:=17144) (w:=99895) s21_31 s31_42
private theorem s0_42 : Sum (candidate 3) 262145 8064 (-401205) := join (a:=262145) (n:=4032) (m:=4032) (z:=(-518244)) (w:=117039) s0_21 s21_42
private theorem s42_43 : Sum (candidate 3) 270209 192 (-11903) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 3) 270401 192 (-17834) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 3) 270209 384 (-29737) := join (a:=270209) (n:=192) (m:=192) (z:=(-11903)) (w:=(-17834)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 3) 270593 192 (-14848) := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 3) 270785 192 (-13588) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 3) 270977 192 (-13547) := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 3) 270785 384 (-27135) := join (a:=270785) (n:=192) (m:=192) (z:=(-13588)) (w:=(-13547)) s45_46 s46_47
private theorem s44_47 : Sum (candidate 3) 270593 576 (-41983) := join (a:=270593) (n:=192) (m:=384) (z:=(-14848)) (w:=(-27135)) s44_45 s45_47
private theorem s42_47 : Sum (candidate 3) 270209 960 (-71720) := join (a:=270209) (n:=384) (m:=576) (z:=(-29737)) (w:=(-41983)) s42_44 s44_47
private theorem s47_48 : Sum (candidate 3) 271169 192 (-9141) := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 3) 271361 192 (-10715) := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 3) 271169 384 (-19856) := join (a:=271169) (n:=192) (m:=192) (z:=(-9141)) (w:=(-10715)) s47_48 s48_49
private theorem s49_50 : Sum (candidate 3) 271553 192 (-15726) := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 3) 271745 192 (-19306) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 3) 271937 192 (-11827) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 3) 271745 384 (-31133) := join (a:=271745) (n:=192) (m:=192) (z:=(-19306)) (w:=(-11827)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 3) 271553 576 (-46859) := join (a:=271553) (n:=192) (m:=384) (z:=(-15726)) (w:=(-31133)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 3) 271169 960 (-66715) := join (a:=271169) (n:=384) (m:=576) (z:=(-19856)) (w:=(-46859)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 3) 270209 1920 (-138435) := join (a:=270209) (n:=960) (m:=960) (z:=(-71720)) (w:=(-66715)) s42_47 s47_52
private theorem s52_53 : Sum (candidate 3) 272129 192 (-6011) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 3) 272321 192 (-10988) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 3) 272129 384 (-16999) := join (a:=272129) (n:=192) (m:=192) (z:=(-6011)) (w:=(-10988)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 3) 272513 192 (-12265) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 3) 272705 192 (-18003) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 3) 272897 192 (-22095) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 3) 272705 384 (-40098) := join (a:=272705) (n:=192) (m:=192) (z:=(-18003)) (w:=(-22095)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 3) 272513 576 (-52363) := join (a:=272513) (n:=192) (m:=384) (z:=(-12265)) (w:=(-40098)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 3) 272129 960 (-69362) := join (a:=272129) (n:=384) (m:=576) (z:=(-16999)) (w:=(-52363)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 3) 273089 192 (-22176) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 3) 273281 192 (-16629) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 3) 273473 192 (-20399) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 3) 273281 384 (-37028) := join (a:=273281) (n:=192) (m:=192) (z:=(-16629)) (w:=(-20399)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 3) 273089 576 (-59204) := join (a:=273089) (n:=192) (m:=384) (z:=(-22176)) (w:=(-37028)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 3) 273665 192 (-20586) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 3) 273857 192 (-18604) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 3) 274049 192 (-20508) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 3) 273857 384 (-39112) := join (a:=273857) (n:=192) (m:=192) (z:=(-18604)) (w:=(-20508)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 3) 273665 576 (-59698) := join (a:=273665) (n:=192) (m:=384) (z:=(-20586)) (w:=(-39112)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 3) 273089 1152 (-118902) := join (a:=273089) (n:=576) (m:=576) (z:=(-59204)) (w:=(-59698)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 3) 272129 2112 (-188264) := join (a:=272129) (n:=960) (m:=1152) (z:=(-69362)) (w:=(-118902)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 3) 270209 4032 (-326699) := join (a:=270209) (n:=1920) (m:=2112) (z:=(-138435)) (w:=(-188264)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 3) 274241 192 (-17693) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 3) 274433 192 (-12375) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 3) 274241 384 (-30068) := join (a:=274241) (n:=192) (m:=192) (z:=(-17693)) (w:=(-12375)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 3) 274625 192 (-9673) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 3) 274817 192 (-10097) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 3) 275009 192 (-10894) := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 3) 274817 384 (-20991) := join (a:=274817) (n:=192) (m:=192) (z:=(-10097)) (w:=(-10894)) s66_67 s67_68
private theorem s65_68 : Sum (candidate 3) 274625 576 (-30664) := join (a:=274625) (n:=192) (m:=384) (z:=(-9673)) (w:=(-20991)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 3) 274241 960 (-60732) := join (a:=274241) (n:=384) (m:=576) (z:=(-30068)) (w:=(-30664)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 3) 275201 192 (-4281) := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 3) 275393 192 (-2946) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 3) 275585 192 (-1608) := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 3) 275393 384 (-4554) := join (a:=275393) (n:=192) (m:=192) (z:=(-2946)) (w:=(-1608)) s69_70 s70_71
private theorem s68_71 : Sum (candidate 3) 275201 576 (-8835) := join (a:=275201) (n:=192) (m:=384) (z:=(-4281)) (w:=(-4554)) s68_69 s69_71
private theorem s71_72 : Sum (candidate 3) 275777 192 (-1836) := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 3) 275969 192 (-6663) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 3) 276161 192 (-9207) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 3) 275969 384 (-15870) := join (a:=275969) (n:=192) (m:=192) (z:=(-6663)) (w:=(-9207)) s72_73 s73_74
private theorem s71_74 : Sum (candidate 3) 275777 576 (-17706) := join (a:=275777) (n:=192) (m:=384) (z:=(-1836)) (w:=(-15870)) s71_72 s72_74
private theorem s68_74 : Sum (candidate 3) 275201 1152 (-26541) := join (a:=275201) (n:=576) (m:=576) (z:=(-8835)) (w:=(-17706)) s68_71 s71_74
private theorem s63_74 : Sum (candidate 3) 274241 2112 (-87273) := join (a:=274241) (n:=960) (m:=1152) (z:=(-60732)) (w:=(-26541)) s63_68 s68_74
private theorem s74_75 : Sum (candidate 3) 276353 192 (-11595) := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 3) 276545 192 (-14239) := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 3) 276353 384 (-25834) := join (a:=276353) (n:=192) (m:=192) (z:=(-11595)) (w:=(-14239)) s74_75 s75_76
private theorem s76_77 : Sum (candidate 3) 276737 192 (-22829) := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 3) 276929 192 (-24247) := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 3) 277121 192 (-22088) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 3) 276929 384 (-46335) := join (a:=276929) (n:=192) (m:=192) (z:=(-24247)) (w:=(-22088)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 3) 276737 576 (-69164) := join (a:=276737) (n:=192) (m:=384) (z:=(-22829)) (w:=(-46335)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 3) 276353 960 (-94998) := join (a:=276353) (n:=384) (m:=576) (z:=(-25834)) (w:=(-69164)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 3) 277313 192 (-21855) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 3) 277505 192 (-22722) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 3) 277697 192 (-29563) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 3) 277505 384 (-52285) := join (a:=277505) (n:=192) (m:=192) (z:=(-22722)) (w:=(-29563)) s80_81 s81_82
private theorem s79_82 : Sum (candidate 3) 277313 576 (-74140) := join (a:=277313) (n:=192) (m:=384) (z:=(-21855)) (w:=(-52285)) s79_80 s80_82
private theorem s82_83 : Sum (candidate 3) 277889 192 (-28880) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 3) 278081 192 (-29342) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 3) 278273 192 (-27665) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 3) 278081 384 (-57007) := join (a:=278081) (n:=192) (m:=192) (z:=(-29342)) (w:=(-27665)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 3) 277889 576 (-85887) := join (a:=277889) (n:=192) (m:=384) (z:=(-28880)) (w:=(-57007)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 3) 277313 1152 (-160027) := join (a:=277313) (n:=576) (m:=576) (z:=(-74140)) (w:=(-85887)) s79_82 s82_85
private theorem s74_85 : Sum (candidate 3) 276353 2112 (-255025) := join (a:=276353) (n:=960) (m:=1152) (z:=(-94998)) (w:=(-160027)) s74_79 s79_85
private theorem s63_85 : Sum (candidate 3) 274241 4224 (-342298) := join (a:=274241) (n:=2112) (m:=2112) (z:=(-87273)) (w:=(-255025)) s63_74 s74_85
private theorem s42_85 : Sum (candidate 3) 270209 8256 (-668997) := join (a:=270209) (n:=4032) (m:=4224) (z:=(-326699)) (w:=(-342298)) s42_63 s63_85
private theorem s0_85 : Sum (candidate 3) 262145 16320 (-1070202) := join (a:=262145) (n:=8064) (m:=8256) (z:=(-401205)) (w:=(-668997)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 3) 278465 192 (-25508) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 3) 278657 192 (-26699) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 3) 278465 384 (-52207) := join (a:=278465) (n:=192) (m:=192) (z:=(-25508)) (w:=(-26699)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 3) 278849 192 (-32104) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 3) 279041 192 (-32768) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 3) 279233 192 (-31980) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 3) 279041 384 (-64748) := join (a:=279041) (n:=192) (m:=192) (z:=(-32768)) (w:=(-31980)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 3) 278849 576 (-96852) := join (a:=278849) (n:=192) (m:=384) (z:=(-32104)) (w:=(-64748)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 3) 278465 960 (-149059) := join (a:=278465) (n:=384) (m:=576) (z:=(-52207)) (w:=(-96852)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 3) 279425 192 (-31247) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 3) 279617 192 (-31887) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 3) 279425 384 (-63134) := join (a:=279425) (n:=192) (m:=192) (z:=(-31247)) (w:=(-31887)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 3) 279809 192 (-27831) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 3) 280001 192 (-28205) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 3) 280193 192 (-33234) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 3) 280001 384 (-61439) := join (a:=280001) (n:=192) (m:=192) (z:=(-28205)) (w:=(-33234)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 3) 279809 576 (-89270) := join (a:=279809) (n:=192) (m:=384) (z:=(-27831)) (w:=(-61439)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 3) 279425 960 (-152404) := join (a:=279425) (n:=384) (m:=576) (z:=(-63134)) (w:=(-89270)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 3) 278465 1920 (-301463) := join (a:=278465) (n:=960) (m:=960) (z:=(-149059)) (w:=(-152404)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 3) 280385 192 (-35374) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 3) 280577 192 (-26764) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 3) 280385 384 (-62138) := join (a:=280385) (n:=192) (m:=192) (z:=(-35374)) (w:=(-26764)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 3) 280769 192 (-25198) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 3) 280961 192 (-28920) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 3) 281153 192 (-27346) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 3) 280961 384 (-56266) := join (a:=280961) (n:=192) (m:=192) (z:=(-28920)) (w:=(-27346)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 3) 280769 576 (-81464) := join (a:=280769) (n:=192) (m:=384) (z:=(-25198)) (w:=(-56266)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 3) 280385 960 (-143602) := join (a:=280385) (n:=384) (m:=576) (z:=(-62138)) (w:=(-81464)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 3) 281345 192 (-33133) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 3) 281537 192 (-31476) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 3) 281729 192 (-25547) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 3) 281537 384 (-57023) := join (a:=281537) (n:=192) (m:=192) (z:=(-31476)) (w:=(-25547)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 3) 281345 576 (-90156) := join (a:=281345) (n:=192) (m:=384) (z:=(-33133)) (w:=(-57023)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 3) 281921 192 (-19611) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 3) 282113 192 (-15212) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 3) 282305 192 (-13968) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 3) 282113 384 (-29180) := join (a:=282113) (n:=192) (m:=192) (z:=(-15212)) (w:=(-13968)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 3) 281921 576 (-48791) := join (a:=281921) (n:=192) (m:=384) (z:=(-19611)) (w:=(-29180)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 3) 281345 1152 (-138947) := join (a:=281345) (n:=576) (m:=576) (z:=(-90156)) (w:=(-48791)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 3) 280385 2112 (-282549) := join (a:=280385) (n:=960) (m:=1152) (z:=(-143602)) (w:=(-138947)) s95_100 s100_106
private theorem s85_106 : Sum (candidate 3) 278465 4032 (-584012) := join (a:=278465) (n:=1920) (m:=2112) (z:=(-301463)) (w:=(-282549)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 3) 282497 192 (-8400) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 3) 282689 192 (-2979) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 3) 282497 384 (-11379) := join (a:=282497) (n:=192) (m:=192) (z:=(-8400)) (w:=(-2979)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 3) 282881 192 (-159) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 3) 283073 192 1792 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 3) 283265 192 234 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 3) 283073 384 2026 := join (a:=283073) (n:=192) (m:=192) (z:=1792) (w:=234) s109_110 s110_111
private theorem s108_111 : Sum (candidate 3) 282881 576 1867 := join (a:=282881) (n:=192) (m:=384) (z:=(-159)) (w:=2026) s108_109 s109_111
private theorem s106_111 : Sum (candidate 3) 282497 960 (-9512) := join (a:=282497) (n:=384) (m:=576) (z:=(-11379)) (w:=1867) s106_108 s108_111
private theorem s111_112 : Sum (candidate 3) 283457 192 3794 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 3) 283649 192 2294 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 3) 283841 192 4923 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 3) 283649 384 7217 := join (a:=283649) (n:=192) (m:=192) (z:=2294) (w:=4923) s112_113 s113_114
private theorem s111_114 : Sum (candidate 3) 283457 576 11011 := join (a:=283457) (n:=192) (m:=384) (z:=3794) (w:=7217) s111_112 s112_114
private theorem s114_115 : Sum (candidate 3) 284033 192 (-2859) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 3) 284225 192 (-6174) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 3) 284417 192 (-6062) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 3) 284225 384 (-12236) := join (a:=284225) (n:=192) (m:=192) (z:=(-6174)) (w:=(-6062)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 3) 284033 576 (-15095) := join (a:=284033) (n:=192) (m:=384) (z:=(-2859)) (w:=(-12236)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 3) 283457 1152 (-4084) := join (a:=283457) (n:=576) (m:=576) (z:=11011) (w:=(-15095)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 3) 282497 2112 (-13596) := join (a:=282497) (n:=960) (m:=1152) (z:=(-9512)) (w:=(-4084)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 3) 284609 192 (-12189) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 3) 284801 192 (-10915) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 3) 284609 384 (-23104) := join (a:=284609) (n:=192) (m:=192) (z:=(-12189)) (w:=(-10915)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 3) 284993 192 (-12308) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 3) 285185 192 (-8932) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 3) 285377 192 (-8722) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 3) 285185 384 (-17654) := join (a:=285185) (n:=192) (m:=192) (z:=(-8932)) (w:=(-8722)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 3) 284993 576 (-29962) := join (a:=284993) (n:=192) (m:=384) (z:=(-12308)) (w:=(-17654)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 3) 284609 960 (-53066) := join (a:=284609) (n:=384) (m:=576) (z:=(-23104)) (w:=(-29962)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 3) 285569 192 (-12738) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 3) 285761 192 (-13664) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 3) 285953 192 (-12518) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 3) 285761 384 (-26182) := join (a:=285761) (n:=192) (m:=192) (z:=(-13664)) (w:=(-12518)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 3) 285569 576 (-38920) := join (a:=285569) (n:=192) (m:=384) (z:=(-12738)) (w:=(-26182)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 3) 286145 192 (-8426) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 3) 286337 192 (-8050) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 3) 286529 192 (-5808) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 3) 286337 384 (-13858) := join (a:=286337) (n:=192) (m:=192) (z:=(-8050)) (w:=(-5808)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 3) 286145 576 (-22284) := join (a:=286145) (n:=192) (m:=384) (z:=(-8426)) (w:=(-13858)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 3) 285569 1152 (-61204) := join (a:=285569) (n:=576) (m:=576) (z:=(-38920)) (w:=(-22284)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 3) 284609 2112 (-114270) := join (a:=284609) (n:=960) (m:=1152) (z:=(-53066)) (w:=(-61204)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 3) 282497 4224 (-127866) := join (a:=282497) (n:=2112) (m:=2112) (z:=(-13596)) (w:=(-114270)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 3) 278465 8256 (-711878) := join (a:=278465) (n:=4032) (m:=4224) (z:=(-584012)) (w:=(-127866)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 3) 286721 192 (-2309) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 3) 286913 192 451 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 3) 286721 384 (-1858) := join (a:=286721) (n:=192) (m:=192) (z:=(-2309)) (w:=451) s128_129 s129_130
private theorem s130_131 : Sum (candidate 3) 287105 192 5518 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 3) 287297 192 12120 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 3) 287489 192 9155 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 3) 287297 384 21275 := join (a:=287297) (n:=192) (m:=192) (z:=12120) (w:=9155) s131_132 s132_133
private theorem s130_133 : Sum (candidate 3) 287105 576 26793 := join (a:=287105) (n:=192) (m:=384) (z:=5518) (w:=21275) s130_131 s131_133
private theorem s128_133 : Sum (candidate 3) 286721 960 24935 := join (a:=286721) (n:=384) (m:=576) (z:=(-1858)) (w:=26793) s128_130 s130_133
private theorem s133_134 : Sum (candidate 3) 287681 192 12007 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 3) 287873 192 12397 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 3) 287681 384 24404 := join (a:=287681) (n:=192) (m:=192) (z:=12007) (w:=12397) s133_134 s134_135
private theorem s135_136 : Sum (candidate 3) 288065 192 11937 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 3) 288257 192 14475 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 3) 288449 192 18793 := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 3) 288257 384 33268 := join (a:=288257) (n:=192) (m:=192) (z:=14475) (w:=18793) s136_137 s137_138
private theorem s135_138 : Sum (candidate 3) 288065 576 45205 := join (a:=288065) (n:=192) (m:=384) (z:=11937) (w:=33268) s135_136 s136_138
private theorem s133_138 : Sum (candidate 3) 287681 960 69609 := join (a:=287681) (n:=384) (m:=576) (z:=24404) (w:=45205) s133_135 s135_138
private theorem s128_138 : Sum (candidate 3) 286721 1920 94544 := join (a:=286721) (n:=960) (m:=960) (z:=24935) (w:=69609) s128_133 s133_138
private theorem s138_139 : Sum (candidate 3) 288641 192 15692 := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 3) 288833 192 13632 := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 3) 288641 384 29324 := join (a:=288641) (n:=192) (m:=192) (z:=15692) (w:=13632) s138_139 s139_140
private theorem s140_141 : Sum (candidate 3) 289025 192 16509 := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 3) 289217 192 12847 := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 3) 289409 192 8772 := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 3) 289217 384 21619 := join (a:=289217) (n:=192) (m:=192) (z:=12847) (w:=8772) s141_142 s142_143
private theorem s140_143 : Sum (candidate 3) 289025 576 38128 := join (a:=289025) (n:=192) (m:=384) (z:=16509) (w:=21619) s140_141 s141_143
private theorem s138_143 : Sum (candidate 3) 288641 960 67452 := join (a:=288641) (n:=384) (m:=576) (z:=29324) (w:=38128) s138_140 s140_143
private theorem s143_144 : Sum (candidate 3) 289601 192 10002 := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 3) 289793 192 10916 := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 3) 289985 192 12251 := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 3) 289793 384 23167 := join (a:=289793) (n:=192) (m:=192) (z:=10916) (w:=12251) s144_145 s145_146
private theorem s143_146 : Sum (candidate 3) 289601 576 33169 := join (a:=289601) (n:=192) (m:=384) (z:=10002) (w:=23167) s143_144 s144_146
private theorem s146_147 : Sum (candidate 3) 290177 192 11479 := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 3) 290369 192 5133 := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 3) 290561 192 7761 := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 3) 290369 384 12894 := join (a:=290369) (n:=192) (m:=192) (z:=5133) (w:=7761) s147_148 s148_149
private theorem s146_149 : Sum (candidate 3) 290177 576 24373 := join (a:=290177) (n:=192) (m:=384) (z:=11479) (w:=12894) s146_147 s147_149
private theorem s143_149 : Sum (candidate 3) 289601 1152 57542 := join (a:=289601) (n:=576) (m:=576) (z:=33169) (w:=24373) s143_146 s146_149
private theorem s138_149 : Sum (candidate 3) 288641 2112 124994 := join (a:=288641) (n:=960) (m:=1152) (z:=67452) (w:=57542) s138_143 s143_149
private theorem s128_149 : Sum (candidate 3) 286721 4032 219538 := join (a:=286721) (n:=1920) (m:=2112) (z:=94544) (w:=124994) s128_138 s138_149
private theorem s149_150 : Sum (candidate 3) 290753 192 14284 := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 3) 290945 192 6396 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 3) 290753 384 20680 := join (a:=290753) (n:=192) (m:=192) (z:=14284) (w:=6396) s149_150 s150_151
private theorem s151_152 : Sum (candidate 3) 291137 192 2814 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 3) 291329 192 (-1795) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 3) 291521 192 (-95) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 3) 291329 384 (-1890) := join (a:=291329) (n:=192) (m:=192) (z:=(-1795)) (w:=(-95)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 3) 291137 576 924 := join (a:=291137) (n:=192) (m:=384) (z:=2814) (w:=(-1890)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 3) 290753 960 21604 := join (a:=290753) (n:=384) (m:=576) (z:=20680) (w:=924) s149_151 s151_154
private theorem s154_155 : Sum (candidate 3) 291713 192 (-2244) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 3) 291905 192 (-1001) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 3) 292097 192 (-2355) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 3) 291905 384 (-3356) := join (a:=291905) (n:=192) (m:=192) (z:=(-1001)) (w:=(-2355)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 3) 291713 576 (-5600) := join (a:=291713) (n:=192) (m:=384) (z:=(-2244)) (w:=(-3356)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 3) 292289 192 (-3291) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 3) 292481 192 (-6773) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 3) 292673 192 (-5937) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 3) 292481 384 (-12710) := join (a:=292481) (n:=192) (m:=192) (z:=(-6773)) (w:=(-5937)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 3) 292289 576 (-16001) := join (a:=292289) (n:=192) (m:=384) (z:=(-3291)) (w:=(-12710)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 3) 291713 1152 (-21601) := join (a:=291713) (n:=576) (m:=576) (z:=(-5600)) (w:=(-16001)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 3) 290753 2112 3 := join (a:=290753) (n:=960) (m:=1152) (z:=21604) (w:=(-21601)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 3) 292865 192 (-9980) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 3) 293057 192 (-10417) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 3) 292865 384 (-20397) := join (a:=292865) (n:=192) (m:=192) (z:=(-9980)) (w:=(-10417)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 3) 293249 192 (-7044) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 3) 293441 192 (-9322) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 3) 293633 192 (-4681) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 3) 293441 384 (-14003) := join (a:=293441) (n:=192) (m:=192) (z:=(-9322)) (w:=(-4681)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 3) 293249 576 (-21047) := join (a:=293249) (n:=192) (m:=384) (z:=(-7044)) (w:=(-14003)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 3) 292865 960 (-41444) := join (a:=292865) (n:=384) (m:=576) (z:=(-20397)) (w:=(-21047)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 3) 293825 192 (-3036) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 3) 294017 192 (-49) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 3) 294209 192 3083 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 3) 294017 384 3034 := join (a:=294017) (n:=192) (m:=192) (z:=(-49)) (w:=3083) s166_167 s167_168
private theorem s165_168 : Sum (candidate 3) 293825 576 (-2) := join (a:=293825) (n:=192) (m:=384) (z:=(-3036)) (w:=3034) s165_166 s166_168
private theorem s168_169 : Sum (candidate 3) 294401 192 6315 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 3) 294593 192 10071 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 3) 294785 128 4601 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 3) 294593 320 14672 := join (a:=294593) (n:=192) (m:=128) (z:=10071) (w:=4601) s169_170 s170_171
private theorem s168_171 : Sum (candidate 3) 294401 512 20987 := join (a:=294401) (n:=192) (m:=320) (z:=6315) (w:=14672) s168_169 s169_171
private theorem s165_171 : Sum (candidate 3) 293825 1088 20985 := join (a:=293825) (n:=576) (m:=512) (z:=(-2)) (w:=20987) s165_168 s168_171
private theorem s160_171 : Sum (candidate 3) 292865 2048 (-20459) := join (a:=292865) (n:=960) (m:=1088) (z:=(-41444)) (w:=20985) s160_165 s165_171
private theorem s149_171 : Sum (candidate 3) 290753 4160 (-20456) := join (a:=290753) (n:=2112) (m:=2048) (z:=3) (w:=(-20459)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 3) 286721 8192 199082 := join (a:=286721) (n:=4032) (m:=4160) (z:=219538) (w:=(-20456)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 3) 278465 16448 (-512796) := join (a:=278465) (n:=8256) (m:=8192) (z:=(-711878)) (w:=199082) s85_128 s128_171
private theorem s0_171 : Sum (candidate 3) 262145 32768 (-1582998) := join (a:=262145) (n:=16320) (m:=16448) (z:=(-1070202)) (w:=(-512796)) s0_85 s85_171
public theorem bound : Sum (candidate 3) 262145 32768 (-1582998) := s0_171
end ButheNumeric.Rect.RectHead3Part08
