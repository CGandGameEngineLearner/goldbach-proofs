module
public import RectOps
namespace ButheNumeric.Rect.RectHead3Part01
private theorem s0_1 : Sum (candidate 3) 32769 192 175774 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 3) 32961 192 168500 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 3) 32769 384 344274 := join (a:=32769) (n:=192) (m:=192) (z:=175774) (w:=168500) s0_1 s1_2
private theorem s2_3 : Sum (candidate 3) 33153 192 199244 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 3) 33345 192 170904 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 3) 33537 192 148214 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 3) 33345 384 319118 := join (a:=33345) (n:=192) (m:=192) (z:=170904) (w:=148214) s3_4 s4_5
private theorem s2_5 : Sum (candidate 3) 33153 576 518362 := join (a:=33153) (n:=192) (m:=384) (z:=199244) (w:=319118) s2_3 s3_5
private theorem s0_5 : Sum (candidate 3) 32769 960 862636 := join (a:=32769) (n:=384) (m:=576) (z:=344274) (w:=518362) s0_2 s2_5
private theorem s5_6 : Sum (candidate 3) 33729 192 131732 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 3) 33921 192 102981 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 3) 33729 384 234713 := join (a:=33729) (n:=192) (m:=192) (z:=131732) (w:=102981) s5_6 s6_7
private theorem s7_8 : Sum (candidate 3) 34113 192 55040 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 3) 34305 192 44083 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 3) 34497 192 37168 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 3) 34305 384 81251 := join (a:=34305) (n:=192) (m:=192) (z:=44083) (w:=37168) s8_9 s9_10
private theorem s7_10 : Sum (candidate 3) 34113 576 136291 := join (a:=34113) (n:=192) (m:=384) (z:=55040) (w:=81251) s7_8 s8_10
private theorem s5_10 : Sum (candidate 3) 33729 960 371004 := join (a:=33729) (n:=384) (m:=576) (z:=234713) (w:=136291) s5_7 s7_10
private theorem s0_10 : Sum (candidate 3) 32769 1920 1233640 := join (a:=32769) (n:=960) (m:=960) (z:=862636) (w:=371004) s0_5 s5_10
private theorem s10_11 : Sum (candidate 3) 34689 192 8227 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 3) 34881 192 6778 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 3) 34689 384 15005 := join (a:=34689) (n:=192) (m:=192) (z:=8227) (w:=6778) s10_11 s11_12
private theorem s12_13 : Sum (candidate 3) 35073 192 5596 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 3) 35265 192 (-17144) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 3) 35457 192 (-54679) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 3) 35265 384 (-71823) := join (a:=35265) (n:=192) (m:=192) (z:=(-17144)) (w:=(-54679)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 3) 35073 576 (-66227) := join (a:=35073) (n:=192) (m:=384) (z:=5596) (w:=(-71823)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 3) 34689 960 (-51222) := join (a:=34689) (n:=384) (m:=576) (z:=15005) (w:=(-66227)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 3) 35649 192 (-80817) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 3) 35841 192 (-60176) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 3) 36033 192 (-74360) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 3) 35841 384 (-134536) := join (a:=35841) (n:=192) (m:=192) (z:=(-60176)) (w:=(-74360)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 3) 35649 576 (-215353) := join (a:=35649) (n:=192) (m:=384) (z:=(-80817)) (w:=(-134536)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 3) 36225 192 (-60161) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 3) 36417 192 (-69010) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 3) 36609 192 (-64261) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 3) 36417 384 (-133271) := join (a:=36417) (n:=192) (m:=192) (z:=(-69010)) (w:=(-64261)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 3) 36225 576 (-193432) := join (a:=36225) (n:=192) (m:=384) (z:=(-60161)) (w:=(-133271)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 3) 35649 1152 (-408785) := join (a:=35649) (n:=576) (m:=576) (z:=(-215353)) (w:=(-193432)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 3) 34689 2112 (-460007) := join (a:=34689) (n:=960) (m:=1152) (z:=(-51222)) (w:=(-408785)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 3) 32769 4032 773633 := join (a:=32769) (n:=1920) (m:=2112) (z:=1233640) (w:=(-460007)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 3) 36801 192 (-48143) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 3) 36993 192 (-75980) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 3) 36801 384 (-124123) := join (a:=36801) (n:=192) (m:=192) (z:=(-48143)) (w:=(-75980)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 3) 37185 192 (-95882) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 3) 37377 192 (-85293) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 3) 37569 192 (-115853) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 3) 37377 384 (-201146) := join (a:=37377) (n:=192) (m:=192) (z:=(-85293)) (w:=(-115853)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 3) 37185 576 (-297028) := join (a:=37185) (n:=192) (m:=384) (z:=(-95882)) (w:=(-201146)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 3) 36801 960 (-421151) := join (a:=36801) (n:=384) (m:=576) (z:=(-124123)) (w:=(-297028)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 3) 37761 192 (-158862) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 3) 37953 192 (-129882) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 3) 37761 384 (-288744) := join (a:=37761) (n:=192) (m:=192) (z:=(-158862)) (w:=(-129882)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 3) 38145 192 (-140087) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 3) 38337 192 (-100284) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 3) 38529 192 (-54331) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 3) 38337 384 (-154615) := join (a:=38337) (n:=192) (m:=192) (z:=(-100284)) (w:=(-54331)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 3) 38145 576 (-294702) := join (a:=38145) (n:=192) (m:=384) (z:=(-140087)) (w:=(-154615)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 3) 37761 960 (-583446) := join (a:=37761) (n:=384) (m:=576) (z:=(-288744)) (w:=(-294702)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 3) 36801 1920 (-1004597) := join (a:=36801) (n:=960) (m:=960) (z:=(-421151)) (w:=(-583446)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 3) 38721 192 (-15217) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 3) 38913 192 30467 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 3) 38721 384 15250 := join (a:=38721) (n:=192) (m:=192) (z:=(-15217)) (w:=30467) s31_32 s32_33
private theorem s33_34 : Sum (candidate 3) 39105 192 40516 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 3) 39297 192 32681 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 3) 39489 192 14319 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 3) 39297 384 47000 := join (a:=39297) (n:=192) (m:=192) (z:=32681) (w:=14319) s34_35 s35_36
private theorem s33_36 : Sum (candidate 3) 39105 576 87516 := join (a:=39105) (n:=192) (m:=384) (z:=40516) (w:=47000) s33_34 s34_36
private theorem s31_36 : Sum (candidate 3) 38721 960 102766 := join (a:=38721) (n:=384) (m:=576) (z:=15250) (w:=87516) s31_33 s33_36
private theorem s36_37 : Sum (candidate 3) 39681 192 (-5932) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 3) 39873 192 (-5247) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 3) 40065 192 (-6655) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 3) 39873 384 (-11902) := join (a:=39873) (n:=192) (m:=192) (z:=(-5247)) (w:=(-6655)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 3) 39681 576 (-17834) := join (a:=39681) (n:=192) (m:=384) (z:=(-5932)) (w:=(-11902)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 3) 40257 192 (-26279) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 3) 40449 192 (-210) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 3) 40641 192 47555 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 3) 40449 384 47345 := join (a:=40449) (n:=192) (m:=192) (z:=(-210)) (w:=47555) s40_41 s41_42
private theorem s39_42 : Sum (candidate 3) 40257 576 21066 := join (a:=40257) (n:=192) (m:=384) (z:=(-26279)) (w:=47345) s39_40 s40_42
private theorem s36_42 : Sum (candidate 3) 39681 1152 3232 := join (a:=39681) (n:=576) (m:=576) (z:=(-17834)) (w:=21066) s36_39 s39_42
private theorem s31_42 : Sum (candidate 3) 38721 2112 105998 := join (a:=38721) (n:=960) (m:=1152) (z:=102766) (w:=3232) s31_36 s36_42
private theorem s21_42 : Sum (candidate 3) 36801 4032 (-898599) := join (a:=36801) (n:=1920) (m:=2112) (z:=(-1004597)) (w:=105998) s21_31 s31_42
private theorem s0_42 : Sum (candidate 3) 32769 8064 (-124966) := join (a:=32769) (n:=4032) (m:=4032) (z:=773633) (w:=(-898599)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 3) 40833 192 45250 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 3) 41025 192 19624 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 3) 40833 384 64874 := join (a:=40833) (n:=192) (m:=192) (z:=45250) (w:=19624) s42_43 s43_44
private theorem s44_45 : Sum (candidate 3) 41217 192 (-23472) := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 3) 41409 192 (-29647) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 3) 41601 192 (-34052) := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 3) 41409 384 (-63699) := join (a:=41409) (n:=192) (m:=192) (z:=(-29647)) (w:=(-34052)) s45_46 s46_47
private theorem s44_47 : Sum (candidate 3) 41217 576 (-87171) := join (a:=41217) (n:=192) (m:=384) (z:=(-23472)) (w:=(-63699)) s44_45 s45_47
private theorem s42_47 : Sum (candidate 3) 40833 960 (-22297) := join (a:=40833) (n:=384) (m:=576) (z:=64874) (w:=(-87171)) s42_44 s44_47
private theorem s47_48 : Sum (candidate 3) 41793 192 (-36383) := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 3) 41985 192 (-35767) := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 3) 41793 384 (-72150) := join (a:=41793) (n:=192) (m:=192) (z:=(-36383)) (w:=(-35767)) s47_48 s48_49
private theorem s49_50 : Sum (candidate 3) 42177 192 (-35886) := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 3) 42369 192 (-17140) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 3) 42561 192 (-517) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 3) 42369 384 (-17657) := join (a:=42369) (n:=192) (m:=192) (z:=(-17140)) (w:=(-517)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 3) 42177 576 (-53543) := join (a:=42177) (n:=192) (m:=384) (z:=(-35886)) (w:=(-17657)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 3) 41793 960 (-125693) := join (a:=41793) (n:=384) (m:=576) (z:=(-72150)) (w:=(-53543)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 3) 40833 1920 (-147990) := join (a:=40833) (n:=960) (m:=960) (z:=(-22297)) (w:=(-125693)) s42_47 s47_52
private theorem s52_53 : Sum (candidate 3) 42753 192 2443 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 3) 42945 192 (-30830) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 3) 42753 384 (-28387) := join (a:=42753) (n:=192) (m:=192) (z:=2443) (w:=(-30830)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 3) 43137 192 (-54839) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 3) 43329 192 (-43814) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 3) 43521 192 (-53069) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 3) 43329 384 (-96883) := join (a:=43329) (n:=192) (m:=192) (z:=(-43814)) (w:=(-53069)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 3) 43137 576 (-151722) := join (a:=43137) (n:=192) (m:=384) (z:=(-54839)) (w:=(-96883)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 3) 42753 960 (-180109) := join (a:=42753) (n:=384) (m:=576) (z:=(-28387)) (w:=(-151722)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 3) 43713 192 (-51399) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 3) 43905 192 (-33161) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 3) 44097 192 (-34531) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 3) 43905 384 (-67692) := join (a:=43905) (n:=192) (m:=192) (z:=(-33161)) (w:=(-34531)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 3) 43713 576 (-119091) := join (a:=43713) (n:=192) (m:=384) (z:=(-51399)) (w:=(-67692)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 3) 44289 192 (-19385) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 3) 44481 192 (-26986) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 3) 44673 192 (-80887) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 3) 44481 384 (-107873) := join (a:=44481) (n:=192) (m:=192) (z:=(-26986)) (w:=(-80887)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 3) 44289 576 (-127258) := join (a:=44289) (n:=192) (m:=384) (z:=(-19385)) (w:=(-107873)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 3) 43713 1152 (-246349) := join (a:=43713) (n:=576) (m:=576) (z:=(-119091)) (w:=(-127258)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 3) 42753 2112 (-426458) := join (a:=42753) (n:=960) (m:=1152) (z:=(-180109)) (w:=(-246349)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 3) 40833 4032 (-574448) := join (a:=40833) (n:=1920) (m:=2112) (z:=(-147990)) (w:=(-426458)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 3) 44865 192 (-79526) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 3) 45057 192 (-119366) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 3) 44865 384 (-198892) := join (a:=44865) (n:=192) (m:=192) (z:=(-79526)) (w:=(-119366)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 3) 45249 192 (-120887) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 3) 45441 192 (-137561) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 3) 45633 192 (-115982) := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 3) 45441 384 (-253543) := join (a:=45441) (n:=192) (m:=192) (z:=(-137561)) (w:=(-115982)) s66_67 s67_68
private theorem s65_68 : Sum (candidate 3) 45249 576 (-374430) := join (a:=45249) (n:=192) (m:=384) (z:=(-120887)) (w:=(-253543)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 3) 44865 960 (-573322) := join (a:=44865) (n:=384) (m:=576) (z:=(-198892)) (w:=(-374430)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 3) 45825 192 (-106948) := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 3) 46017 192 (-108093) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 3) 46209 192 (-127281) := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 3) 46017 384 (-235374) := join (a:=46017) (n:=192) (m:=192) (z:=(-108093)) (w:=(-127281)) s69_70 s70_71
private theorem s68_71 : Sum (candidate 3) 45825 576 (-342322) := join (a:=45825) (n:=192) (m:=384) (z:=(-106948)) (w:=(-235374)) s68_69 s69_71
private theorem s71_72 : Sum (candidate 3) 46401 192 (-144504) := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 3) 46593 192 (-156258) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 3) 46785 192 (-187454) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 3) 46593 384 (-343712) := join (a:=46593) (n:=192) (m:=192) (z:=(-156258)) (w:=(-187454)) s72_73 s73_74
private theorem s71_74 : Sum (candidate 3) 46401 576 (-488216) := join (a:=46401) (n:=192) (m:=384) (z:=(-144504)) (w:=(-343712)) s71_72 s72_74
private theorem s68_74 : Sum (candidate 3) 45825 1152 (-830538) := join (a:=45825) (n:=576) (m:=576) (z:=(-342322)) (w:=(-488216)) s68_71 s71_74
private theorem s63_74 : Sum (candidate 3) 44865 2112 (-1403860) := join (a:=44865) (n:=960) (m:=1152) (z:=(-573322)) (w:=(-830538)) s63_68 s68_74
private theorem s74_75 : Sum (candidate 3) 46977 192 (-148906) := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 3) 47169 192 (-112572) := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 3) 46977 384 (-261478) := join (a:=46977) (n:=192) (m:=192) (z:=(-148906)) (w:=(-112572)) s74_75 s75_76
private theorem s76_77 : Sum (candidate 3) 47361 192 (-60403) := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 3) 47553 192 (-39193) := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 3) 47745 192 (-37856) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 3) 47553 384 (-77049) := join (a:=47553) (n:=192) (m:=192) (z:=(-39193)) (w:=(-37856)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 3) 47361 576 (-137452) := join (a:=47361) (n:=192) (m:=384) (z:=(-60403)) (w:=(-77049)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 3) 46977 960 (-398930) := join (a:=46977) (n:=384) (m:=576) (z:=(-261478)) (w:=(-137452)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 3) 47937 192 21464 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 3) 48129 192 47879 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 3) 48321 192 63212 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 3) 48129 384 111091 := join (a:=48129) (n:=192) (m:=192) (z:=47879) (w:=63212) s80_81 s81_82
private theorem s79_82 : Sum (candidate 3) 47937 576 132555 := join (a:=47937) (n:=192) (m:=384) (z:=21464) (w:=111091) s79_80 s80_82
private theorem s82_83 : Sum (candidate 3) 48513 192 75027 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 3) 48705 192 106491 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 3) 48897 192 103592 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 3) 48705 384 210083 := join (a:=48705) (n:=192) (m:=192) (z:=106491) (w:=103592) s83_84 s84_85
private theorem s82_85 : Sum (candidate 3) 48513 576 285110 := join (a:=48513) (n:=192) (m:=384) (z:=75027) (w:=210083) s82_83 s83_85
private theorem s79_85 : Sum (candidate 3) 47937 1152 417665 := join (a:=47937) (n:=576) (m:=576) (z:=132555) (w:=285110) s79_82 s82_85
private theorem s74_85 : Sum (candidate 3) 46977 2112 18735 := join (a:=46977) (n:=960) (m:=1152) (z:=(-398930)) (w:=417665) s74_79 s79_85
private theorem s63_85 : Sum (candidate 3) 44865 4224 (-1385125) := join (a:=44865) (n:=2112) (m:=2112) (z:=(-1403860)) (w:=18735) s63_74 s74_85
private theorem s42_85 : Sum (candidate 3) 40833 8256 (-1959573) := join (a:=40833) (n:=4032) (m:=4224) (z:=(-574448)) (w:=(-1385125)) s42_63 s63_85
private theorem s0_85 : Sum (candidate 3) 32769 16320 (-2084539) := join (a:=32769) (n:=8064) (m:=8256) (z:=(-124966)) (w:=(-1959573)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 3) 49089 192 72611 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 3) 49281 192 82929 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 3) 49089 384 155540 := join (a:=49089) (n:=192) (m:=192) (z:=72611) (w:=82929) s85_86 s86_87
private theorem s87_88 : Sum (candidate 3) 49473 192 80004 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 3) 49665 192 110168 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 3) 49857 192 104032 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 3) 49665 384 214200 := join (a:=49665) (n:=192) (m:=192) (z:=110168) (w:=104032) s88_89 s89_90
private theorem s87_90 : Sum (candidate 3) 49473 576 294204 := join (a:=49473) (n:=192) (m:=384) (z:=80004) (w:=214200) s87_88 s88_90
private theorem s85_90 : Sum (candidate 3) 49089 960 449744 := join (a:=49089) (n:=384) (m:=576) (z:=155540) (w:=294204) s85_87 s87_90
private theorem s90_91 : Sum (candidate 3) 50049 192 111647 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 3) 50241 192 129980 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 3) 50049 384 241627 := join (a:=50049) (n:=192) (m:=192) (z:=111647) (w:=129980) s90_91 s91_92
private theorem s92_93 : Sum (candidate 3) 50433 192 143970 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 3) 50625 192 163854 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 3) 50817 192 180429 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 3) 50625 384 344283 := join (a:=50625) (n:=192) (m:=192) (z:=163854) (w:=180429) s93_94 s94_95
private theorem s92_95 : Sum (candidate 3) 50433 576 488253 := join (a:=50433) (n:=192) (m:=384) (z:=143970) (w:=344283) s92_93 s93_95
private theorem s90_95 : Sum (candidate 3) 50049 960 729880 := join (a:=50049) (n:=384) (m:=576) (z:=241627) (w:=488253) s90_92 s92_95
private theorem s85_95 : Sum (candidate 3) 49089 1920 1179624 := join (a:=49089) (n:=960) (m:=960) (z:=449744) (w:=729880) s85_90 s90_95
private theorem s95_96 : Sum (candidate 3) 51009 192 171396 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 3) 51201 192 179282 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 3) 51009 384 350678 := join (a:=51009) (n:=192) (m:=192) (z:=171396) (w:=179282) s95_96 s96_97
private theorem s97_98 : Sum (candidate 3) 51393 192 186930 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 3) 51585 192 175727 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 3) 51777 192 154138 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 3) 51585 384 329865 := join (a:=51585) (n:=192) (m:=192) (z:=175727) (w:=154138) s98_99 s99_100
private theorem s97_100 : Sum (candidate 3) 51393 576 516795 := join (a:=51393) (n:=192) (m:=384) (z:=186930) (w:=329865) s97_98 s98_100
private theorem s95_100 : Sum (candidate 3) 51009 960 867473 := join (a:=51009) (n:=384) (m:=576) (z:=350678) (w:=516795) s95_97 s97_100
private theorem s100_101 : Sum (candidate 3) 51969 192 131223 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 3) 52161 192 94814 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 3) 52353 192 65191 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 3) 52161 384 160005 := join (a:=52161) (n:=192) (m:=192) (z:=94814) (w:=65191) s101_102 s102_103
private theorem s100_103 : Sum (candidate 3) 51969 576 291228 := join (a:=51969) (n:=192) (m:=384) (z:=131223) (w:=160005) s100_101 s101_103
private theorem s103_104 : Sum (candidate 3) 52545 192 38102 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 3) 52737 192 42751 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 3) 52929 192 60233 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 3) 52737 384 102984 := join (a:=52737) (n:=192) (m:=192) (z:=42751) (w:=60233) s104_105 s105_106
private theorem s103_106 : Sum (candidate 3) 52545 576 141086 := join (a:=52545) (n:=192) (m:=384) (z:=38102) (w:=102984) s103_104 s104_106
private theorem s100_106 : Sum (candidate 3) 51969 1152 432314 := join (a:=51969) (n:=576) (m:=576) (z:=291228) (w:=141086) s100_103 s103_106
private theorem s95_106 : Sum (candidate 3) 51009 2112 1299787 := join (a:=51009) (n:=960) (m:=1152) (z:=867473) (w:=432314) s95_100 s100_106
private theorem s85_106 : Sum (candidate 3) 49089 4032 2479411 := join (a:=49089) (n:=1920) (m:=2112) (z:=1179624) (w:=1299787) s85_95 s95_106
private theorem s106_107 : Sum (candidate 3) 53121 192 65237 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 3) 53313 192 62225 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 3) 53121 384 127462 := join (a:=53121) (n:=192) (m:=192) (z:=65237) (w:=62225) s106_107 s107_108
private theorem s108_109 : Sum (candidate 3) 53505 192 46495 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 3) 53697 192 37918 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 3) 53889 192 33469 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 3) 53697 384 71387 := join (a:=53697) (n:=192) (m:=192) (z:=37918) (w:=33469) s109_110 s110_111
private theorem s108_111 : Sum (candidate 3) 53505 576 117882 := join (a:=53505) (n:=192) (m:=384) (z:=46495) (w:=71387) s108_109 s109_111
private theorem s106_111 : Sum (candidate 3) 53121 960 245344 := join (a:=53121) (n:=384) (m:=576) (z:=127462) (w:=117882) s106_108 s108_111
private theorem s111_112 : Sum (candidate 3) 54081 192 34872 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 3) 54273 192 24323 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 3) 54465 192 35364 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 3) 54273 384 59687 := join (a:=54273) (n:=192) (m:=192) (z:=24323) (w:=35364) s112_113 s113_114
private theorem s111_114 : Sum (candidate 3) 54081 576 94559 := join (a:=54081) (n:=192) (m:=384) (z:=34872) (w:=59687) s111_112 s112_114
private theorem s114_115 : Sum (candidate 3) 54657 192 46990 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 3) 54849 192 43789 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 3) 55041 192 44305 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 3) 54849 384 88094 := join (a:=54849) (n:=192) (m:=192) (z:=43789) (w:=44305) s115_116 s116_117
private theorem s114_117 : Sum (candidate 3) 54657 576 135084 := join (a:=54657) (n:=192) (m:=384) (z:=46990) (w:=88094) s114_115 s115_117
private theorem s111_117 : Sum (candidate 3) 54081 1152 229643 := join (a:=54081) (n:=576) (m:=576) (z:=94559) (w:=135084) s111_114 s114_117
private theorem s106_117 : Sum (candidate 3) 53121 2112 474987 := join (a:=53121) (n:=960) (m:=1152) (z:=245344) (w:=229643) s106_111 s111_117
private theorem s117_118 : Sum (candidate 3) 55233 192 28256 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 3) 55425 192 40793 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 3) 55233 384 69049 := join (a:=55233) (n:=192) (m:=192) (z:=28256) (w:=40793) s117_118 s118_119
private theorem s119_120 : Sum (candidate 3) 55617 192 39917 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 3) 55809 192 46106 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 3) 56001 192 28101 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 3) 55809 384 74207 := join (a:=55809) (n:=192) (m:=192) (z:=46106) (w:=28101) s120_121 s121_122
private theorem s119_122 : Sum (candidate 3) 55617 576 114124 := join (a:=55617) (n:=192) (m:=384) (z:=39917) (w:=74207) s119_120 s120_122
private theorem s117_122 : Sum (candidate 3) 55233 960 183173 := join (a:=55233) (n:=384) (m:=576) (z:=69049) (w:=114124) s117_119 s119_122
private theorem s122_123 : Sum (candidate 3) 56193 192 44174 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 3) 56385 192 71940 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 3) 56577 192 87060 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 3) 56385 384 159000 := join (a:=56385) (n:=192) (m:=192) (z:=71940) (w:=87060) s123_124 s124_125
private theorem s122_125 : Sum (candidate 3) 56193 576 203174 := join (a:=56193) (n:=192) (m:=384) (z:=44174) (w:=159000) s122_123 s123_125
private theorem s125_126 : Sum (candidate 3) 56769 192 92976 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 3) 56961 192 98057 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 3) 57153 192 99970 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 3) 56961 384 198027 := join (a:=56961) (n:=192) (m:=192) (z:=98057) (w:=99970) s126_127 s127_128
private theorem s125_128 : Sum (candidate 3) 56769 576 291003 := join (a:=56769) (n:=192) (m:=384) (z:=92976) (w:=198027) s125_126 s126_128
private theorem s122_128 : Sum (candidate 3) 56193 1152 494177 := join (a:=56193) (n:=576) (m:=576) (z:=203174) (w:=291003) s122_125 s125_128
private theorem s117_128 : Sum (candidate 3) 55233 2112 677350 := join (a:=55233) (n:=960) (m:=1152) (z:=183173) (w:=494177) s117_122 s122_128
private theorem s106_128 : Sum (candidate 3) 53121 4224 1152337 := join (a:=53121) (n:=2112) (m:=2112) (z:=474987) (w:=677350) s106_117 s117_128
private theorem s85_128 : Sum (candidate 3) 49089 8256 3631748 := join (a:=49089) (n:=4032) (m:=4224) (z:=2479411) (w:=1152337) s85_106 s106_128
private theorem s128_129 : Sum (candidate 3) 57345 192 93967 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 3) 57537 192 89500 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 3) 57345 384 183467 := join (a:=57345) (n:=192) (m:=192) (z:=93967) (w:=89500) s128_129 s129_130
private theorem s130_131 : Sum (candidate 3) 57729 192 73609 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 3) 57921 192 70825 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 3) 58113 192 47295 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 3) 57921 384 118120 := join (a:=57921) (n:=192) (m:=192) (z:=70825) (w:=47295) s131_132 s132_133
private theorem s130_133 : Sum (candidate 3) 57729 576 191729 := join (a:=57729) (n:=192) (m:=384) (z:=73609) (w:=118120) s130_131 s131_133
private theorem s128_133 : Sum (candidate 3) 57345 960 375196 := join (a:=57345) (n:=384) (m:=576) (z:=183467) (w:=191729) s128_130 s130_133
private theorem s133_134 : Sum (candidate 3) 58305 192 58410 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 3) 58497 192 78522 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 3) 58305 384 136932 := join (a:=58305) (n:=192) (m:=192) (z:=58410) (w:=78522) s133_134 s134_135
private theorem s135_136 : Sum (candidate 3) 58689 192 56502 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 3) 58881 192 36776 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 3) 59073 192 14905 := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 3) 58881 384 51681 := join (a:=58881) (n:=192) (m:=192) (z:=36776) (w:=14905) s136_137 s137_138
private theorem s135_138 : Sum (candidate 3) 58689 576 108183 := join (a:=58689) (n:=192) (m:=384) (z:=56502) (w:=51681) s135_136 s136_138
private theorem s133_138 : Sum (candidate 3) 58305 960 245115 := join (a:=58305) (n:=384) (m:=576) (z:=136932) (w:=108183) s133_135 s135_138
private theorem s128_138 : Sum (candidate 3) 57345 1920 620311 := join (a:=57345) (n:=960) (m:=960) (z:=375196) (w:=245115) s128_133 s133_138
private theorem s138_139 : Sum (candidate 3) 59265 192 (-7963) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 3) 59457 192 (-26094) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 3) 59265 384 (-34057) := join (a:=59265) (n:=192) (m:=192) (z:=(-7963)) (w:=(-26094)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 3) 59649 192 (-17814) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 3) 59841 192 (-42965) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 3) 60033 192 (-72368) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 3) 59841 384 (-115333) := join (a:=59841) (n:=192) (m:=192) (z:=(-42965)) (w:=(-72368)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 3) 59649 576 (-133147) := join (a:=59649) (n:=192) (m:=384) (z:=(-17814)) (w:=(-115333)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 3) 59265 960 (-167204) := join (a:=59265) (n:=384) (m:=576) (z:=(-34057)) (w:=(-133147)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 3) 60225 192 (-71949) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 3) 60417 192 (-93317) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 3) 60609 192 (-88374) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 3) 60417 384 (-181691) := join (a:=60417) (n:=192) (m:=192) (z:=(-93317)) (w:=(-88374)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 3) 60225 576 (-253640) := join (a:=60225) (n:=192) (m:=384) (z:=(-71949)) (w:=(-181691)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 3) 60801 192 (-101509) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 3) 60993 192 (-102631) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 3) 61185 192 (-95255) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 3) 60993 384 (-197886) := join (a:=60993) (n:=192) (m:=192) (z:=(-102631)) (w:=(-95255)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 3) 60801 576 (-299395) := join (a:=60801) (n:=192) (m:=384) (z:=(-101509)) (w:=(-197886)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 3) 60225 1152 (-553035) := join (a:=60225) (n:=576) (m:=576) (z:=(-253640)) (w:=(-299395)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 3) 59265 2112 (-720239) := join (a:=59265) (n:=960) (m:=1152) (z:=(-167204)) (w:=(-553035)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 3) 57345 4032 (-99928) := join (a:=57345) (n:=1920) (m:=2112) (z:=620311) (w:=(-720239)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 3) 61377 192 (-98374) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 3) 61569 192 (-106737) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 3) 61377 384 (-205111) := join (a:=61377) (n:=192) (m:=192) (z:=(-98374)) (w:=(-106737)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 3) 61761 192 (-139885) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 3) 61953 192 (-139101) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 3) 62145 192 (-134392) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 3) 61953 384 (-273493) := join (a:=61953) (n:=192) (m:=192) (z:=(-139101)) (w:=(-134392)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 3) 61761 576 (-413378) := join (a:=61761) (n:=192) (m:=384) (z:=(-139885)) (w:=(-273493)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 3) 61377 960 (-618489) := join (a:=61377) (n:=384) (m:=576) (z:=(-205111)) (w:=(-413378)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 3) 62337 192 (-140670) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 3) 62529 192 (-126591) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 3) 62721 192 (-136176) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 3) 62529 384 (-262767) := join (a:=62529) (n:=192) (m:=192) (z:=(-126591)) (w:=(-136176)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 3) 62337 576 (-403437) := join (a:=62337) (n:=192) (m:=384) (z:=(-140670)) (w:=(-262767)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 3) 62913 192 (-130997) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 3) 63105 192 (-130196) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 3) 63297 192 (-128939) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 3) 63105 384 (-259135) := join (a:=63105) (n:=192) (m:=192) (z:=(-130196)) (w:=(-128939)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 3) 62913 576 (-390132) := join (a:=62913) (n:=192) (m:=384) (z:=(-130997)) (w:=(-259135)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 3) 62337 1152 (-793569) := join (a:=62337) (n:=576) (m:=576) (z:=(-403437)) (w:=(-390132)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 3) 61377 2112 (-1412058) := join (a:=61377) (n:=960) (m:=1152) (z:=(-618489)) (w:=(-793569)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 3) 63489 192 (-119607) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 3) 63681 192 (-117522) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 3) 63489 384 (-237129) := join (a:=63489) (n:=192) (m:=192) (z:=(-119607)) (w:=(-117522)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 3) 63873 192 (-103785) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 3) 64065 192 (-75107) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 3) 64257 192 (-74072) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 3) 64065 384 (-149179) := join (a:=64065) (n:=192) (m:=192) (z:=(-75107)) (w:=(-74072)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 3) 63873 576 (-252964) := join (a:=63873) (n:=192) (m:=384) (z:=(-103785)) (w:=(-149179)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 3) 63489 960 (-490093) := join (a:=63489) (n:=384) (m:=576) (z:=(-237129)) (w:=(-252964)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 3) 64449 192 (-72986) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 3) 64641 192 (-75861) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 3) 64833 192 (-80385) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 3) 64641 384 (-156246) := join (a:=64641) (n:=192) (m:=192) (z:=(-75861)) (w:=(-80385)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 3) 64449 576 (-229232) := join (a:=64449) (n:=192) (m:=384) (z:=(-72986)) (w:=(-156246)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 3) 65025 192 (-83161) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 3) 65217 192 (-100818) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 3) 65409 128 (-80624) := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 3) 65217 320 (-181442) := join (a:=65217) (n:=192) (m:=128) (z:=(-100818)) (w:=(-80624)) s169_170 s170_171
private theorem s168_171 : Sum (candidate 3) 65025 512 (-264603) := join (a:=65025) (n:=192) (m:=320) (z:=(-83161)) (w:=(-181442)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 3) 64449 1088 (-493835) := join (a:=64449) (n:=576) (m:=512) (z:=(-229232)) (w:=(-264603)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 3) 63489 2048 (-983928) := join (a:=63489) (n:=960) (m:=1088) (z:=(-490093)) (w:=(-493835)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 3) 61377 4160 (-2395986) := join (a:=61377) (n:=2112) (m:=2048) (z:=(-1412058)) (w:=(-983928)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 3) 57345 8192 (-2495914) := join (a:=57345) (n:=4032) (m:=4160) (z:=(-99928)) (w:=(-2395986)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 3) 49089 16448 1135834 := join (a:=49089) (n:=8256) (m:=8192) (z:=3631748) (w:=(-2495914)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 3) 32769 32768 (-948705) := join (a:=32769) (n:=16320) (m:=16448) (z:=(-2084539)) (w:=1135834) s0_85 s85_171
public theorem bound : Sum (candidate 3) 32769 32768 (-948705) := s0_171
end ButheNumeric.Rect.RectHead3Part01
