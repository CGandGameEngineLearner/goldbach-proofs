module
public import RectOps
namespace ButheNumeric.Rect.RectHead17Part01
private theorem s0_1 : Sum (candidate 17) 32769 192 96844 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 17) 32961 192 85524 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 17) 32769 384 182368 := join (a:=32769) (n:=192) (m:=192) (z:=96844) (w:=85524) s0_1 s1_2
private theorem s2_3 : Sum (candidate 17) 33153 192 85500 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 17) 33345 192 68175 := checked (by decide +kernel)
private theorem s2_4 : Sum (candidate 17) 33153 384 153675 := join (a:=33153) (n:=192) (m:=192) (z:=85500) (w:=68175) s2_3 s3_4
private theorem s0_4 : Sum (candidate 17) 32769 768 336043 := join (a:=32769) (n:=384) (m:=384) (z:=182368) (w:=153675) s0_2 s2_4
private theorem s4_5 : Sum (candidate 17) 33537 192 58639 := checked (by decide +kernel)
private theorem s5_6 : Sum (candidate 17) 33729 192 63995 := checked (by decide +kernel)
private theorem s4_6 : Sum (candidate 17) 33537 384 122634 := join (a:=33537) (n:=192) (m:=192) (z:=58639) (w:=63995) s4_5 s5_6
private theorem s6_7 : Sum (candidate 17) 33921 192 46855 := checked (by decide +kernel)
private theorem s7_8 : Sum (candidate 17) 34113 192 25283 := checked (by decide +kernel)
private theorem s6_8 : Sum (candidate 17) 33921 384 72138 := join (a:=33921) (n:=192) (m:=192) (z:=46855) (w:=25283) s6_7 s7_8
private theorem s4_8 : Sum (candidate 17) 33537 768 194772 := join (a:=33537) (n:=384) (m:=384) (z:=122634) (w:=72138) s4_6 s6_8
private theorem s0_8 : Sum (candidate 17) 32769 1536 530815 := join (a:=32769) (n:=768) (m:=768) (z:=336043) (w:=194772) s0_4 s4_8
private theorem s8_9 : Sum (candidate 17) 34305 192 14507 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 17) 34497 192 22648 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 17) 34305 384 37155 := join (a:=34305) (n:=192) (m:=192) (z:=14507) (w:=22648) s8_9 s9_10
private theorem s10_11 : Sum (candidate 17) 34689 192 38621 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 17) 34881 192 24854 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 17) 34689 384 63475 := join (a:=34689) (n:=192) (m:=192) (z:=38621) (w:=24854) s10_11 s11_12
private theorem s8_12 : Sum (candidate 17) 34305 768 100630 := join (a:=34305) (n:=384) (m:=384) (z:=37155) (w:=63475) s8_10 s10_12
private theorem s12_13 : Sum (candidate 17) 35073 192 23971 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 17) 35265 192 31284 := checked (by decide +kernel)
private theorem s12_14 : Sum (candidate 17) 35073 384 55255 := join (a:=35073) (n:=192) (m:=192) (z:=23971) (w:=31284) s12_13 s13_14
private theorem s14_15 : Sum (candidate 17) 35457 192 37466 := checked (by decide +kernel)
private theorem s15_16 : Sum (candidate 17) 35649 192 35839 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 17) 35841 192 16533 := checked (by decide +kernel)
private theorem s15_17 : Sum (candidate 17) 35649 384 52372 := join (a:=35649) (n:=192) (m:=192) (z:=35839) (w:=16533) s15_16 s16_17
private theorem s14_17 : Sum (candidate 17) 35457 576 89838 := join (a:=35457) (n:=192) (m:=384) (z:=37466) (w:=52372) s14_15 s15_17
private theorem s12_17 : Sum (candidate 17) 35073 960 145093 := join (a:=35073) (n:=384) (m:=576) (z:=55255) (w:=89838) s12_14 s14_17
private theorem s8_17 : Sum (candidate 17) 34305 1728 245723 := join (a:=34305) (n:=768) (m:=960) (z:=100630) (w:=145093) s8_12 s12_17
private theorem s0_17 : Sum (candidate 17) 32769 3264 776538 := join (a:=32769) (n:=1536) (m:=1728) (z:=530815) (w:=245723) s0_8 s8_17
private theorem s17_18 : Sum (candidate 17) 36033 192 31105 := checked (by decide +kernel)
private theorem s18_19 : Sum (candidate 17) 36225 192 36694 := checked (by decide +kernel)
private theorem s17_19 : Sum (candidate 17) 36033 384 67799 := join (a:=36033) (n:=192) (m:=192) (z:=31105) (w:=36694) s17_18 s18_19
private theorem s19_20 : Sum (candidate 17) 36417 192 31576 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 17) 36609 192 30042 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 17) 36417 384 61618 := join (a:=36417) (n:=192) (m:=192) (z:=31576) (w:=30042) s19_20 s20_21
private theorem s17_21 : Sum (candidate 17) 36033 768 129417 := join (a:=36033) (n:=384) (m:=384) (z:=67799) (w:=61618) s17_19 s19_21
private theorem s21_22 : Sum (candidate 17) 36801 192 31819 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 17) 36993 192 19624 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 17) 36801 384 51443 := join (a:=36801) (n:=192) (m:=192) (z:=31819) (w:=19624) s21_22 s22_23
private theorem s23_24 : Sum (candidate 17) 37185 192 6302 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 17) 37377 192 1311 := checked (by decide +kernel)
private theorem s23_25 : Sum (candidate 17) 37185 384 7613 := join (a:=37185) (n:=192) (m:=192) (z:=6302) (w:=1311) s23_24 s24_25
private theorem s21_25 : Sum (candidate 17) 36801 768 59056 := join (a:=36801) (n:=384) (m:=384) (z:=51443) (w:=7613) s21_23 s23_25
private theorem s17_25 : Sum (candidate 17) 36033 1536 188473 := join (a:=36033) (n:=768) (m:=768) (z:=129417) (w:=59056) s17_21 s21_25
private theorem s25_26 : Sum (candidate 17) 37569 192 (-5009) := checked (by decide +kernel)
private theorem s26_27 : Sum (candidate 17) 37761 192 (-15182) := checked (by decide +kernel)
private theorem s25_27 : Sum (candidate 17) 37569 384 (-20191) := join (a:=37569) (n:=192) (m:=192) (z:=(-5009)) (w:=(-15182)) s25_26 s26_27
private theorem s27_28 : Sum (candidate 17) 37953 192 (-23375) := checked (by decide +kernel)
private theorem s28_29 : Sum (candidate 17) 38145 192 (-32504) := checked (by decide +kernel)
private theorem s27_29 : Sum (candidate 17) 37953 384 (-55879) := join (a:=37953) (n:=192) (m:=192) (z:=(-23375)) (w:=(-32504)) s27_28 s28_29
private theorem s25_29 : Sum (candidate 17) 37569 768 (-76070) := join (a:=37569) (n:=384) (m:=384) (z:=(-20191)) (w:=(-55879)) s25_27 s27_29
private theorem s29_30 : Sum (candidate 17) 38337 192 (-40285) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 17) 38529 192 (-51586) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 17) 38337 384 (-91871) := join (a:=38337) (n:=192) (m:=192) (z:=(-40285)) (w:=(-51586)) s29_30 s30_31
private theorem s31_32 : Sum (candidate 17) 38721 192 (-61641) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 17) 38913 192 (-60382) := checked (by decide +kernel)
private theorem s33_34 : Sum (candidate 17) 39105 192 (-62461) := checked (by decide +kernel)
private theorem s32_34 : Sum (candidate 17) 38913 384 (-122843) := join (a:=38913) (n:=192) (m:=192) (z:=(-60382)) (w:=(-62461)) s32_33 s33_34
private theorem s31_34 : Sum (candidate 17) 38721 576 (-184484) := join (a:=38721) (n:=192) (m:=384) (z:=(-61641)) (w:=(-122843)) s31_32 s32_34
private theorem s29_34 : Sum (candidate 17) 38337 960 (-276355) := join (a:=38337) (n:=384) (m:=576) (z:=(-91871)) (w:=(-184484)) s29_31 s31_34
private theorem s25_34 : Sum (candidate 17) 37569 1728 (-352425) := join (a:=37569) (n:=768) (m:=960) (z:=(-76070)) (w:=(-276355)) s25_29 s29_34
private theorem s17_34 : Sum (candidate 17) 36033 3264 (-163952) := join (a:=36033) (n:=1536) (m:=1728) (z:=188473) (w:=(-352425)) s17_25 s25_34
private theorem s0_34 : Sum (candidate 17) 32769 6528 612586 := join (a:=32769) (n:=3264) (m:=3264) (z:=776538) (w:=(-163952)) s0_17 s17_34
private theorem s34_35 : Sum (candidate 17) 39297 192 (-57257) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 17) 39489 192 (-26489) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 17) 39297 384 (-83746) := join (a:=39297) (n:=192) (m:=192) (z:=(-57257)) (w:=(-26489)) s34_35 s35_36
private theorem s36_37 : Sum (candidate 17) 39681 192 (-14385) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 17) 39873 192 (-8694) := checked (by decide +kernel)
private theorem s36_38 : Sum (candidate 17) 39681 384 (-23079) := join (a:=39681) (n:=192) (m:=192) (z:=(-14385)) (w:=(-8694)) s36_37 s37_38
private theorem s34_38 : Sum (candidate 17) 39297 768 (-106825) := join (a:=39297) (n:=384) (m:=384) (z:=(-83746)) (w:=(-23079)) s34_36 s36_38
private theorem s38_39 : Sum (candidate 17) 40065 192 (-15328) := checked (by decide +kernel)
private theorem s39_40 : Sum (candidate 17) 40257 192 (-16122) := checked (by decide +kernel)
private theorem s38_40 : Sum (candidate 17) 40065 384 (-31450) := join (a:=40065) (n:=192) (m:=192) (z:=(-15328)) (w:=(-16122)) s38_39 s39_40
private theorem s40_41 : Sum (candidate 17) 40449 192 (-4022) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 17) 40641 192 (-12989) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 17) 40449 384 (-17011) := join (a:=40449) (n:=192) (m:=192) (z:=(-4022)) (w:=(-12989)) s40_41 s41_42
private theorem s38_42 : Sum (candidate 17) 40065 768 (-48461) := join (a:=40065) (n:=384) (m:=384) (z:=(-31450)) (w:=(-17011)) s38_40 s40_42
private theorem s34_42 : Sum (candidate 17) 39297 1536 (-155286) := join (a:=39297) (n:=768) (m:=768) (z:=(-106825)) (w:=(-48461)) s34_38 s38_42
private theorem s42_43 : Sum (candidate 17) 40833 192 (-12926) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 17) 41025 192 1433 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 17) 40833 384 (-11493) := join (a:=40833) (n:=192) (m:=192) (z:=(-12926)) (w:=1433) s42_43 s43_44
private theorem s44_45 : Sum (candidate 17) 41217 192 8831 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 17) 41409 192 (-5964) := checked (by decide +kernel)
private theorem s44_46 : Sum (candidate 17) 41217 384 2867 := join (a:=41217) (n:=192) (m:=192) (z:=8831) (w:=(-5964)) s44_45 s45_46
private theorem s42_46 : Sum (candidate 17) 40833 768 (-8626) := join (a:=40833) (n:=384) (m:=384) (z:=(-11493)) (w:=2867) s42_44 s44_46
private theorem s46_47 : Sum (candidate 17) 41601 192 (-26277) := checked (by decide +kernel)
private theorem s47_48 : Sum (candidate 17) 41793 192 (-35815) := checked (by decide +kernel)
private theorem s46_48 : Sum (candidate 17) 41601 384 (-62092) := join (a:=41601) (n:=192) (m:=192) (z:=(-26277)) (w:=(-35815)) s46_47 s47_48
private theorem s48_49 : Sum (candidate 17) 41985 192 (-31558) := checked (by decide +kernel)
private theorem s49_50 : Sum (candidate 17) 42177 192 (-19394) := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 17) 42369 192 (-20067) := checked (by decide +kernel)
private theorem s49_51 : Sum (candidate 17) 42177 384 (-39461) := join (a:=42177) (n:=192) (m:=192) (z:=(-19394)) (w:=(-20067)) s49_50 s50_51
private theorem s48_51 : Sum (candidate 17) 41985 576 (-71019) := join (a:=41985) (n:=192) (m:=384) (z:=(-31558)) (w:=(-39461)) s48_49 s49_51
private theorem s46_51 : Sum (candidate 17) 41601 960 (-133111) := join (a:=41601) (n:=384) (m:=576) (z:=(-62092)) (w:=(-71019)) s46_48 s48_51
private theorem s42_51 : Sum (candidate 17) 40833 1728 (-141737) := join (a:=40833) (n:=768) (m:=960) (z:=(-8626)) (w:=(-133111)) s42_46 s46_51
private theorem s34_51 : Sum (candidate 17) 39297 3264 (-297023) := join (a:=39297) (n:=1536) (m:=1728) (z:=(-155286)) (w:=(-141737)) s34_42 s42_51
private theorem s51_52 : Sum (candidate 17) 42561 192 (-14623) := checked (by decide +kernel)
private theorem s52_53 : Sum (candidate 17) 42753 192 (-5141) := checked (by decide +kernel)
private theorem s51_53 : Sum (candidate 17) 42561 384 (-19764) := join (a:=42561) (n:=192) (m:=192) (z:=(-14623)) (w:=(-5141)) s51_52 s52_53
private theorem s53_54 : Sum (candidate 17) 42945 192 1089 := checked (by decide +kernel)
private theorem s54_55 : Sum (candidate 17) 43137 192 588 := checked (by decide +kernel)
private theorem s53_55 : Sum (candidate 17) 42945 384 1677 := join (a:=42945) (n:=192) (m:=192) (z:=1089) (w:=588) s53_54 s54_55
private theorem s51_55 : Sum (candidate 17) 42561 768 (-18087) := join (a:=42561) (n:=384) (m:=384) (z:=(-19764)) (w:=1677) s51_53 s53_55
private theorem s55_56 : Sum (candidate 17) 43329 192 (-2921) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 17) 43521 192 (-12421) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 17) 43329 384 (-15342) := join (a:=43329) (n:=192) (m:=192) (z:=(-2921)) (w:=(-12421)) s55_56 s56_57
private theorem s57_58 : Sum (candidate 17) 43713 192 (-18933) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 17) 43905 192 (-5463) := checked (by decide +kernel)
private theorem s57_59 : Sum (candidate 17) 43713 384 (-24396) := join (a:=43713) (n:=192) (m:=192) (z:=(-18933)) (w:=(-5463)) s57_58 s58_59
private theorem s55_59 : Sum (candidate 17) 43329 768 (-39738) := join (a:=43329) (n:=384) (m:=384) (z:=(-15342)) (w:=(-24396)) s55_57 s57_59
private theorem s51_59 : Sum (candidate 17) 42561 1536 (-57825) := join (a:=42561) (n:=768) (m:=768) (z:=(-18087)) (w:=(-39738)) s51_55 s55_59
private theorem s59_60 : Sum (candidate 17) 44097 192 (-5331) := checked (by decide +kernel)
private theorem s60_61 : Sum (candidate 17) 44289 192 (-24747) := checked (by decide +kernel)
private theorem s59_61 : Sum (candidate 17) 44097 384 (-30078) := join (a:=44097) (n:=192) (m:=192) (z:=(-5331)) (w:=(-24747)) s59_60 s60_61
private theorem s61_62 : Sum (candidate 17) 44481 192 (-21748) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 17) 44673 192 (-18453) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 17) 44481 384 (-40201) := join (a:=44481) (n:=192) (m:=192) (z:=(-21748)) (w:=(-18453)) s61_62 s62_63
private theorem s59_63 : Sum (candidate 17) 44097 768 (-70279) := join (a:=44097) (n:=384) (m:=384) (z:=(-30078)) (w:=(-40201)) s59_61 s61_63
private theorem s63_64 : Sum (candidate 17) 44865 192 (-17530) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 17) 45057 192 (-20558) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 17) 44865 384 (-38088) := join (a:=44865) (n:=192) (m:=192) (z:=(-17530)) (w:=(-20558)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 17) 45249 192 (-22843) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 17) 45441 192 (-32531) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 17) 45633 192 (-37572) := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 17) 45441 384 (-70103) := join (a:=45441) (n:=192) (m:=192) (z:=(-32531)) (w:=(-37572)) s66_67 s67_68
private theorem s65_68 : Sum (candidate 17) 45249 576 (-92946) := join (a:=45249) (n:=192) (m:=384) (z:=(-22843)) (w:=(-70103)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 17) 44865 960 (-131034) := join (a:=44865) (n:=384) (m:=576) (z:=(-38088)) (w:=(-92946)) s63_65 s65_68
private theorem s59_68 : Sum (candidate 17) 44097 1728 (-201313) := join (a:=44097) (n:=768) (m:=960) (z:=(-70279)) (w:=(-131034)) s59_63 s63_68
private theorem s51_68 : Sum (candidate 17) 42561 3264 (-259138) := join (a:=42561) (n:=1536) (m:=1728) (z:=(-57825)) (w:=(-201313)) s51_59 s59_68
private theorem s34_68 : Sum (candidate 17) 39297 6528 (-556161) := join (a:=39297) (n:=3264) (m:=3264) (z:=(-297023)) (w:=(-259138)) s34_51 s51_68
private theorem s0_68 : Sum (candidate 17) 32769 13056 56425 := join (a:=32769) (n:=6528) (m:=6528) (z:=612586) (w:=(-556161)) s0_34 s34_68
private theorem s68_69 : Sum (candidate 17) 45825 192 (-30434) := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 17) 46017 192 (-24776) := checked (by decide +kernel)
private theorem s68_70 : Sum (candidate 17) 45825 384 (-55210) := join (a:=45825) (n:=192) (m:=192) (z:=(-30434)) (w:=(-24776)) s68_69 s69_70
private theorem s70_71 : Sum (candidate 17) 46209 192 (-36412) := checked (by decide +kernel)
private theorem s71_72 : Sum (candidate 17) 46401 192 (-30764) := checked (by decide +kernel)
private theorem s70_72 : Sum (candidate 17) 46209 384 (-67176) := join (a:=46209) (n:=192) (m:=192) (z:=(-36412)) (w:=(-30764)) s70_71 s71_72
private theorem s68_72 : Sum (candidate 17) 45825 768 (-122386) := join (a:=45825) (n:=384) (m:=384) (z:=(-55210)) (w:=(-67176)) s68_70 s70_72
private theorem s72_73 : Sum (candidate 17) 46593 192 (-21955) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 17) 46785 192 (-11132) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 17) 46593 384 (-33087) := join (a:=46593) (n:=192) (m:=192) (z:=(-21955)) (w:=(-11132)) s72_73 s73_74
private theorem s74_75 : Sum (candidate 17) 46977 192 (-2133) := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 17) 47169 192 8291 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 17) 46977 384 6158 := join (a:=46977) (n:=192) (m:=192) (z:=(-2133)) (w:=8291) s74_75 s75_76
private theorem s72_76 : Sum (candidate 17) 46593 768 (-26929) := join (a:=46593) (n:=384) (m:=384) (z:=(-33087)) (w:=6158) s72_74 s74_76
private theorem s68_76 : Sum (candidate 17) 45825 1536 (-149315) := join (a:=45825) (n:=768) (m:=768) (z:=(-122386)) (w:=(-26929)) s68_72 s72_76
private theorem s76_77 : Sum (candidate 17) 47361 192 9591 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 17) 47553 192 555 := checked (by decide +kernel)
private theorem s76_78 : Sum (candidate 17) 47361 384 10146 := join (a:=47361) (n:=192) (m:=192) (z:=9591) (w:=555) s76_77 s77_78
private theorem s78_79 : Sum (candidate 17) 47745 192 (-12799) := checked (by decide +kernel)
private theorem s79_80 : Sum (candidate 17) 47937 192 (-12535) := checked (by decide +kernel)
private theorem s78_80 : Sum (candidate 17) 47745 384 (-25334) := join (a:=47745) (n:=192) (m:=192) (z:=(-12799)) (w:=(-12535)) s78_79 s79_80
private theorem s76_80 : Sum (candidate 17) 47361 768 (-15188) := join (a:=47361) (n:=384) (m:=384) (z:=10146) (w:=(-25334)) s76_78 s78_80
private theorem s80_81 : Sum (candidate 17) 48129 192 (-20153) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 17) 48321 192 (-15433) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 17) 48129 384 (-35586) := join (a:=48129) (n:=192) (m:=192) (z:=(-20153)) (w:=(-15433)) s80_81 s81_82
private theorem s82_83 : Sum (candidate 17) 48513 192 (-4831) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 17) 48705 192 (-14643) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 17) 48897 192 (-25607) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 17) 48705 384 (-40250) := join (a:=48705) (n:=192) (m:=192) (z:=(-14643)) (w:=(-25607)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 17) 48513 576 (-45081) := join (a:=48513) (n:=192) (m:=384) (z:=(-4831)) (w:=(-40250)) s82_83 s83_85
private theorem s80_85 : Sum (candidate 17) 48129 960 (-80667) := join (a:=48129) (n:=384) (m:=576) (z:=(-35586)) (w:=(-45081)) s80_82 s82_85
private theorem s76_85 : Sum (candidate 17) 47361 1728 (-95855) := join (a:=47361) (n:=768) (m:=960) (z:=(-15188)) (w:=(-80667)) s76_80 s80_85
private theorem s68_85 : Sum (candidate 17) 45825 3264 (-245170) := join (a:=45825) (n:=1536) (m:=1728) (z:=(-149315)) (w:=(-95855)) s68_76 s76_85
private theorem s85_86 : Sum (candidate 17) 49089 192 (-28771) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 17) 49281 192 (-30637) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 17) 49089 384 (-59408) := join (a:=49089) (n:=192) (m:=192) (z:=(-28771)) (w:=(-30637)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 17) 49473 192 (-29199) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 17) 49665 192 (-22138) := checked (by decide +kernel)
private theorem s87_89 : Sum (candidate 17) 49473 384 (-51337) := join (a:=49473) (n:=192) (m:=192) (z:=(-29199)) (w:=(-22138)) s87_88 s88_89
private theorem s85_89 : Sum (candidate 17) 49089 768 (-110745) := join (a:=49089) (n:=384) (m:=384) (z:=(-59408)) (w:=(-51337)) s85_87 s87_89
private theorem s89_90 : Sum (candidate 17) 49857 192 (-933) := checked (by decide +kernel)
private theorem s90_91 : Sum (candidate 17) 50049 192 (-2233) := checked (by decide +kernel)
private theorem s89_91 : Sum (candidate 17) 49857 384 (-3166) := join (a:=49857) (n:=192) (m:=192) (z:=(-933)) (w:=(-2233)) s89_90 s90_91
private theorem s91_92 : Sum (candidate 17) 50241 192 (-10873) := checked (by decide +kernel)
private theorem s92_93 : Sum (candidate 17) 50433 192 (-8622) := checked (by decide +kernel)
private theorem s91_93 : Sum (candidate 17) 50241 384 (-19495) := join (a:=50241) (n:=192) (m:=192) (z:=(-10873)) (w:=(-8622)) s91_92 s92_93
private theorem s89_93 : Sum (candidate 17) 49857 768 (-22661) := join (a:=49857) (n:=384) (m:=384) (z:=(-3166)) (w:=(-19495)) s89_91 s91_93
private theorem s85_93 : Sum (candidate 17) 49089 1536 (-133406) := join (a:=49089) (n:=768) (m:=768) (z:=(-110745)) (w:=(-22661)) s85_89 s89_93
private theorem s93_94 : Sum (candidate 17) 50625 192 7958 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 17) 50817 192 14533 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 17) 50625 384 22491 := join (a:=50625) (n:=192) (m:=192) (z:=7958) (w:=14533) s93_94 s94_95
private theorem s95_96 : Sum (candidate 17) 51009 192 11762 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 17) 51201 192 8684 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 17) 51009 384 20446 := join (a:=51009) (n:=192) (m:=192) (z:=11762) (w:=8684) s95_96 s96_97
private theorem s93_97 : Sum (candidate 17) 50625 768 42937 := join (a:=50625) (n:=384) (m:=384) (z:=22491) (w:=20446) s93_95 s95_97
private theorem s97_98 : Sum (candidate 17) 51393 192 (-1066) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 17) 51585 192 (-7433) := checked (by decide +kernel)
private theorem s97_99 : Sum (candidate 17) 51393 384 (-8499) := join (a:=51393) (n:=192) (m:=192) (z:=(-1066)) (w:=(-7433)) s97_98 s98_99
private theorem s99_100 : Sum (candidate 17) 51777 192 (-2357) := checked (by decide +kernel)
private theorem s100_101 : Sum (candidate 17) 51969 192 11097 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 17) 52161 192 9965 := checked (by decide +kernel)
private theorem s100_102 : Sum (candidate 17) 51969 384 21062 := join (a:=51969) (n:=192) (m:=192) (z:=11097) (w:=9965) s100_101 s101_102
private theorem s99_102 : Sum (candidate 17) 51777 576 18705 := join (a:=51777) (n:=192) (m:=384) (z:=(-2357)) (w:=21062) s99_100 s100_102
private theorem s97_102 : Sum (candidate 17) 51393 960 10206 := join (a:=51393) (n:=384) (m:=576) (z:=(-8499)) (w:=18705) s97_99 s99_102
private theorem s93_102 : Sum (candidate 17) 50625 1728 53143 := join (a:=50625) (n:=768) (m:=960) (z:=42937) (w:=10206) s93_97 s97_102
private theorem s85_102 : Sum (candidate 17) 49089 3264 (-80263) := join (a:=49089) (n:=1536) (m:=1728) (z:=(-133406)) (w:=53143) s85_93 s93_102
private theorem s68_102 : Sum (candidate 17) 45825 6528 (-325433) := join (a:=45825) (n:=3264) (m:=3264) (z:=(-245170)) (w:=(-80263)) s68_85 s85_102
private theorem s102_103 : Sum (candidate 17) 52353 192 8819 := checked (by decide +kernel)
private theorem s103_104 : Sum (candidate 17) 52545 192 (-2365) := checked (by decide +kernel)
private theorem s102_104 : Sum (candidate 17) 52353 384 6454 := join (a:=52353) (n:=192) (m:=192) (z:=8819) (w:=(-2365)) s102_103 s103_104
private theorem s104_105 : Sum (candidate 17) 52737 192 3427 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 17) 52929 192 21162 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 17) 52737 384 24589 := join (a:=52737) (n:=192) (m:=192) (z:=3427) (w:=21162) s104_105 s105_106
private theorem s102_106 : Sum (candidate 17) 52353 768 31043 := join (a:=52353) (n:=384) (m:=384) (z:=6454) (w:=24589) s102_104 s104_106
private theorem s106_107 : Sum (candidate 17) 53121 192 30519 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 17) 53313 192 38624 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 17) 53121 384 69143 := join (a:=53121) (n:=192) (m:=192) (z:=30519) (w:=38624) s106_107 s107_108
private theorem s108_109 : Sum (candidate 17) 53505 192 32748 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 17) 53697 192 35413 := checked (by decide +kernel)
private theorem s108_110 : Sum (candidate 17) 53505 384 68161 := join (a:=53505) (n:=192) (m:=192) (z:=32748) (w:=35413) s108_109 s109_110
private theorem s106_110 : Sum (candidate 17) 53121 768 137304 := join (a:=53121) (n:=384) (m:=384) (z:=69143) (w:=68161) s106_108 s108_110
private theorem s102_110 : Sum (candidate 17) 52353 1536 168347 := join (a:=52353) (n:=768) (m:=768) (z:=31043) (w:=137304) s102_106 s106_110
private theorem s110_111 : Sum (candidate 17) 53889 192 52963 := checked (by decide +kernel)
private theorem s111_112 : Sum (candidate 17) 54081 192 53330 := checked (by decide +kernel)
private theorem s110_112 : Sum (candidate 17) 53889 384 106293 := join (a:=53889) (n:=192) (m:=192) (z:=52963) (w:=53330) s110_111 s111_112
private theorem s112_113 : Sum (candidate 17) 54273 192 49347 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 17) 54465 192 65529 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 17) 54273 384 114876 := join (a:=54273) (n:=192) (m:=192) (z:=49347) (w:=65529) s112_113 s113_114
private theorem s110_114 : Sum (candidate 17) 53889 768 221169 := join (a:=53889) (n:=384) (m:=384) (z:=106293) (w:=114876) s110_112 s112_114
private theorem s114_115 : Sum (candidate 17) 54657 192 67302 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 17) 54849 192 67181 := checked (by decide +kernel)
private theorem s114_116 : Sum (candidate 17) 54657 384 134483 := join (a:=54657) (n:=192) (m:=192) (z:=67302) (w:=67181) s114_115 s115_116
private theorem s116_117 : Sum (candidate 17) 55041 192 77818 := checked (by decide +kernel)
private theorem s117_118 : Sum (candidate 17) 55233 192 74066 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 17) 55425 192 66725 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 17) 55233 384 140791 := join (a:=55233) (n:=192) (m:=192) (z:=74066) (w:=66725) s117_118 s118_119
private theorem s116_119 : Sum (candidate 17) 55041 576 218609 := join (a:=55041) (n:=192) (m:=384) (z:=77818) (w:=140791) s116_117 s117_119
private theorem s114_119 : Sum (candidate 17) 54657 960 353092 := join (a:=54657) (n:=384) (m:=576) (z:=134483) (w:=218609) s114_116 s116_119
private theorem s110_119 : Sum (candidate 17) 53889 1728 574261 := join (a:=53889) (n:=768) (m:=960) (z:=221169) (w:=353092) s110_114 s114_119
private theorem s102_119 : Sum (candidate 17) 52353 3264 742608 := join (a:=52353) (n:=1536) (m:=1728) (z:=168347) (w:=574261) s102_110 s110_119
private theorem s119_120 : Sum (candidate 17) 55617 192 69684 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 17) 55809 192 64513 := checked (by decide +kernel)
private theorem s119_121 : Sum (candidate 17) 55617 384 134197 := join (a:=55617) (n:=192) (m:=192) (z:=69684) (w:=64513) s119_120 s120_121
private theorem s121_122 : Sum (candidate 17) 56001 192 51534 := checked (by decide +kernel)
private theorem s122_123 : Sum (candidate 17) 56193 192 49180 := checked (by decide +kernel)
private theorem s121_123 : Sum (candidate 17) 56001 384 100714 := join (a:=56001) (n:=192) (m:=192) (z:=51534) (w:=49180) s121_122 s122_123
private theorem s119_123 : Sum (candidate 17) 55617 768 234911 := join (a:=55617) (n:=384) (m:=384) (z:=134197) (w:=100714) s119_121 s121_123
private theorem s123_124 : Sum (candidate 17) 56385 192 45825 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 17) 56577 192 38922 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 17) 56385 384 84747 := join (a:=56385) (n:=192) (m:=192) (z:=45825) (w:=38922) s123_124 s124_125
private theorem s125_126 : Sum (candidate 17) 56769 192 29341 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 17) 56961 192 12823 := checked (by decide +kernel)
private theorem s125_127 : Sum (candidate 17) 56769 384 42164 := join (a:=56769) (n:=192) (m:=192) (z:=29341) (w:=12823) s125_126 s126_127
private theorem s123_127 : Sum (candidate 17) 56385 768 126911 := join (a:=56385) (n:=384) (m:=384) (z:=84747) (w:=42164) s123_125 s125_127
private theorem s119_127 : Sum (candidate 17) 55617 1536 361822 := join (a:=55617) (n:=768) (m:=768) (z:=234911) (w:=126911) s119_123 s123_127
private theorem s127_128 : Sum (candidate 17) 57153 192 15956 := checked (by decide +kernel)
private theorem s128_129 : Sum (candidate 17) 57345 192 11671 := checked (by decide +kernel)
private theorem s127_129 : Sum (candidate 17) 57153 384 27627 := join (a:=57153) (n:=192) (m:=192) (z:=15956) (w:=11671) s127_128 s128_129
private theorem s129_130 : Sum (candidate 17) 57537 192 16591 := checked (by decide +kernel)
private theorem s130_131 : Sum (candidate 17) 57729 192 27681 := checked (by decide +kernel)
private theorem s129_131 : Sum (candidate 17) 57537 384 44272 := join (a:=57537) (n:=192) (m:=192) (z:=16591) (w:=27681) s129_130 s130_131
private theorem s127_131 : Sum (candidate 17) 57153 768 71899 := join (a:=57153) (n:=384) (m:=384) (z:=27627) (w:=44272) s127_129 s129_131
private theorem s131_132 : Sum (candidate 17) 57921 192 33647 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 17) 58113 192 31748 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 17) 57921 384 65395 := join (a:=57921) (n:=192) (m:=192) (z:=33647) (w:=31748) s131_132 s132_133
private theorem s133_134 : Sum (candidate 17) 58305 192 27987 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 17) 58497 192 36842 := checked (by decide +kernel)
private theorem s135_136 : Sum (candidate 17) 58689 169 36812 := checked (by decide +kernel)
private theorem s134_136 : Sum (candidate 17) 58497 361 73654 := join (a:=58497) (n:=192) (m:=169) (z:=36842) (w:=36812) s134_135 s135_136
private theorem s133_136 : Sum (candidate 17) 58305 553 101641 := join (a:=58305) (n:=192) (m:=361) (z:=27987) (w:=73654) s133_134 s134_136
private theorem s131_136 : Sum (candidate 17) 57921 937 167036 := join (a:=57921) (n:=384) (m:=553) (z:=65395) (w:=101641) s131_133 s133_136
private theorem s127_136 : Sum (candidate 17) 57153 1705 238935 := join (a:=57153) (n:=768) (m:=937) (z:=71899) (w:=167036) s127_131 s131_136
private theorem s119_136 : Sum (candidate 17) 55617 3241 600757 := join (a:=55617) (n:=1536) (m:=1705) (z:=361822) (w:=238935) s119_127 s127_136
private theorem s102_136 : Sum (candidate 17) 52353 6505 1343365 := join (a:=52353) (n:=3264) (m:=3241) (z:=742608) (w:=600757) s102_119 s119_136
private theorem s68_136 : Sum (candidate 17) 45825 13033 1017932 := join (a:=45825) (n:=6528) (m:=6505) (z:=(-325433)) (w:=1343365) s68_102 s102_136
private theorem s0_136 : Sum (candidate 17) 32769 26089 1074357 := join (a:=32769) (n:=13056) (m:=13033) (z:=56425) (w:=1017932) s0_68 s68_136
public theorem bound : Sum (candidate 17) 32769 26089 1074357 := s0_136
end ButheNumeric.Rect.RectHead17Part01
