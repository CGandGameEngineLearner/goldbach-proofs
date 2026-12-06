module
public import RectOps
namespace ButheNumeric.Rect.RectHead16Part01
private theorem s0_1 : Sum (candidate 16) 32769 192 4705 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 16) 32961 192 12520 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 16) 32769 384 17225 := join (a:=32769) (n:=192) (m:=192) (z:=4705) (w:=12520) s0_1 s1_2
private theorem s2_3 : Sum (candidate 16) 33153 192 23896 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 16) 33345 192 28093 := checked (by decide +kernel)
private theorem s2_4 : Sum (candidate 16) 33153 384 51989 := join (a:=33153) (n:=192) (m:=192) (z:=23896) (w:=28093) s2_3 s3_4
private theorem s0_4 : Sum (candidate 16) 32769 768 69214 := join (a:=32769) (n:=384) (m:=384) (z:=17225) (w:=51989) s0_2 s2_4
private theorem s4_5 : Sum (candidate 16) 33537 192 44979 := checked (by decide +kernel)
private theorem s5_6 : Sum (candidate 16) 33729 192 66767 := checked (by decide +kernel)
private theorem s4_6 : Sum (candidate 16) 33537 384 111746 := join (a:=33537) (n:=192) (m:=192) (z:=44979) (w:=66767) s4_5 s5_6
private theorem s6_7 : Sum (candidate 16) 33921 192 57456 := checked (by decide +kernel)
private theorem s7_8 : Sum (candidate 16) 34113 192 61450 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 16) 34305 192 72580 := checked (by decide +kernel)
private theorem s7_9 : Sum (candidate 16) 34113 384 134030 := join (a:=34113) (n:=192) (m:=192) (z:=61450) (w:=72580) s7_8 s8_9
private theorem s6_9 : Sum (candidate 16) 33921 576 191486 := join (a:=33921) (n:=192) (m:=384) (z:=57456) (w:=134030) s6_7 s7_9
private theorem s4_9 : Sum (candidate 16) 33537 960 303232 := join (a:=33537) (n:=384) (m:=576) (z:=111746) (w:=191486) s4_6 s6_9
private theorem s0_9 : Sum (candidate 16) 32769 1728 372446 := join (a:=32769) (n:=768) (m:=960) (z:=69214) (w:=303232) s0_4 s4_9
private theorem s9_10 : Sum (candidate 16) 34497 192 75575 := checked (by decide +kernel)
private theorem s10_11 : Sum (candidate 16) 34689 192 93490 := checked (by decide +kernel)
private theorem s9_11 : Sum (candidate 16) 34497 384 169065 := join (a:=34497) (n:=192) (m:=192) (z:=75575) (w:=93490) s9_10 s10_11
private theorem s11_12 : Sum (candidate 16) 34881 192 91445 := checked (by decide +kernel)
private theorem s12_13 : Sum (candidate 16) 35073 192 87450 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 16) 35265 192 85228 := checked (by decide +kernel)
private theorem s12_14 : Sum (candidate 16) 35073 384 172678 := join (a:=35073) (n:=192) (m:=192) (z:=87450) (w:=85228) s12_13 s13_14
private theorem s11_14 : Sum (candidate 16) 34881 576 264123 := join (a:=34881) (n:=192) (m:=384) (z:=91445) (w:=172678) s11_12 s12_14
private theorem s9_14 : Sum (candidate 16) 34497 960 433188 := join (a:=34497) (n:=384) (m:=576) (z:=169065) (w:=264123) s9_11 s11_14
private theorem s14_15 : Sum (candidate 16) 35457 192 63870 := checked (by decide +kernel)
private theorem s15_16 : Sum (candidate 16) 35649 192 59141 := checked (by decide +kernel)
private theorem s14_16 : Sum (candidate 16) 35457 384 123011 := join (a:=35457) (n:=192) (m:=192) (z:=63870) (w:=59141) s14_15 s15_16
private theorem s16_17 : Sum (candidate 16) 35841 192 64219 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 16) 36033 192 48527 := checked (by decide +kernel)
private theorem s18_19 : Sum (candidate 16) 36225 192 26996 := checked (by decide +kernel)
private theorem s17_19 : Sum (candidate 16) 36033 384 75523 := join (a:=36033) (n:=192) (m:=192) (z:=48527) (w:=26996) s17_18 s18_19
private theorem s16_19 : Sum (candidate 16) 35841 576 139742 := join (a:=35841) (n:=192) (m:=384) (z:=64219) (w:=75523) s16_17 s17_19
private theorem s14_19 : Sum (candidate 16) 35457 960 262753 := join (a:=35457) (n:=384) (m:=576) (z:=123011) (w:=139742) s14_16 s16_19
private theorem s9_19 : Sum (candidate 16) 34497 1920 695941 := join (a:=34497) (n:=960) (m:=960) (z:=433188) (w:=262753) s9_14 s14_19
private theorem s0_19 : Sum (candidate 16) 32769 3648 1068387 := join (a:=32769) (n:=1728) (m:=1920) (z:=372446) (w:=695941) s0_9 s9_19
private theorem s19_20 : Sum (candidate 16) 36417 192 15451 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 16) 36609 192 17370 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 16) 36417 384 32821 := join (a:=36417) (n:=192) (m:=192) (z:=15451) (w:=17370) s19_20 s20_21
private theorem s21_22 : Sum (candidate 16) 36801 192 38695 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 16) 36993 192 30884 := checked (by decide +kernel)
private theorem s23_24 : Sum (candidate 16) 37185 192 21638 := checked (by decide +kernel)
private theorem s22_24 : Sum (candidate 16) 36993 384 52522 := join (a:=36993) (n:=192) (m:=192) (z:=30884) (w:=21638) s22_23 s23_24
private theorem s21_24 : Sum (candidate 16) 36801 576 91217 := join (a:=36801) (n:=192) (m:=384) (z:=38695) (w:=52522) s21_22 s22_24
private theorem s19_24 : Sum (candidate 16) 36417 960 124038 := join (a:=36417) (n:=384) (m:=576) (z:=32821) (w:=91217) s19_21 s21_24
private theorem s24_25 : Sum (candidate 16) 37377 192 28747 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 16) 37569 192 30557 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 16) 37377 384 59304 := join (a:=37377) (n:=192) (m:=192) (z:=28747) (w:=30557) s24_25 s25_26
private theorem s26_27 : Sum (candidate 16) 37761 192 41263 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 16) 37953 192 30499 := checked (by decide +kernel)
private theorem s28_29 : Sum (candidate 16) 38145 192 16388 := checked (by decide +kernel)
private theorem s27_29 : Sum (candidate 16) 37953 384 46887 := join (a:=37953) (n:=192) (m:=192) (z:=30499) (w:=16388) s27_28 s28_29
private theorem s26_29 : Sum (candidate 16) 37761 576 88150 := join (a:=37761) (n:=192) (m:=384) (z:=41263) (w:=46887) s26_27 s27_29
private theorem s24_29 : Sum (candidate 16) 37377 960 147454 := join (a:=37377) (n:=384) (m:=576) (z:=59304) (w:=88150) s24_26 s26_29
private theorem s19_29 : Sum (candidate 16) 36417 1920 271492 := join (a:=36417) (n:=960) (m:=960) (z:=124038) (w:=147454) s19_24 s24_29
private theorem s29_30 : Sum (candidate 16) 38337 192 34262 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 16) 38529 192 36482 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 16) 38337 384 70744 := join (a:=38337) (n:=192) (m:=192) (z:=34262) (w:=36482) s29_30 s30_31
private theorem s31_32 : Sum (candidate 16) 38721 192 29804 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 16) 38913 192 30602 := checked (by decide +kernel)
private theorem s33_34 : Sum (candidate 16) 39105 192 32190 := checked (by decide +kernel)
private theorem s32_34 : Sum (candidate 16) 38913 384 62792 := join (a:=38913) (n:=192) (m:=192) (z:=30602) (w:=32190) s32_33 s33_34
private theorem s31_34 : Sum (candidate 16) 38721 576 92596 := join (a:=38721) (n:=192) (m:=384) (z:=29804) (w:=62792) s31_32 s32_34
private theorem s29_34 : Sum (candidate 16) 38337 960 163340 := join (a:=38337) (n:=384) (m:=576) (z:=70744) (w:=92596) s29_31 s31_34
private theorem s34_35 : Sum (candidate 16) 39297 192 19860 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 16) 39489 192 9416 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 16) 39297 384 29276 := join (a:=39297) (n:=192) (m:=192) (z:=19860) (w:=9416) s34_35 s35_36
private theorem s36_37 : Sum (candidate 16) 39681 192 1853 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 16) 39873 192 (-3918) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 16) 40065 192 (-12778) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 16) 39873 384 (-16696) := join (a:=39873) (n:=192) (m:=192) (z:=(-3918)) (w:=(-12778)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 16) 39681 576 (-14843) := join (a:=39681) (n:=192) (m:=384) (z:=1853) (w:=(-16696)) s36_37 s37_39
private theorem s34_39 : Sum (candidate 16) 39297 960 14433 := join (a:=39297) (n:=384) (m:=576) (z:=29276) (w:=(-14843)) s34_36 s36_39
private theorem s29_39 : Sum (candidate 16) 38337 1920 177773 := join (a:=38337) (n:=960) (m:=960) (z:=163340) (w:=14433) s29_34 s34_39
private theorem s19_39 : Sum (candidate 16) 36417 3840 449265 := join (a:=36417) (n:=1920) (m:=1920) (z:=271492) (w:=177773) s19_29 s29_39
private theorem s0_39 : Sum (candidate 16) 32769 7488 1517652 := join (a:=32769) (n:=3648) (m:=3840) (z:=1068387) (w:=449265) s0_19 s19_39
private theorem s39_40 : Sum (candidate 16) 40257 192 (-20864) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 16) 40449 192 (-27996) := checked (by decide +kernel)
private theorem s39_41 : Sum (candidate 16) 40257 384 (-48860) := join (a:=40257) (n:=192) (m:=192) (z:=(-20864)) (w:=(-27996)) s39_40 s40_41
private theorem s41_42 : Sum (candidate 16) 40641 192 (-34726) := checked (by decide +kernel)
private theorem s42_43 : Sum (candidate 16) 40833 192 (-48365) := checked (by decide +kernel)
private theorem s41_43 : Sum (candidate 16) 40641 384 (-83091) := join (a:=40641) (n:=192) (m:=192) (z:=(-34726)) (w:=(-48365)) s41_42 s42_43
private theorem s39_43 : Sum (candidate 16) 40257 768 (-131951) := join (a:=40257) (n:=384) (m:=384) (z:=(-48860)) (w:=(-83091)) s39_41 s41_43
private theorem s43_44 : Sum (candidate 16) 41025 192 (-55780) := checked (by decide +kernel)
private theorem s44_45 : Sum (candidate 16) 41217 192 (-62547) := checked (by decide +kernel)
private theorem s43_45 : Sum (candidate 16) 41025 384 (-118327) := join (a:=41025) (n:=192) (m:=192) (z:=(-55780)) (w:=(-62547)) s43_44 s44_45
private theorem s45_46 : Sum (candidate 16) 41409 192 (-57929) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 16) 41601 192 (-65223) := checked (by decide +kernel)
private theorem s47_48 : Sum (candidate 16) 41793 192 (-52181) := checked (by decide +kernel)
private theorem s46_48 : Sum (candidate 16) 41601 384 (-117404) := join (a:=41601) (n:=192) (m:=192) (z:=(-65223)) (w:=(-52181)) s46_47 s47_48
private theorem s45_48 : Sum (candidate 16) 41409 576 (-175333) := join (a:=41409) (n:=192) (m:=384) (z:=(-57929)) (w:=(-117404)) s45_46 s46_48
private theorem s43_48 : Sum (candidate 16) 41025 960 (-293660) := join (a:=41025) (n:=384) (m:=576) (z:=(-118327)) (w:=(-175333)) s43_45 s45_48
private theorem s39_48 : Sum (candidate 16) 40257 1728 (-425611) := join (a:=40257) (n:=768) (m:=960) (z:=(-131951)) (w:=(-293660)) s39_43 s43_48
private theorem s48_49 : Sum (candidate 16) 41985 192 (-24541) := checked (by decide +kernel)
private theorem s49_50 : Sum (candidate 16) 42177 192 (-13274) := checked (by decide +kernel)
private theorem s48_50 : Sum (candidate 16) 41985 384 (-37815) := join (a:=41985) (n:=192) (m:=192) (z:=(-24541)) (w:=(-13274)) s48_49 s49_50
private theorem s50_51 : Sum (candidate 16) 42369 192 (-8585) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 16) 42561 192 (-15127) := checked (by decide +kernel)
private theorem s52_53 : Sum (candidate 16) 42753 192 (-17062) := checked (by decide +kernel)
private theorem s51_53 : Sum (candidate 16) 42561 384 (-32189) := join (a:=42561) (n:=192) (m:=192) (z:=(-15127)) (w:=(-17062)) s51_52 s52_53
private theorem s50_53 : Sum (candidate 16) 42369 576 (-40774) := join (a:=42369) (n:=192) (m:=384) (z:=(-8585)) (w:=(-32189)) s50_51 s51_53
private theorem s48_53 : Sum (candidate 16) 41985 960 (-78589) := join (a:=41985) (n:=384) (m:=576) (z:=(-37815)) (w:=(-40774)) s48_50 s50_53
private theorem s53_54 : Sum (candidate 16) 42945 192 (-4449) := checked (by decide +kernel)
private theorem s54_55 : Sum (candidate 16) 43137 192 (-10307) := checked (by decide +kernel)
private theorem s53_55 : Sum (candidate 16) 42945 384 (-14756) := join (a:=42945) (n:=192) (m:=192) (z:=(-4449)) (w:=(-10307)) s53_54 s54_55
private theorem s55_56 : Sum (candidate 16) 43329 192 (-15872) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 16) 43521 192 (-4880) := checked (by decide +kernel)
private theorem s57_58 : Sum (candidate 16) 43713 192 9860 := checked (by decide +kernel)
private theorem s56_58 : Sum (candidate 16) 43521 384 4980 := join (a:=43521) (n:=192) (m:=192) (z:=(-4880)) (w:=9860) s56_57 s57_58
private theorem s55_58 : Sum (candidate 16) 43329 576 (-10892) := join (a:=43329) (n:=192) (m:=384) (z:=(-15872)) (w:=4980) s55_56 s56_58
private theorem s53_58 : Sum (candidate 16) 42945 960 (-25648) := join (a:=42945) (n:=384) (m:=576) (z:=(-14756)) (w:=(-10892)) s53_55 s55_58
private theorem s48_58 : Sum (candidate 16) 41985 1920 (-104237) := join (a:=41985) (n:=960) (m:=960) (z:=(-78589)) (w:=(-25648)) s48_53 s53_58
private theorem s39_58 : Sum (candidate 16) 40257 3648 (-529848) := join (a:=40257) (n:=1728) (m:=1920) (z:=(-425611)) (w:=(-104237)) s39_48 s48_58
private theorem s58_59 : Sum (candidate 16) 43905 192 468 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 16) 44097 192 (-14084) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 16) 43905 384 (-13616) := join (a:=43905) (n:=192) (m:=192) (z:=468) (w:=(-14084)) s58_59 s59_60
private theorem s60_61 : Sum (candidate 16) 44289 192 (-30790) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 16) 44481 192 (-39350) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 16) 44673 192 (-23906) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 16) 44481 384 (-63256) := join (a:=44481) (n:=192) (m:=192) (z:=(-39350)) (w:=(-23906)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 16) 44289 576 (-94046) := join (a:=44289) (n:=192) (m:=384) (z:=(-30790)) (w:=(-63256)) s60_61 s61_63
private theorem s58_63 : Sum (candidate 16) 43905 960 (-107662) := join (a:=43905) (n:=384) (m:=576) (z:=(-13616)) (w:=(-94046)) s58_60 s60_63
private theorem s63_64 : Sum (candidate 16) 44865 192 (-20197) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 16) 45057 192 (-20797) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 16) 44865 384 (-40994) := join (a:=44865) (n:=192) (m:=192) (z:=(-20197)) (w:=(-20797)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 16) 45249 192 (-12310) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 16) 45441 192 (-4949) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 16) 45633 192 1234 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 16) 45441 384 (-3715) := join (a:=45441) (n:=192) (m:=192) (z:=(-4949)) (w:=1234) s66_67 s67_68
private theorem s65_68 : Sum (candidate 16) 45249 576 (-16025) := join (a:=45249) (n:=192) (m:=384) (z:=(-12310)) (w:=(-3715)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 16) 44865 960 (-57019) := join (a:=44865) (n:=384) (m:=576) (z:=(-40994)) (w:=(-16025)) s63_65 s65_68
private theorem s58_68 : Sum (candidate 16) 43905 1920 (-164681) := join (a:=43905) (n:=960) (m:=960) (z:=(-107662)) (w:=(-57019)) s58_63 s63_68
private theorem s68_69 : Sum (candidate 16) 45825 192 467 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 16) 46017 192 (-2411) := checked (by decide +kernel)
private theorem s68_70 : Sum (candidate 16) 45825 384 (-1944) := join (a:=45825) (n:=192) (m:=192) (z:=467) (w:=(-2411)) s68_69 s69_70
private theorem s70_71 : Sum (candidate 16) 46209 192 (-9616) := checked (by decide +kernel)
private theorem s71_72 : Sum (candidate 16) 46401 192 (-20022) := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 16) 46593 192 (-8475) := checked (by decide +kernel)
private theorem s71_73 : Sum (candidate 16) 46401 384 (-28497) := join (a:=46401) (n:=192) (m:=192) (z:=(-20022)) (w:=(-8475)) s71_72 s72_73
private theorem s70_73 : Sum (candidate 16) 46209 576 (-38113) := join (a:=46209) (n:=192) (m:=384) (z:=(-9616)) (w:=(-28497)) s70_71 s71_73
private theorem s68_73 : Sum (candidate 16) 45825 960 (-40057) := join (a:=45825) (n:=384) (m:=576) (z:=(-1944)) (w:=(-38113)) s68_70 s70_73
private theorem s73_74 : Sum (candidate 16) 46785 192 (-2758) := checked (by decide +kernel)
private theorem s74_75 : Sum (candidate 16) 46977 192 (-18568) := checked (by decide +kernel)
private theorem s73_75 : Sum (candidate 16) 46785 384 (-21326) := join (a:=46785) (n:=192) (m:=192) (z:=(-2758)) (w:=(-18568)) s73_74 s74_75
private theorem s75_76 : Sum (candidate 16) 47169 192 (-21161) := checked (by decide +kernel)
private theorem s76_77 : Sum (candidate 16) 47361 192 (-24438) := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 16) 47553 192 (-16056) := checked (by decide +kernel)
private theorem s76_78 : Sum (candidate 16) 47361 384 (-40494) := join (a:=47361) (n:=192) (m:=192) (z:=(-24438)) (w:=(-16056)) s76_77 s77_78
private theorem s75_78 : Sum (candidate 16) 47169 576 (-61655) := join (a:=47169) (n:=192) (m:=384) (z:=(-21161)) (w:=(-40494)) s75_76 s76_78
private theorem s73_78 : Sum (candidate 16) 46785 960 (-82981) := join (a:=46785) (n:=384) (m:=576) (z:=(-21326)) (w:=(-61655)) s73_75 s75_78
private theorem s68_78 : Sum (candidate 16) 45825 1920 (-123038) := join (a:=45825) (n:=960) (m:=960) (z:=(-40057)) (w:=(-82981)) s68_73 s73_78
private theorem s58_78 : Sum (candidate 16) 43905 3840 (-287719) := join (a:=43905) (n:=1920) (m:=1920) (z:=(-164681)) (w:=(-123038)) s58_68 s68_78
private theorem s39_78 : Sum (candidate 16) 40257 7488 (-817567) := join (a:=40257) (n:=3648) (m:=3840) (z:=(-529848)) (w:=(-287719)) s39_58 s58_78
private theorem s0_78 : Sum (candidate 16) 32769 14976 700085 := join (a:=32769) (n:=7488) (m:=7488) (z:=1517652) (w:=(-817567)) s0_39 s39_78
private theorem s78_79 : Sum (candidate 16) 47745 192 (-19906) := checked (by decide +kernel)
private theorem s79_80 : Sum (candidate 16) 47937 192 (-19364) := checked (by decide +kernel)
private theorem s78_80 : Sum (candidate 16) 47745 384 (-39270) := join (a:=47745) (n:=192) (m:=192) (z:=(-19906)) (w:=(-19364)) s78_79 s79_80
private theorem s80_81 : Sum (candidate 16) 48129 192 (-24713) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 16) 48321 192 (-33921) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 16) 48129 384 (-58634) := join (a:=48129) (n:=192) (m:=192) (z:=(-24713)) (w:=(-33921)) s80_81 s81_82
private theorem s78_82 : Sum (candidate 16) 47745 768 (-97904) := join (a:=47745) (n:=384) (m:=384) (z:=(-39270)) (w:=(-58634)) s78_80 s80_82
private theorem s82_83 : Sum (candidate 16) 48513 192 (-37131) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 16) 48705 192 (-30314) := checked (by decide +kernel)
private theorem s82_84 : Sum (candidate 16) 48513 384 (-67445) := join (a:=48513) (n:=192) (m:=192) (z:=(-37131)) (w:=(-30314)) s82_83 s83_84
private theorem s84_85 : Sum (candidate 16) 48897 192 (-24549) := checked (by decide +kernel)
private theorem s85_86 : Sum (candidate 16) 49089 192 (-35537) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 16) 49281 192 (-32225) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 16) 49089 384 (-67762) := join (a:=49089) (n:=192) (m:=192) (z:=(-35537)) (w:=(-32225)) s85_86 s86_87
private theorem s84_87 : Sum (candidate 16) 48897 576 (-92311) := join (a:=48897) (n:=192) (m:=384) (z:=(-24549)) (w:=(-67762)) s84_85 s85_87
private theorem s82_87 : Sum (candidate 16) 48513 960 (-159756) := join (a:=48513) (n:=384) (m:=576) (z:=(-67445)) (w:=(-92311)) s82_84 s84_87
private theorem s78_87 : Sum (candidate 16) 47745 1728 (-257660) := join (a:=47745) (n:=768) (m:=960) (z:=(-97904)) (w:=(-159756)) s78_82 s82_87
private theorem s87_88 : Sum (candidate 16) 49473 192 (-24463) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 16) 49665 192 (-12794) := checked (by decide +kernel)
private theorem s87_89 : Sum (candidate 16) 49473 384 (-37257) := join (a:=49473) (n:=192) (m:=192) (z:=(-24463)) (w:=(-12794)) s87_88 s88_89
private theorem s89_90 : Sum (candidate 16) 49857 192 (-5208) := checked (by decide +kernel)
private theorem s90_91 : Sum (candidate 16) 50049 192 4518 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 16) 50241 192 8441 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 16) 50049 384 12959 := join (a:=50049) (n:=192) (m:=192) (z:=4518) (w:=8441) s90_91 s91_92
private theorem s89_92 : Sum (candidate 16) 49857 576 7751 := join (a:=49857) (n:=192) (m:=384) (z:=(-5208)) (w:=12959) s89_90 s90_92
private theorem s87_92 : Sum (candidate 16) 49473 960 (-29506) := join (a:=49473) (n:=384) (m:=576) (z:=(-37257)) (w:=7751) s87_89 s89_92
private theorem s92_93 : Sum (candidate 16) 50433 192 12192 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 16) 50625 192 (-12002) := checked (by decide +kernel)
private theorem s92_94 : Sum (candidate 16) 50433 384 190 := join (a:=50433) (n:=192) (m:=192) (z:=12192) (w:=(-12002)) s92_93 s93_94
private theorem s94_95 : Sum (candidate 16) 50817 192 (-13704) := checked (by decide +kernel)
private theorem s95_96 : Sum (candidate 16) 51009 192 (-13418) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 16) 51201 192 (-19711) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 16) 51009 384 (-33129) := join (a:=51009) (n:=192) (m:=192) (z:=(-13418)) (w:=(-19711)) s95_96 s96_97
private theorem s94_97 : Sum (candidate 16) 50817 576 (-46833) := join (a:=50817) (n:=192) (m:=384) (z:=(-13704)) (w:=(-33129)) s94_95 s95_97
private theorem s92_97 : Sum (candidate 16) 50433 960 (-46643) := join (a:=50433) (n:=384) (m:=576) (z:=190) (w:=(-46833)) s92_94 s94_97
private theorem s87_97 : Sum (candidate 16) 49473 1920 (-76149) := join (a:=49473) (n:=960) (m:=960) (z:=(-29506)) (w:=(-46643)) s87_92 s92_97
private theorem s78_97 : Sum (candidate 16) 47745 3648 (-333809) := join (a:=47745) (n:=1728) (m:=1920) (z:=(-257660)) (w:=(-76149)) s78_87 s87_97
private theorem s97_98 : Sum (candidate 16) 51393 192 (-13772) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 16) 51585 192 (-3718) := checked (by decide +kernel)
private theorem s97_99 : Sum (candidate 16) 51393 384 (-17490) := join (a:=51393) (n:=192) (m:=192) (z:=(-13772)) (w:=(-3718)) s97_98 s98_99
private theorem s99_100 : Sum (candidate 16) 51777 192 (-16565) := checked (by decide +kernel)
private theorem s100_101 : Sum (candidate 16) 51969 192 (-25757) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 16) 52161 192 (-28673) := checked (by decide +kernel)
private theorem s100_102 : Sum (candidate 16) 51969 384 (-54430) := join (a:=51969) (n:=192) (m:=192) (z:=(-25757)) (w:=(-28673)) s100_101 s101_102
private theorem s99_102 : Sum (candidate 16) 51777 576 (-70995) := join (a:=51777) (n:=192) (m:=384) (z:=(-16565)) (w:=(-54430)) s99_100 s100_102
private theorem s97_102 : Sum (candidate 16) 51393 960 (-88485) := join (a:=51393) (n:=384) (m:=576) (z:=(-17490)) (w:=(-70995)) s97_99 s99_102
private theorem s102_103 : Sum (candidate 16) 52353 192 (-30440) := checked (by decide +kernel)
private theorem s103_104 : Sum (candidate 16) 52545 192 (-29233) := checked (by decide +kernel)
private theorem s102_104 : Sum (candidate 16) 52353 384 (-59673) := join (a:=52353) (n:=192) (m:=192) (z:=(-30440)) (w:=(-29233)) s102_103 s103_104
private theorem s104_105 : Sum (candidate 16) 52737 192 (-25707) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 16) 52929 192 (-4603) := checked (by decide +kernel)
private theorem s106_107 : Sum (candidate 16) 53121 192 956 := checked (by decide +kernel)
private theorem s105_107 : Sum (candidate 16) 52929 384 (-3647) := join (a:=52929) (n:=192) (m:=192) (z:=(-4603)) (w:=956) s105_106 s106_107
private theorem s104_107 : Sum (candidate 16) 52737 576 (-29354) := join (a:=52737) (n:=192) (m:=384) (z:=(-25707)) (w:=(-3647)) s104_105 s105_107
private theorem s102_107 : Sum (candidate 16) 52353 960 (-89027) := join (a:=52353) (n:=384) (m:=576) (z:=(-59673)) (w:=(-29354)) s102_104 s104_107
private theorem s97_107 : Sum (candidate 16) 51393 1920 (-177512) := join (a:=51393) (n:=960) (m:=960) (z:=(-88485)) (w:=(-89027)) s97_102 s102_107
private theorem s107_108 : Sum (candidate 16) 53313 192 (-9896) := checked (by decide +kernel)
private theorem s108_109 : Sum (candidate 16) 53505 192 (-11021) := checked (by decide +kernel)
private theorem s107_109 : Sum (candidate 16) 53313 384 (-20917) := join (a:=53313) (n:=192) (m:=192) (z:=(-9896)) (w:=(-11021)) s107_108 s108_109
private theorem s109_110 : Sum (candidate 16) 53697 192 (-164) := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 16) 53889 192 11751 := checked (by decide +kernel)
private theorem s111_112 : Sum (candidate 16) 54081 192 15296 := checked (by decide +kernel)
private theorem s110_112 : Sum (candidate 16) 53889 384 27047 := join (a:=53889) (n:=192) (m:=192) (z:=11751) (w:=15296) s110_111 s111_112
private theorem s109_112 : Sum (candidate 16) 53697 576 26883 := join (a:=53697) (n:=192) (m:=384) (z:=(-164)) (w:=27047) s109_110 s110_112
private theorem s107_112 : Sum (candidate 16) 53313 960 5966 := join (a:=53313) (n:=384) (m:=576) (z:=(-20917)) (w:=26883) s107_109 s109_112
private theorem s112_113 : Sum (candidate 16) 54273 192 10198 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 16) 54465 192 6013 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 16) 54273 384 16211 := join (a:=54273) (n:=192) (m:=192) (z:=10198) (w:=6013) s112_113 s113_114
private theorem s114_115 : Sum (candidate 16) 54657 192 (-1992) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 16) 54849 192 (-8183) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 16) 55041 192 (-715) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 16) 54849 384 (-8898) := join (a:=54849) (n:=192) (m:=192) (z:=(-8183)) (w:=(-715)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 16) 54657 576 (-10890) := join (a:=54657) (n:=192) (m:=384) (z:=(-1992)) (w:=(-8898)) s114_115 s115_117
private theorem s112_117 : Sum (candidate 16) 54273 960 5321 := join (a:=54273) (n:=384) (m:=576) (z:=16211) (w:=(-10890)) s112_114 s114_117
private theorem s107_117 : Sum (candidate 16) 53313 1920 11287 := join (a:=53313) (n:=960) (m:=960) (z:=5966) (w:=5321) s107_112 s112_117
private theorem s97_117 : Sum (candidate 16) 51393 3840 (-166225) := join (a:=51393) (n:=1920) (m:=1920) (z:=(-177512)) (w:=11287) s97_107 s107_117
private theorem s78_117 : Sum (candidate 16) 47745 7488 (-500034) := join (a:=47745) (n:=3648) (m:=3840) (z:=(-333809)) (w:=(-166225)) s78_97 s97_117
private theorem s117_118 : Sum (candidate 16) 55233 192 11318 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 16) 55425 192 10134 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 16) 55233 384 21452 := join (a:=55233) (n:=192) (m:=192) (z:=11318) (w:=10134) s117_118 s118_119
private theorem s119_120 : Sum (candidate 16) 55617 192 8553 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 16) 55809 192 (-169) := checked (by decide +kernel)
private theorem s119_121 : Sum (candidate 16) 55617 384 8384 := join (a:=55617) (n:=192) (m:=192) (z:=8553) (w:=(-169)) s119_120 s120_121
private theorem s117_121 : Sum (candidate 16) 55233 768 29836 := join (a:=55233) (n:=384) (m:=384) (z:=21452) (w:=8384) s117_119 s119_121
private theorem s121_122 : Sum (candidate 16) 56001 192 179 := checked (by decide +kernel)
private theorem s122_123 : Sum (candidate 16) 56193 192 16502 := checked (by decide +kernel)
private theorem s121_123 : Sum (candidate 16) 56001 384 16681 := join (a:=56001) (n:=192) (m:=192) (z:=179) (w:=16502) s121_122 s122_123
private theorem s123_124 : Sum (candidate 16) 56385 192 28204 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 16) 56577 192 37229 := checked (by decide +kernel)
private theorem s125_126 : Sum (candidate 16) 56769 192 38109 := checked (by decide +kernel)
private theorem s124_126 : Sum (candidate 16) 56577 384 75338 := join (a:=56577) (n:=192) (m:=192) (z:=37229) (w:=38109) s124_125 s125_126
private theorem s123_126 : Sum (candidate 16) 56385 576 103542 := join (a:=56385) (n:=192) (m:=384) (z:=28204) (w:=75338) s123_124 s124_126
private theorem s121_126 : Sum (candidate 16) 56001 960 120223 := join (a:=56001) (n:=384) (m:=576) (z:=16681) (w:=103542) s121_123 s123_126
private theorem s117_126 : Sum (candidate 16) 55233 1728 150059 := join (a:=55233) (n:=768) (m:=960) (z:=29836) (w:=120223) s117_121 s121_126
private theorem s126_127 : Sum (candidate 16) 56961 192 28522 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 16) 57153 192 45661 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 16) 56961 384 74183 := join (a:=56961) (n:=192) (m:=192) (z:=28522) (w:=45661) s126_127 s127_128
private theorem s128_129 : Sum (candidate 16) 57345 192 53896 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 16) 57537 192 50612 := checked (by decide +kernel)
private theorem s130_131 : Sum (candidate 16) 57729 192 53681 := checked (by decide +kernel)
private theorem s129_131 : Sum (candidate 16) 57537 384 104293 := join (a:=57537) (n:=192) (m:=192) (z:=50612) (w:=53681) s129_130 s130_131
private theorem s128_131 : Sum (candidate 16) 57345 576 158189 := join (a:=57345) (n:=192) (m:=384) (z:=53896) (w:=104293) s128_129 s129_131
private theorem s126_131 : Sum (candidate 16) 56961 960 232372 := join (a:=56961) (n:=384) (m:=576) (z:=74183) (w:=158189) s126_128 s128_131
private theorem s131_132 : Sum (candidate 16) 57921 192 65981 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 16) 58113 192 67647 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 16) 57921 384 133628 := join (a:=57921) (n:=192) (m:=192) (z:=65981) (w:=67647) s131_132 s132_133
private theorem s133_134 : Sum (candidate 16) 58305 192 68553 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 16) 58497 192 77969 := checked (by decide +kernel)
private theorem s135_136 : Sum (candidate 16) 58689 192 74145 := checked (by decide +kernel)
private theorem s134_136 : Sum (candidate 16) 58497 384 152114 := join (a:=58497) (n:=192) (m:=192) (z:=77969) (w:=74145) s134_135 s135_136
private theorem s133_136 : Sum (candidate 16) 58305 576 220667 := join (a:=58305) (n:=192) (m:=384) (z:=68553) (w:=152114) s133_134 s134_136
private theorem s131_136 : Sum (candidate 16) 57921 960 354295 := join (a:=57921) (n:=384) (m:=576) (z:=133628) (w:=220667) s131_133 s133_136
private theorem s126_136 : Sum (candidate 16) 56961 1920 586667 := join (a:=56961) (n:=960) (m:=960) (z:=232372) (w:=354295) s126_131 s131_136
private theorem s117_136 : Sum (candidate 16) 55233 3648 736726 := join (a:=55233) (n:=1728) (m:=1920) (z:=150059) (w:=586667) s117_126 s126_136
private theorem s136_137 : Sum (candidate 16) 58881 192 66847 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 16) 59073 192 69019 := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 16) 58881 384 135866 := join (a:=58881) (n:=192) (m:=192) (z:=66847) (w:=69019) s136_137 s137_138
private theorem s138_139 : Sum (candidate 16) 59265 192 67358 := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 16) 59457 192 52689 := checked (by decide +kernel)
private theorem s140_141 : Sum (candidate 16) 59649 192 50442 := checked (by decide +kernel)
private theorem s139_141 : Sum (candidate 16) 59457 384 103131 := join (a:=59457) (n:=192) (m:=192) (z:=52689) (w:=50442) s139_140 s140_141
private theorem s138_141 : Sum (candidate 16) 59265 576 170489 := join (a:=59265) (n:=192) (m:=384) (z:=67358) (w:=103131) s138_139 s139_141
private theorem s136_141 : Sum (candidate 16) 58881 960 306355 := join (a:=58881) (n:=384) (m:=576) (z:=135866) (w:=170489) s136_138 s138_141
private theorem s141_142 : Sum (candidate 16) 59841 192 45883 := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 16) 60033 192 44712 := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 16) 59841 384 90595 := join (a:=59841) (n:=192) (m:=192) (z:=45883) (w:=44712) s141_142 s142_143
private theorem s143_144 : Sum (candidate 16) 60225 192 33423 := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 16) 60417 192 22204 := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 16) 60609 192 12803 := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 16) 60417 384 35007 := join (a:=60417) (n:=192) (m:=192) (z:=22204) (w:=12803) s144_145 s145_146
private theorem s143_146 : Sum (candidate 16) 60225 576 68430 := join (a:=60225) (n:=192) (m:=384) (z:=33423) (w:=35007) s143_144 s144_146
private theorem s141_146 : Sum (candidate 16) 59841 960 159025 := join (a:=59841) (n:=384) (m:=576) (z:=90595) (w:=68430) s141_143 s143_146
private theorem s136_146 : Sum (candidate 16) 58881 1920 465380 := join (a:=58881) (n:=960) (m:=960) (z:=306355) (w:=159025) s136_141 s141_146
private theorem s146_147 : Sum (candidate 16) 60801 192 13830 := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 16) 60993 192 11326 := checked (by decide +kernel)
private theorem s146_148 : Sum (candidate 16) 60801 384 25156 := join (a:=60801) (n:=192) (m:=192) (z:=13830) (w:=11326) s146_147 s147_148
private theorem s148_149 : Sum (candidate 16) 61185 192 20247 := checked (by decide +kernel)
private theorem s149_150 : Sum (candidate 16) 61377 192 29131 := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 16) 61569 192 33461 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 16) 61377 384 62592 := join (a:=61377) (n:=192) (m:=192) (z:=29131) (w:=33461) s149_150 s150_151
private theorem s148_151 : Sum (candidate 16) 61185 576 82839 := join (a:=61185) (n:=192) (m:=384) (z:=20247) (w:=62592) s148_149 s149_151
private theorem s146_151 : Sum (candidate 16) 60801 960 107995 := join (a:=60801) (n:=384) (m:=576) (z:=25156) (w:=82839) s146_148 s148_151
private theorem s151_152 : Sum (candidate 16) 61761 192 31337 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 16) 61953 192 27884 := checked (by decide +kernel)
private theorem s151_153 : Sum (candidate 16) 61761 384 59221 := join (a:=61761) (n:=192) (m:=192) (z:=31337) (w:=27884) s151_152 s152_153
private theorem s153_154 : Sum (candidate 16) 62145 192 35993 := checked (by decide +kernel)
private theorem s154_155 : Sum (candidate 16) 62337 192 41925 := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 16) 62529 8 1820 := checked (by decide +kernel)
private theorem s154_156 : Sum (candidate 16) 62337 200 43745 := join (a:=62337) (n:=192) (m:=8) (z:=41925) (w:=1820) s154_155 s155_156
private theorem s153_156 : Sum (candidate 16) 62145 392 79738 := join (a:=62145) (n:=192) (m:=200) (z:=35993) (w:=43745) s153_154 s154_156
private theorem s151_156 : Sum (candidate 16) 61761 776 138959 := join (a:=61761) (n:=384) (m:=392) (z:=59221) (w:=79738) s151_153 s153_156
private theorem s146_156 : Sum (candidate 16) 60801 1736 246954 := join (a:=60801) (n:=960) (m:=776) (z:=107995) (w:=138959) s146_151 s151_156
private theorem s136_156 : Sum (candidate 16) 58881 3656 712334 := join (a:=58881) (n:=1920) (m:=1736) (z:=465380) (w:=246954) s136_146 s146_156
private theorem s117_156 : Sum (candidate 16) 55233 7304 1449060 := join (a:=55233) (n:=3648) (m:=3656) (z:=736726) (w:=712334) s117_136 s136_156
private theorem s78_156 : Sum (candidate 16) 47745 14792 949026 := join (a:=47745) (n:=7488) (m:=7304) (z:=(-500034)) (w:=1449060) s78_117 s117_156
private theorem s0_156 : Sum (candidate 16) 32769 29768 1649111 := join (a:=32769) (n:=14976) (m:=14792) (z:=700085) (w:=949026) s0_78 s78_156
public theorem bound : Sum (candidate 16) 32769 29768 1649111 := s0_156
end ButheNumeric.Rect.RectHead16Part01
