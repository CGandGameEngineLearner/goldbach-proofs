module
public import RectOps
namespace ButheNumeric.Rect.RectHead7Part01
private theorem s0_1 : Sum (candidate 7) 32769 192 99545 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 7) 32961 192 97620 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 7) 32769 384 197165 := join (a:=32769) (n:=192) (m:=192) (z:=99545) (w:=97620) s0_1 s1_2
private theorem s2_3 : Sum (candidate 7) 33153 192 67904 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 7) 33345 192 32591 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 7) 33537 192 43987 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 7) 33345 384 76578 := join (a:=33345) (n:=192) (m:=192) (z:=32591) (w:=43987) s3_4 s4_5
private theorem s2_5 : Sum (candidate 7) 33153 576 144482 := join (a:=33153) (n:=192) (m:=384) (z:=67904) (w:=76578) s2_3 s3_5
private theorem s0_5 : Sum (candidate 7) 32769 960 341647 := join (a:=32769) (n:=384) (m:=576) (z:=197165) (w:=144482) s0_2 s2_5
private theorem s5_6 : Sum (candidate 7) 33729 192 57617 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 7) 33921 192 45204 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 7) 33729 384 102821 := join (a:=33729) (n:=192) (m:=192) (z:=57617) (w:=45204) s5_6 s6_7
private theorem s7_8 : Sum (candidate 7) 34113 192 42973 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 7) 34305 192 49058 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 7) 34497 192 52465 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 7) 34305 384 101523 := join (a:=34305) (n:=192) (m:=192) (z:=49058) (w:=52465) s8_9 s9_10
private theorem s7_10 : Sum (candidate 7) 34113 576 144496 := join (a:=34113) (n:=192) (m:=384) (z:=42973) (w:=101523) s7_8 s8_10
private theorem s5_10 : Sum (candidate 7) 33729 960 247317 := join (a:=33729) (n:=384) (m:=576) (z:=102821) (w:=144496) s5_7 s7_10
private theorem s0_10 : Sum (candidate 7) 32769 1920 588964 := join (a:=32769) (n:=960) (m:=960) (z:=341647) (w:=247317) s0_5 s5_10
private theorem s10_11 : Sum (candidate 7) 34689 192 14491 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 7) 34881 192 20748 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 7) 34689 384 35239 := join (a:=34689) (n:=192) (m:=192) (z:=14491) (w:=20748) s10_11 s11_12
private theorem s12_13 : Sum (candidate 7) 35073 192 31003 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 7) 35265 192 39634 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 7) 35457 192 48401 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 7) 35265 384 88035 := join (a:=35265) (n:=192) (m:=192) (z:=39634) (w:=48401) s13_14 s14_15
private theorem s12_15 : Sum (candidate 7) 35073 576 119038 := join (a:=35073) (n:=192) (m:=384) (z:=31003) (w:=88035) s12_13 s13_15
private theorem s10_15 : Sum (candidate 7) 34689 960 154277 := join (a:=34689) (n:=384) (m:=576) (z:=35239) (w:=119038) s10_12 s12_15
private theorem s15_16 : Sum (candidate 7) 35649 192 30863 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 7) 35841 192 16301 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 7) 36033 192 (-4699) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 7) 35841 384 11602 := join (a:=35841) (n:=192) (m:=192) (z:=16301) (w:=(-4699)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 7) 35649 576 42465 := join (a:=35649) (n:=192) (m:=384) (z:=30863) (w:=11602) s15_16 s16_18
private theorem s18_19 : Sum (candidate 7) 36225 192 18620 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 7) 36417 192 35110 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 7) 36609 192 25633 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 7) 36417 384 60743 := join (a:=36417) (n:=192) (m:=192) (z:=35110) (w:=25633) s19_20 s20_21
private theorem s18_21 : Sum (candidate 7) 36225 576 79363 := join (a:=36225) (n:=192) (m:=384) (z:=18620) (w:=60743) s18_19 s19_21
private theorem s15_21 : Sum (candidate 7) 35649 1152 121828 := join (a:=35649) (n:=576) (m:=576) (z:=42465) (w:=79363) s15_18 s18_21
private theorem s10_21 : Sum (candidate 7) 34689 2112 276105 := join (a:=34689) (n:=960) (m:=1152) (z:=154277) (w:=121828) s10_15 s15_21
private theorem s0_21 : Sum (candidate 7) 32769 4032 865069 := join (a:=32769) (n:=1920) (m:=2112) (z:=588964) (w:=276105) s0_10 s10_21
private theorem s21_22 : Sum (candidate 7) 36801 192 37714 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 7) 36993 192 25506 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 7) 36801 384 63220 := join (a:=36801) (n:=192) (m:=192) (z:=37714) (w:=25506) s21_22 s22_23
private theorem s23_24 : Sum (candidate 7) 37185 192 17314 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 7) 37377 192 26646 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 7) 37569 192 32941 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 7) 37377 384 59587 := join (a:=37377) (n:=192) (m:=192) (z:=26646) (w:=32941) s24_25 s25_26
private theorem s23_26 : Sum (candidate 7) 37185 576 76901 := join (a:=37185) (n:=192) (m:=384) (z:=17314) (w:=59587) s23_24 s24_26
private theorem s21_26 : Sum (candidate 7) 36801 960 140121 := join (a:=36801) (n:=384) (m:=576) (z:=63220) (w:=76901) s21_23 s23_26
private theorem s26_27 : Sum (candidate 7) 37761 192 22215 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 7) 37953 192 (-17438) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 7) 37761 384 4777 := join (a:=37761) (n:=192) (m:=192) (z:=22215) (w:=(-17438)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 7) 38145 192 (-27945) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 7) 38337 192 (-5485) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 7) 38529 192 495 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 7) 38337 384 (-4990) := join (a:=38337) (n:=192) (m:=192) (z:=(-5485)) (w:=495) s29_30 s30_31
private theorem s28_31 : Sum (candidate 7) 38145 576 (-32935) := join (a:=38145) (n:=192) (m:=384) (z:=(-27945)) (w:=(-4990)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 7) 37761 960 (-28158) := join (a:=37761) (n:=384) (m:=576) (z:=4777) (w:=(-32935)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 7) 36801 1920 111963 := join (a:=36801) (n:=960) (m:=960) (z:=140121) (w:=(-28158)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 7) 38721 192 13517 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 7) 38913 192 37610 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 7) 38721 384 51127 := join (a:=38721) (n:=192) (m:=192) (z:=13517) (w:=37610) s31_32 s32_33
private theorem s33_34 : Sum (candidate 7) 39105 192 11023 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 7) 39297 192 (-1702) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 7) 39489 192 21709 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 7) 39297 384 20007 := join (a:=39297) (n:=192) (m:=192) (z:=(-1702)) (w:=21709) s34_35 s35_36
private theorem s33_36 : Sum (candidate 7) 39105 576 31030 := join (a:=39105) (n:=192) (m:=384) (z:=11023) (w:=20007) s33_34 s34_36
private theorem s31_36 : Sum (candidate 7) 38721 960 82157 := join (a:=38721) (n:=384) (m:=576) (z:=51127) (w:=31030) s31_33 s33_36
private theorem s36_37 : Sum (candidate 7) 39681 192 33878 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 7) 39873 192 38890 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 7) 40065 192 42698 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 7) 39873 384 81588 := join (a:=39873) (n:=192) (m:=192) (z:=38890) (w:=42698) s37_38 s38_39
private theorem s36_39 : Sum (candidate 7) 39681 576 115466 := join (a:=39681) (n:=192) (m:=384) (z:=33878) (w:=81588) s36_37 s37_39
private theorem s39_40 : Sum (candidate 7) 40257 192 12801 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 7) 40449 192 (-17099) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 7) 40641 192 (-13379) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 7) 40449 384 (-30478) := join (a:=40449) (n:=192) (m:=192) (z:=(-17099)) (w:=(-13379)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 7) 40257 576 (-17677) := join (a:=40257) (n:=192) (m:=384) (z:=12801) (w:=(-30478)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 7) 39681 1152 97789 := join (a:=39681) (n:=576) (m:=576) (z:=115466) (w:=(-17677)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 7) 38721 2112 179946 := join (a:=38721) (n:=960) (m:=1152) (z:=82157) (w:=97789) s31_36 s36_42
private theorem s21_42 : Sum (candidate 7) 36801 4032 291909 := join (a:=36801) (n:=1920) (m:=2112) (z:=111963) (w:=179946) s21_31 s31_42
private theorem s0_42 : Sum (candidate 7) 32769 8064 1156978 := join (a:=32769) (n:=4032) (m:=4032) (z:=865069) (w:=291909) s0_21 s21_42
private theorem s42_43 : Sum (candidate 7) 40833 192 (-45471) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 7) 41025 192 (-87680) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 7) 40833 384 (-133151) := join (a:=40833) (n:=192) (m:=192) (z:=(-45471)) (w:=(-87680)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 7) 41217 192 (-97256) := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 7) 41409 192 (-94184) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 7) 41601 192 (-72995) := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 7) 41409 384 (-167179) := join (a:=41409) (n:=192) (m:=192) (z:=(-94184)) (w:=(-72995)) s45_46 s46_47
private theorem s44_47 : Sum (candidate 7) 41217 576 (-264435) := join (a:=41217) (n:=192) (m:=384) (z:=(-97256)) (w:=(-167179)) s44_45 s45_47
private theorem s42_47 : Sum (candidate 7) 40833 960 (-397586) := join (a:=40833) (n:=384) (m:=576) (z:=(-133151)) (w:=(-264435)) s42_44 s44_47
private theorem s47_48 : Sum (candidate 7) 41793 192 (-57295) := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 7) 41985 192 (-69124) := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 7) 41793 384 (-126419) := join (a:=41793) (n:=192) (m:=192) (z:=(-57295)) (w:=(-69124)) s47_48 s48_49
private theorem s49_50 : Sum (candidate 7) 42177 192 (-62125) := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 7) 42369 192 (-46585) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 7) 42561 192 (-64809) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 7) 42369 384 (-111394) := join (a:=42369) (n:=192) (m:=192) (z:=(-46585)) (w:=(-64809)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 7) 42177 576 (-173519) := join (a:=42177) (n:=192) (m:=384) (z:=(-62125)) (w:=(-111394)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 7) 41793 960 (-299938) := join (a:=41793) (n:=384) (m:=576) (z:=(-126419)) (w:=(-173519)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 7) 40833 1920 (-697524) := join (a:=40833) (n:=960) (m:=960) (z:=(-397586)) (w:=(-299938)) s42_47 s47_52
private theorem s52_53 : Sum (candidate 7) 42753 192 (-70973) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 7) 42945 192 (-88958) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 7) 42753 384 (-159931) := join (a:=42753) (n:=192) (m:=192) (z:=(-70973)) (w:=(-88958)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 7) 43137 192 (-106203) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 7) 43329 192 (-113861) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 7) 43521 192 (-110254) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 7) 43329 384 (-224115) := join (a:=43329) (n:=192) (m:=192) (z:=(-113861)) (w:=(-110254)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 7) 43137 576 (-330318) := join (a:=43137) (n:=192) (m:=384) (z:=(-106203)) (w:=(-224115)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 7) 42753 960 (-490249) := join (a:=42753) (n:=384) (m:=576) (z:=(-159931)) (w:=(-330318)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 7) 43713 192 (-115151) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 7) 43905 192 (-123324) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 7) 44097 192 (-119922) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 7) 43905 384 (-243246) := join (a:=43905) (n:=192) (m:=192) (z:=(-123324)) (w:=(-119922)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 7) 43713 576 (-358397) := join (a:=43713) (n:=192) (m:=384) (z:=(-115151)) (w:=(-243246)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 7) 44289 192 (-112652) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 7) 44481 192 (-92671) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 7) 44673 192 (-61149) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 7) 44481 384 (-153820) := join (a:=44481) (n:=192) (m:=192) (z:=(-92671)) (w:=(-61149)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 7) 44289 576 (-266472) := join (a:=44289) (n:=192) (m:=384) (z:=(-112652)) (w:=(-153820)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 7) 43713 1152 (-624869) := join (a:=43713) (n:=576) (m:=576) (z:=(-358397)) (w:=(-266472)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 7) 42753 2112 (-1115118) := join (a:=42753) (n:=960) (m:=1152) (z:=(-490249)) (w:=(-624869)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 7) 40833 4032 (-1812642) := join (a:=40833) (n:=1920) (m:=2112) (z:=(-697524)) (w:=(-1115118)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 7) 44865 192 (-44979) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 7) 45057 192 (-26518) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 7) 44865 384 (-71497) := join (a:=44865) (n:=192) (m:=192) (z:=(-44979)) (w:=(-26518)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 7) 45249 192 (-11838) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 7) 45441 192 (-4224) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 7) 45633 192 9722 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 7) 45441 384 5498 := join (a:=45441) (n:=192) (m:=192) (z:=(-4224)) (w:=9722) s66_67 s67_68
private theorem s65_68 : Sum (candidate 7) 45249 576 (-6340) := join (a:=45249) (n:=192) (m:=384) (z:=(-11838)) (w:=5498) s65_66 s66_68
private theorem s63_68 : Sum (candidate 7) 44865 960 (-77837) := join (a:=44865) (n:=384) (m:=576) (z:=(-71497)) (w:=(-6340)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 7) 45825 192 26901 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 7) 46017 192 36642 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 7) 46209 192 42518 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 7) 46017 384 79160 := join (a:=46017) (n:=192) (m:=192) (z:=36642) (w:=42518) s69_70 s70_71
private theorem s68_71 : Sum (candidate 7) 45825 576 106061 := join (a:=45825) (n:=192) (m:=384) (z:=26901) (w:=79160) s68_69 s69_71
private theorem s71_72 : Sum (candidate 7) 46401 192 61986 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 7) 46593 192 74528 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 7) 46785 192 65577 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 7) 46593 384 140105 := join (a:=46593) (n:=192) (m:=192) (z:=74528) (w:=65577) s72_73 s73_74
private theorem s71_74 : Sum (candidate 7) 46401 576 202091 := join (a:=46401) (n:=192) (m:=384) (z:=61986) (w:=140105) s71_72 s72_74
private theorem s68_74 : Sum (candidate 7) 45825 1152 308152 := join (a:=45825) (n:=576) (m:=576) (z:=106061) (w:=202091) s68_71 s71_74
private theorem s63_74 : Sum (candidate 7) 44865 2112 230315 := join (a:=44865) (n:=960) (m:=1152) (z:=(-77837)) (w:=308152) s63_68 s68_74
private theorem s74_75 : Sum (candidate 7) 46977 192 56826 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 7) 47169 192 51584 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 7) 46977 384 108410 := join (a:=46977) (n:=192) (m:=192) (z:=56826) (w:=51584) s74_75 s75_76
private theorem s76_77 : Sum (candidate 7) 47361 192 30466 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 7) 47553 192 28365 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 7) 47745 192 14289 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 7) 47553 384 42654 := join (a:=47553) (n:=192) (m:=192) (z:=28365) (w:=14289) s77_78 s78_79
private theorem s76_79 : Sum (candidate 7) 47361 576 73120 := join (a:=47361) (n:=192) (m:=384) (z:=30466) (w:=42654) s76_77 s77_79
private theorem s74_79 : Sum (candidate 7) 46977 960 181530 := join (a:=46977) (n:=384) (m:=576) (z:=108410) (w:=73120) s74_76 s76_79
private theorem s79_80 : Sum (candidate 7) 47937 192 8589 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 7) 48129 192 6235 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 7) 48321 192 403 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 7) 48129 384 6638 := join (a:=48129) (n:=192) (m:=192) (z:=6235) (w:=403) s80_81 s81_82
private theorem s79_82 : Sum (candidate 7) 47937 576 15227 := join (a:=47937) (n:=192) (m:=384) (z:=8589) (w:=6638) s79_80 s80_82
private theorem s82_83 : Sum (candidate 7) 48513 192 2832 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 7) 48705 192 2048 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 7) 48897 192 2914 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 7) 48705 384 4962 := join (a:=48705) (n:=192) (m:=192) (z:=2048) (w:=2914) s83_84 s84_85
private theorem s82_85 : Sum (candidate 7) 48513 576 7794 := join (a:=48513) (n:=192) (m:=384) (z:=2832) (w:=4962) s82_83 s83_85
private theorem s79_85 : Sum (candidate 7) 47937 1152 23021 := join (a:=47937) (n:=576) (m:=576) (z:=15227) (w:=7794) s79_82 s82_85
private theorem s74_85 : Sum (candidate 7) 46977 2112 204551 := join (a:=46977) (n:=960) (m:=1152) (z:=181530) (w:=23021) s74_79 s79_85
private theorem s63_85 : Sum (candidate 7) 44865 4224 434866 := join (a:=44865) (n:=2112) (m:=2112) (z:=230315) (w:=204551) s63_74 s74_85
private theorem s42_85 : Sum (candidate 7) 40833 8256 (-1377776) := join (a:=40833) (n:=4032) (m:=4224) (z:=(-1812642)) (w:=434866) s42_63 s63_85
private theorem s0_85 : Sum (candidate 7) 32769 16320 (-220798) := join (a:=32769) (n:=8064) (m:=8256) (z:=1156978) (w:=(-1377776)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 7) 49089 192 (-14484) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 7) 49281 192 (-12840) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 7) 49089 384 (-27324) := join (a:=49089) (n:=192) (m:=192) (z:=(-14484)) (w:=(-12840)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 7) 49473 192 (-22424) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 7) 49665 192 (-36038) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 7) 49857 192 (-41480) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 7) 49665 384 (-77518) := join (a:=49665) (n:=192) (m:=192) (z:=(-36038)) (w:=(-41480)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 7) 49473 576 (-99942) := join (a:=49473) (n:=192) (m:=384) (z:=(-22424)) (w:=(-77518)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 7) 49089 960 (-127266) := join (a:=49089) (n:=384) (m:=576) (z:=(-27324)) (w:=(-99942)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 7) 50049 192 (-50768) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 7) 50241 192 (-30117) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 7) 50049 384 (-80885) := join (a:=50049) (n:=192) (m:=192) (z:=(-50768)) (w:=(-30117)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 7) 50433 192 (-3580) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 7) 50625 192 8207 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 7) 50817 192 41160 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 7) 50625 384 49367 := join (a:=50625) (n:=192) (m:=192) (z:=8207) (w:=41160) s93_94 s94_95
private theorem s92_95 : Sum (candidate 7) 50433 576 45787 := join (a:=50433) (n:=192) (m:=384) (z:=(-3580)) (w:=49367) s92_93 s93_95
private theorem s90_95 : Sum (candidate 7) 50049 960 (-35098) := join (a:=50049) (n:=384) (m:=576) (z:=(-80885)) (w:=45787) s90_92 s92_95
private theorem s85_95 : Sum (candidate 7) 49089 1920 (-162364) := join (a:=49089) (n:=960) (m:=960) (z:=(-127266)) (w:=(-35098)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 7) 51009 192 41489 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 7) 51201 192 26533 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 7) 51009 384 68022 := join (a:=51009) (n:=192) (m:=192) (z:=41489) (w:=26533) s95_96 s96_97
private theorem s97_98 : Sum (candidate 7) 51393 192 31903 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 7) 51585 192 28675 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 7) 51777 192 24028 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 7) 51585 384 52703 := join (a:=51585) (n:=192) (m:=192) (z:=28675) (w:=24028) s98_99 s99_100
private theorem s97_100 : Sum (candidate 7) 51393 576 84606 := join (a:=51393) (n:=192) (m:=384) (z:=31903) (w:=52703) s97_98 s98_100
private theorem s95_100 : Sum (candidate 7) 51009 960 152628 := join (a:=51009) (n:=384) (m:=576) (z:=68022) (w:=84606) s95_97 s97_100
private theorem s100_101 : Sum (candidate 7) 51969 192 11142 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 7) 52161 192 10132 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 7) 52353 192 (-6842) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 7) 52161 384 3290 := join (a:=52161) (n:=192) (m:=192) (z:=10132) (w:=(-6842)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 7) 51969 576 14432 := join (a:=51969) (n:=192) (m:=384) (z:=11142) (w:=3290) s100_101 s101_103
private theorem s103_104 : Sum (candidate 7) 52545 192 (-11221) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 7) 52737 192 4651 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 7) 52929 192 22770 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 7) 52737 384 27421 := join (a:=52737) (n:=192) (m:=192) (z:=4651) (w:=22770) s104_105 s105_106
private theorem s103_106 : Sum (candidate 7) 52545 576 16200 := join (a:=52545) (n:=192) (m:=384) (z:=(-11221)) (w:=27421) s103_104 s104_106
private theorem s100_106 : Sum (candidate 7) 51969 1152 30632 := join (a:=51969) (n:=576) (m:=576) (z:=14432) (w:=16200) s100_103 s103_106
private theorem s95_106 : Sum (candidate 7) 51009 2112 183260 := join (a:=51009) (n:=960) (m:=1152) (z:=152628) (w:=30632) s95_100 s100_106
private theorem s85_106 : Sum (candidate 7) 49089 4032 20896 := join (a:=49089) (n:=1920) (m:=2112) (z:=(-162364)) (w:=183260) s85_95 s95_106
private theorem s106_107 : Sum (candidate 7) 53121 192 23524 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 7) 53313 192 14566 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 7) 53121 384 38090 := join (a:=53121) (n:=192) (m:=192) (z:=23524) (w:=14566) s106_107 s107_108
private theorem s108_109 : Sum (candidate 7) 53505 192 944 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 7) 53697 192 15566 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 7) 53889 192 32930 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 7) 53697 384 48496 := join (a:=53697) (n:=192) (m:=192) (z:=15566) (w:=32930) s109_110 s110_111
private theorem s108_111 : Sum (candidate 7) 53505 576 49440 := join (a:=53505) (n:=192) (m:=384) (z:=944) (w:=48496) s108_109 s109_111
private theorem s106_111 : Sum (candidate 7) 53121 960 87530 := join (a:=53121) (n:=384) (m:=576) (z:=38090) (w:=49440) s106_108 s108_111
private theorem s111_112 : Sum (candidate 7) 54081 192 40575 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 7) 54273 192 39526 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 7) 54465 192 30520 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 7) 54273 384 70046 := join (a:=54273) (n:=192) (m:=192) (z:=39526) (w:=30520) s112_113 s113_114
private theorem s111_114 : Sum (candidate 7) 54081 576 110621 := join (a:=54081) (n:=192) (m:=384) (z:=40575) (w:=70046) s111_112 s112_114
private theorem s114_115 : Sum (candidate 7) 54657 192 41654 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 7) 54849 192 33931 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 7) 55041 192 39046 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 7) 54849 384 72977 := join (a:=54849) (n:=192) (m:=192) (z:=33931) (w:=39046) s115_116 s116_117
private theorem s114_117 : Sum (candidate 7) 54657 576 114631 := join (a:=54657) (n:=192) (m:=384) (z:=41654) (w:=72977) s114_115 s115_117
private theorem s111_117 : Sum (candidate 7) 54081 1152 225252 := join (a:=54081) (n:=576) (m:=576) (z:=110621) (w:=114631) s111_114 s114_117
private theorem s106_117 : Sum (candidate 7) 53121 2112 312782 := join (a:=53121) (n:=960) (m:=1152) (z:=87530) (w:=225252) s106_111 s111_117
private theorem s117_118 : Sum (candidate 7) 55233 192 42432 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 7) 55425 192 51984 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 7) 55233 384 94416 := join (a:=55233) (n:=192) (m:=192) (z:=42432) (w:=51984) s117_118 s118_119
private theorem s119_120 : Sum (candidate 7) 55617 192 55405 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 7) 55809 192 65106 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 7) 56001 192 76761 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 7) 55809 384 141867 := join (a:=55809) (n:=192) (m:=192) (z:=65106) (w:=76761) s120_121 s121_122
private theorem s119_122 : Sum (candidate 7) 55617 576 197272 := join (a:=55617) (n:=192) (m:=384) (z:=55405) (w:=141867) s119_120 s120_122
private theorem s117_122 : Sum (candidate 7) 55233 960 291688 := join (a:=55233) (n:=384) (m:=576) (z:=94416) (w:=197272) s117_119 s119_122
private theorem s122_123 : Sum (candidate 7) 56193 192 82102 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 7) 56385 192 66976 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 7) 56577 192 65773 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 7) 56385 384 132749 := join (a:=56385) (n:=192) (m:=192) (z:=66976) (w:=65773) s123_124 s124_125
private theorem s122_125 : Sum (candidate 7) 56193 576 214851 := join (a:=56193) (n:=192) (m:=384) (z:=82102) (w:=132749) s122_123 s123_125
private theorem s125_126 : Sum (candidate 7) 56769 192 61790 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 7) 56961 192 67030 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 7) 57153 192 60336 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 7) 56961 384 127366 := join (a:=56961) (n:=192) (m:=192) (z:=67030) (w:=60336) s126_127 s127_128
private theorem s125_128 : Sum (candidate 7) 56769 576 189156 := join (a:=56769) (n:=192) (m:=384) (z:=61790) (w:=127366) s125_126 s126_128
private theorem s122_128 : Sum (candidate 7) 56193 1152 404007 := join (a:=56193) (n:=576) (m:=576) (z:=214851) (w:=189156) s122_125 s125_128
private theorem s117_128 : Sum (candidate 7) 55233 2112 695695 := join (a:=55233) (n:=960) (m:=1152) (z:=291688) (w:=404007) s117_122 s122_128
private theorem s106_128 : Sum (candidate 7) 53121 4224 1008477 := join (a:=53121) (n:=2112) (m:=2112) (z:=312782) (w:=695695) s106_117 s117_128
private theorem s85_128 : Sum (candidate 7) 49089 8256 1029373 := join (a:=49089) (n:=4032) (m:=4224) (z:=20896) (w:=1008477) s85_106 s106_128
private theorem s128_129 : Sum (candidate 7) 57345 192 61301 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 7) 57537 192 68219 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 7) 57345 384 129520 := join (a:=57345) (n:=192) (m:=192) (z:=61301) (w:=68219) s128_129 s129_130
private theorem s130_131 : Sum (candidate 7) 57729 192 55085 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 7) 57921 192 60658 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 7) 58113 192 65287 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 7) 57921 384 125945 := join (a:=57921) (n:=192) (m:=192) (z:=60658) (w:=65287) s131_132 s132_133
private theorem s130_133 : Sum (candidate 7) 57729 576 181030 := join (a:=57729) (n:=192) (m:=384) (z:=55085) (w:=125945) s130_131 s131_133
private theorem s128_133 : Sum (candidate 7) 57345 960 310550 := join (a:=57345) (n:=384) (m:=576) (z:=129520) (w:=181030) s128_130 s130_133
private theorem s133_134 : Sum (candidate 7) 58305 192 65727 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 7) 58497 192 71259 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 7) 58305 384 136986 := join (a:=58305) (n:=192) (m:=192) (z:=65727) (w:=71259) s133_134 s134_135
private theorem s135_136 : Sum (candidate 7) 58689 192 53321 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 7) 58881 192 49892 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 7) 59073 192 59982 := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 7) 58881 384 109874 := join (a:=58881) (n:=192) (m:=192) (z:=49892) (w:=59982) s136_137 s137_138
private theorem s135_138 : Sum (candidate 7) 58689 576 163195 := join (a:=58689) (n:=192) (m:=384) (z:=53321) (w:=109874) s135_136 s136_138
private theorem s133_138 : Sum (candidate 7) 58305 960 300181 := join (a:=58305) (n:=384) (m:=576) (z:=136986) (w:=163195) s133_135 s135_138
private theorem s128_138 : Sum (candidate 7) 57345 1920 610731 := join (a:=57345) (n:=960) (m:=960) (z:=310550) (w:=300181) s128_133 s133_138
private theorem s138_139 : Sum (candidate 7) 59265 192 58473 := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 7) 59457 192 58249 := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 7) 59265 384 116722 := join (a:=59265) (n:=192) (m:=192) (z:=58473) (w:=58249) s138_139 s139_140
private theorem s140_141 : Sum (candidate 7) 59649 192 61831 := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 7) 59841 192 59231 := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 7) 60033 192 54908 := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 7) 59841 384 114139 := join (a:=59841) (n:=192) (m:=192) (z:=59231) (w:=54908) s141_142 s142_143
private theorem s140_143 : Sum (candidate 7) 59649 576 175970 := join (a:=59649) (n:=192) (m:=384) (z:=61831) (w:=114139) s140_141 s141_143
private theorem s138_143 : Sum (candidate 7) 59265 960 292692 := join (a:=59265) (n:=384) (m:=576) (z:=116722) (w:=175970) s138_140 s140_143
private theorem s143_144 : Sum (candidate 7) 60225 192 49237 := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 7) 60417 192 37049 := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 7) 60609 192 30310 := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 7) 60417 384 67359 := join (a:=60417) (n:=192) (m:=192) (z:=37049) (w:=30310) s144_145 s145_146
private theorem s143_146 : Sum (candidate 7) 60225 576 116596 := join (a:=60225) (n:=192) (m:=384) (z:=49237) (w:=67359) s143_144 s144_146
private theorem s146_147 : Sum (candidate 7) 60801 192 17969 := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 7) 60993 192 14779 := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 7) 61185 192 5195 := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 7) 60993 384 19974 := join (a:=60993) (n:=192) (m:=192) (z:=14779) (w:=5195) s147_148 s148_149
private theorem s146_149 : Sum (candidate 7) 60801 576 37943 := join (a:=60801) (n:=192) (m:=384) (z:=17969) (w:=19974) s146_147 s147_149
private theorem s143_149 : Sum (candidate 7) 60225 1152 154539 := join (a:=60225) (n:=576) (m:=576) (z:=116596) (w:=37943) s143_146 s146_149
private theorem s138_149 : Sum (candidate 7) 59265 2112 447231 := join (a:=59265) (n:=960) (m:=1152) (z:=292692) (w:=154539) s138_143 s143_149
private theorem s128_149 : Sum (candidate 7) 57345 4032 1057962 := join (a:=57345) (n:=1920) (m:=2112) (z:=610731) (w:=447231) s128_138 s138_149
private theorem s149_150 : Sum (candidate 7) 61377 192 (-8119) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 7) 61569 192 (-28532) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 7) 61377 384 (-36651) := join (a:=61377) (n:=192) (m:=192) (z:=(-8119)) (w:=(-28532)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 7) 61761 192 (-41073) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 7) 61953 192 (-42433) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 7) 62145 192 (-36250) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 7) 61953 384 (-78683) := join (a:=61953) (n:=192) (m:=192) (z:=(-42433)) (w:=(-36250)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 7) 61761 576 (-119756) := join (a:=61761) (n:=192) (m:=384) (z:=(-41073)) (w:=(-78683)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 7) 61377 960 (-156407) := join (a:=61377) (n:=384) (m:=576) (z:=(-36651)) (w:=(-119756)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 7) 62337 192 (-39631) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 7) 62529 192 (-45261) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 7) 62721 192 (-48944) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 7) 62529 384 (-94205) := join (a:=62529) (n:=192) (m:=192) (z:=(-45261)) (w:=(-48944)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 7) 62337 576 (-133836) := join (a:=62337) (n:=192) (m:=384) (z:=(-39631)) (w:=(-94205)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 7) 62913 192 (-34776) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 7) 63105 192 (-32599) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 7) 63297 192 (-37579) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 7) 63105 384 (-70178) := join (a:=63105) (n:=192) (m:=192) (z:=(-32599)) (w:=(-37579)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 7) 62913 576 (-104954) := join (a:=62913) (n:=192) (m:=384) (z:=(-34776)) (w:=(-70178)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 7) 62337 1152 (-238790) := join (a:=62337) (n:=576) (m:=576) (z:=(-133836)) (w:=(-104954)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 7) 61377 2112 (-395197) := join (a:=61377) (n:=960) (m:=1152) (z:=(-156407)) (w:=(-238790)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 7) 63489 192 (-41490) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 7) 63681 192 (-35106) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 7) 63489 384 (-76596) := join (a:=63489) (n:=192) (m:=192) (z:=(-41490)) (w:=(-35106)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 7) 63873 192 (-19494) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 7) 64065 192 (-7100) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 7) 64257 192 (-14662) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 7) 64065 384 (-21762) := join (a:=64065) (n:=192) (m:=192) (z:=(-7100)) (w:=(-14662)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 7) 63873 576 (-41256) := join (a:=63873) (n:=192) (m:=384) (z:=(-19494)) (w:=(-21762)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 7) 63489 960 (-117852) := join (a:=63489) (n:=384) (m:=576) (z:=(-76596)) (w:=(-41256)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 7) 64449 192 (-42730) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 7) 64641 192 (-43459) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 7) 64833 192 (-50360) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 7) 64641 384 (-93819) := join (a:=64641) (n:=192) (m:=192) (z:=(-43459)) (w:=(-50360)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 7) 64449 576 (-136549) := join (a:=64449) (n:=192) (m:=384) (z:=(-42730)) (w:=(-93819)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 7) 65025 192 (-58212) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 7) 65217 192 (-53021) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 7) 65409 128 (-41017) := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 7) 65217 320 (-94038) := join (a:=65217) (n:=192) (m:=128) (z:=(-53021)) (w:=(-41017)) s169_170 s170_171
private theorem s168_171 : Sum (candidate 7) 65025 512 (-152250) := join (a:=65025) (n:=192) (m:=320) (z:=(-58212)) (w:=(-94038)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 7) 64449 1088 (-288799) := join (a:=64449) (n:=576) (m:=512) (z:=(-136549)) (w:=(-152250)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 7) 63489 2048 (-406651) := join (a:=63489) (n:=960) (m:=1088) (z:=(-117852)) (w:=(-288799)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 7) 61377 4160 (-801848) := join (a:=61377) (n:=2112) (m:=2048) (z:=(-395197)) (w:=(-406651)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 7) 57345 8192 256114 := join (a:=57345) (n:=4032) (m:=4160) (z:=1057962) (w:=(-801848)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 7) 49089 16448 1285487 := join (a:=49089) (n:=8256) (m:=8192) (z:=1029373) (w:=256114) s85_128 s128_171
private theorem s0_171 : Sum (candidate 7) 32769 32768 1064689 := join (a:=32769) (n:=16320) (m:=16448) (z:=(-220798)) (w:=1285487) s0_85 s85_171
public theorem bound : Sum (candidate 7) 32769 32768 1064689 := s0_171
end ButheNumeric.Rect.RectHead7Part01
