module
public import RectOps
namespace ButheNumeric.Rect.RectHead4Part03
private theorem s0_1 : Sum (candidate 4) 98305 192 78589 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 4) 98497 192 85699 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 4) 98305 384 164288 := join (a:=98305) (n:=192) (m:=192) (z:=78589) (w:=85699) s0_1 s1_2
private theorem s2_3 : Sum (candidate 4) 98689 192 68821 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 4) 98881 192 63137 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 4) 99073 192 67258 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 4) 98881 384 130395 := join (a:=98881) (n:=192) (m:=192) (z:=63137) (w:=67258) s3_4 s4_5
private theorem s2_5 : Sum (candidate 4) 98689 576 199216 := join (a:=98689) (n:=192) (m:=384) (z:=68821) (w:=130395) s2_3 s3_5
private theorem s0_5 : Sum (candidate 4) 98305 960 363504 := join (a:=98305) (n:=384) (m:=576) (z:=164288) (w:=199216) s0_2 s2_5
private theorem s5_6 : Sum (candidate 4) 99265 192 58466 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 4) 99457 192 65253 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 4) 99265 384 123719 := join (a:=99265) (n:=192) (m:=192) (z:=58466) (w:=65253) s5_6 s6_7
private theorem s7_8 : Sum (candidate 4) 99649 192 64727 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 4) 99841 192 69391 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 4) 100033 192 61712 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 4) 99841 384 131103 := join (a:=99841) (n:=192) (m:=192) (z:=69391) (w:=61712) s8_9 s9_10
private theorem s7_10 : Sum (candidate 4) 99649 576 195830 := join (a:=99649) (n:=192) (m:=384) (z:=64727) (w:=131103) s7_8 s8_10
private theorem s5_10 : Sum (candidate 4) 99265 960 319549 := join (a:=99265) (n:=384) (m:=576) (z:=123719) (w:=195830) s5_7 s7_10
private theorem s0_10 : Sum (candidate 4) 98305 1920 683053 := join (a:=98305) (n:=960) (m:=960) (z:=363504) (w:=319549) s0_5 s5_10
private theorem s10_11 : Sum (candidate 4) 100225 192 55185 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 4) 100417 192 59885 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 4) 100225 384 115070 := join (a:=100225) (n:=192) (m:=192) (z:=55185) (w:=59885) s10_11 s11_12
private theorem s12_13 : Sum (candidate 4) 100609 192 73778 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 4) 100801 192 66367 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 4) 100993 192 52128 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 4) 100801 384 118495 := join (a:=100801) (n:=192) (m:=192) (z:=66367) (w:=52128) s13_14 s14_15
private theorem s12_15 : Sum (candidate 4) 100609 576 192273 := join (a:=100609) (n:=192) (m:=384) (z:=73778) (w:=118495) s12_13 s13_15
private theorem s10_15 : Sum (candidate 4) 100225 960 307343 := join (a:=100225) (n:=384) (m:=576) (z:=115070) (w:=192273) s10_12 s12_15
private theorem s15_16 : Sum (candidate 4) 101185 192 58581 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 4) 101377 192 60985 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 4) 101569 192 60829 := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 4) 101377 384 121814 := join (a:=101377) (n:=192) (m:=192) (z:=60985) (w:=60829) s16_17 s17_18
private theorem s15_18 : Sum (candidate 4) 101185 576 180395 := join (a:=101185) (n:=192) (m:=384) (z:=58581) (w:=121814) s15_16 s16_18
private theorem s18_19 : Sum (candidate 4) 101761 192 65910 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 4) 101953 192 63809 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 4) 102145 192 66382 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 4) 101953 384 130191 := join (a:=101953) (n:=192) (m:=192) (z:=63809) (w:=66382) s19_20 s20_21
private theorem s18_21 : Sum (candidate 4) 101761 576 196101 := join (a:=101761) (n:=192) (m:=384) (z:=65910) (w:=130191) s18_19 s19_21
private theorem s15_21 : Sum (candidate 4) 101185 1152 376496 := join (a:=101185) (n:=576) (m:=576) (z:=180395) (w:=196101) s15_18 s18_21
private theorem s10_21 : Sum (candidate 4) 100225 2112 683839 := join (a:=100225) (n:=960) (m:=1152) (z:=307343) (w:=376496) s10_15 s15_21
private theorem s0_21 : Sum (candidate 4) 98305 4032 1366892 := join (a:=98305) (n:=1920) (m:=2112) (z:=683053) (w:=683839) s0_10 s10_21
private theorem s21_22 : Sum (candidate 4) 102337 192 74832 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 4) 102529 192 67757 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 4) 102337 384 142589 := join (a:=102337) (n:=192) (m:=192) (z:=74832) (w:=67757) s21_22 s22_23
private theorem s23_24 : Sum (candidate 4) 102721 192 56722 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 4) 102913 192 47421 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 4) 103105 192 50027 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 4) 102913 384 97448 := join (a:=102913) (n:=192) (m:=192) (z:=47421) (w:=50027) s24_25 s25_26
private theorem s23_26 : Sum (candidate 4) 102721 576 154170 := join (a:=102721) (n:=192) (m:=384) (z:=56722) (w:=97448) s23_24 s24_26
private theorem s21_26 : Sum (candidate 4) 102337 960 296759 := join (a:=102337) (n:=384) (m:=576) (z:=142589) (w:=154170) s21_23 s23_26
private theorem s26_27 : Sum (candidate 4) 103297 192 55017 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 4) 103489 192 60386 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 4) 103297 384 115403 := join (a:=103297) (n:=192) (m:=192) (z:=55017) (w:=60386) s26_27 s27_28
private theorem s28_29 : Sum (candidate 4) 103681 192 61736 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 4) 103873 192 55660 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 4) 104065 192 51401 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 4) 103873 384 107061 := join (a:=103873) (n:=192) (m:=192) (z:=55660) (w:=51401) s29_30 s30_31
private theorem s28_31 : Sum (candidate 4) 103681 576 168797 := join (a:=103681) (n:=192) (m:=384) (z:=61736) (w:=107061) s28_29 s29_31
private theorem s26_31 : Sum (candidate 4) 103297 960 284200 := join (a:=103297) (n:=384) (m:=576) (z:=115403) (w:=168797) s26_28 s28_31
private theorem s21_31 : Sum (candidate 4) 102337 1920 580959 := join (a:=102337) (n:=960) (m:=960) (z:=296759) (w:=284200) s21_26 s26_31
private theorem s31_32 : Sum (candidate 4) 104257 192 68531 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 4) 104449 192 61108 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 4) 104257 384 129639 := join (a:=104257) (n:=192) (m:=192) (z:=68531) (w:=61108) s31_32 s32_33
private theorem s33_34 : Sum (candidate 4) 104641 192 60530 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 4) 104833 192 57831 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 4) 105025 192 60056 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 4) 104833 384 117887 := join (a:=104833) (n:=192) (m:=192) (z:=57831) (w:=60056) s34_35 s35_36
private theorem s33_36 : Sum (candidate 4) 104641 576 178417 := join (a:=104641) (n:=192) (m:=384) (z:=60530) (w:=117887) s33_34 s34_36
private theorem s31_36 : Sum (candidate 4) 104257 960 308056 := join (a:=104257) (n:=384) (m:=576) (z:=129639) (w:=178417) s31_33 s33_36
private theorem s36_37 : Sum (candidate 4) 105217 192 50524 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 4) 105409 192 53745 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 4) 105601 192 40638 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 4) 105409 384 94383 := join (a:=105409) (n:=192) (m:=192) (z:=53745) (w:=40638) s37_38 s38_39
private theorem s36_39 : Sum (candidate 4) 105217 576 144907 := join (a:=105217) (n:=192) (m:=384) (z:=50524) (w:=94383) s36_37 s37_39
private theorem s39_40 : Sum (candidate 4) 105793 192 36355 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 4) 105985 192 35825 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 4) 106177 192 28278 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 4) 105985 384 64103 := join (a:=105985) (n:=192) (m:=192) (z:=35825) (w:=28278) s40_41 s41_42
private theorem s39_42 : Sum (candidate 4) 105793 576 100458 := join (a:=105793) (n:=192) (m:=384) (z:=36355) (w:=64103) s39_40 s40_42
private theorem s36_42 : Sum (candidate 4) 105217 1152 245365 := join (a:=105217) (n:=576) (m:=576) (z:=144907) (w:=100458) s36_39 s39_42
private theorem s31_42 : Sum (candidate 4) 104257 2112 553421 := join (a:=104257) (n:=960) (m:=1152) (z:=308056) (w:=245365) s31_36 s36_42
private theorem s21_42 : Sum (candidate 4) 102337 4032 1134380 := join (a:=102337) (n:=1920) (m:=2112) (z:=580959) (w:=553421) s21_31 s31_42
private theorem s0_42 : Sum (candidate 4) 98305 8064 2501272 := join (a:=98305) (n:=4032) (m:=4032) (z:=1366892) (w:=1134380) s0_21 s21_42
private theorem s42_43 : Sum (candidate 4) 106369 192 23469 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 4) 106561 192 13703 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 4) 106369 384 37172 := join (a:=106369) (n:=192) (m:=192) (z:=23469) (w:=13703) s42_43 s43_44
private theorem s44_45 : Sum (candidate 4) 106753 192 17940 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 4) 106945 192 8378 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 4) 107137 192 6032 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 4) 106945 384 14410 := join (a:=106945) (n:=192) (m:=192) (z:=8378) (w:=6032) s45_46 s46_47
private theorem s44_47 : Sum (candidate 4) 106753 576 32350 := join (a:=106753) (n:=192) (m:=384) (z:=17940) (w:=14410) s44_45 s45_47
private theorem s42_47 : Sum (candidate 4) 106369 960 69522 := join (a:=106369) (n:=384) (m:=576) (z:=37172) (w:=32350) s42_44 s44_47
private theorem s47_48 : Sum (candidate 4) 107329 192 4399 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 4) 107521 192 (-13062) := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 4) 107329 384 (-8663) := join (a:=107329) (n:=192) (m:=192) (z:=4399) (w:=(-13062)) s47_48 s48_49
private theorem s49_50 : Sum (candidate 4) 107713 192 (-26101) := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 4) 107905 192 (-30220) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 4) 108097 192 (-43307) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 4) 107905 384 (-73527) := join (a:=107905) (n:=192) (m:=192) (z:=(-30220)) (w:=(-43307)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 4) 107713 576 (-99628) := join (a:=107713) (n:=192) (m:=384) (z:=(-26101)) (w:=(-73527)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 4) 107329 960 (-108291) := join (a:=107329) (n:=384) (m:=576) (z:=(-8663)) (w:=(-99628)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 4) 106369 1920 (-38769) := join (a:=106369) (n:=960) (m:=960) (z:=69522) (w:=(-108291)) s42_47 s47_52
private theorem s52_53 : Sum (candidate 4) 108289 192 (-40893) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 4) 108481 192 (-44360) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 4) 108289 384 (-85253) := join (a:=108289) (n:=192) (m:=192) (z:=(-40893)) (w:=(-44360)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 4) 108673 192 (-33831) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 4) 108865 192 (-36368) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 4) 109057 192 (-45362) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 4) 108865 384 (-81730) := join (a:=108865) (n:=192) (m:=192) (z:=(-36368)) (w:=(-45362)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 4) 108673 576 (-115561) := join (a:=108673) (n:=192) (m:=384) (z:=(-33831)) (w:=(-81730)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 4) 108289 960 (-200814) := join (a:=108289) (n:=384) (m:=576) (z:=(-85253)) (w:=(-115561)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 4) 109249 192 (-35095) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 4) 109441 192 (-41299) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 4) 109633 192 (-53104) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 4) 109441 384 (-94403) := join (a:=109441) (n:=192) (m:=192) (z:=(-41299)) (w:=(-53104)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 4) 109249 576 (-129498) := join (a:=109249) (n:=192) (m:=384) (z:=(-35095)) (w:=(-94403)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 4) 109825 192 (-49357) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 4) 110017 192 (-40892) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 4) 110209 192 (-33411) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 4) 110017 384 (-74303) := join (a:=110017) (n:=192) (m:=192) (z:=(-40892)) (w:=(-33411)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 4) 109825 576 (-123660) := join (a:=109825) (n:=192) (m:=384) (z:=(-49357)) (w:=(-74303)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 4) 109249 1152 (-253158) := join (a:=109249) (n:=576) (m:=576) (z:=(-129498)) (w:=(-123660)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 4) 108289 2112 (-453972) := join (a:=108289) (n:=960) (m:=1152) (z:=(-200814)) (w:=(-253158)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 4) 106369 4032 (-492741) := join (a:=106369) (n:=1920) (m:=2112) (z:=(-38769)) (w:=(-453972)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 4) 110401 192 (-30824) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 4) 110593 192 (-34384) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 4) 110401 384 (-65208) := join (a:=110401) (n:=192) (m:=192) (z:=(-30824)) (w:=(-34384)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 4) 110785 192 (-35050) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 4) 110977 192 (-42550) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 4) 111169 192 (-42511) := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 4) 110977 384 (-85061) := join (a:=110977) (n:=192) (m:=192) (z:=(-42550)) (w:=(-42511)) s66_67 s67_68
private theorem s65_68 : Sum (candidate 4) 110785 576 (-120111) := join (a:=110785) (n:=192) (m:=384) (z:=(-35050)) (w:=(-85061)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 4) 110401 960 (-185319) := join (a:=110401) (n:=384) (m:=576) (z:=(-65208)) (w:=(-120111)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 4) 111361 192 (-35871) := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 4) 111553 192 (-35386) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 4) 111745 192 (-28471) := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 4) 111553 384 (-63857) := join (a:=111553) (n:=192) (m:=192) (z:=(-35386)) (w:=(-28471)) s69_70 s70_71
private theorem s68_71 : Sum (candidate 4) 111361 576 (-99728) := join (a:=111361) (n:=192) (m:=384) (z:=(-35871)) (w:=(-63857)) s68_69 s69_71
private theorem s71_72 : Sum (candidate 4) 111937 192 (-11879) := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 4) 112129 192 (-7719) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 4) 112321 192 (-7170) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 4) 112129 384 (-14889) := join (a:=112129) (n:=192) (m:=192) (z:=(-7719)) (w:=(-7170)) s72_73 s73_74
private theorem s71_74 : Sum (candidate 4) 111937 576 (-26768) := join (a:=111937) (n:=192) (m:=384) (z:=(-11879)) (w:=(-14889)) s71_72 s72_74
private theorem s68_74 : Sum (candidate 4) 111361 1152 (-126496) := join (a:=111361) (n:=576) (m:=576) (z:=(-99728)) (w:=(-26768)) s68_71 s71_74
private theorem s63_74 : Sum (candidate 4) 110401 2112 (-311815) := join (a:=110401) (n:=960) (m:=1152) (z:=(-185319)) (w:=(-126496)) s63_68 s68_74
private theorem s74_75 : Sum (candidate 4) 112513 192 (-12588) := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 4) 112705 192 (-28683) := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 4) 112513 384 (-41271) := join (a:=112513) (n:=192) (m:=192) (z:=(-12588)) (w:=(-28683)) s74_75 s75_76
private theorem s76_77 : Sum (candidate 4) 112897 192 (-46891) := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 4) 113089 192 (-45049) := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 4) 113281 192 (-43634) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 4) 113089 384 (-88683) := join (a:=113089) (n:=192) (m:=192) (z:=(-45049)) (w:=(-43634)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 4) 112897 576 (-135574) := join (a:=112897) (n:=192) (m:=384) (z:=(-46891)) (w:=(-88683)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 4) 112513 960 (-176845) := join (a:=112513) (n:=384) (m:=576) (z:=(-41271)) (w:=(-135574)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 4) 113473 192 (-46566) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 4) 113665 192 (-57019) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 4) 113857 192 (-59676) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 4) 113665 384 (-116695) := join (a:=113665) (n:=192) (m:=192) (z:=(-57019)) (w:=(-59676)) s80_81 s81_82
private theorem s79_82 : Sum (candidate 4) 113473 576 (-163261) := join (a:=113473) (n:=192) (m:=384) (z:=(-46566)) (w:=(-116695)) s79_80 s80_82
private theorem s82_83 : Sum (candidate 4) 114049 192 (-51376) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 4) 114241 192 (-54875) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 4) 114433 192 (-60086) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 4) 114241 384 (-114961) := join (a:=114241) (n:=192) (m:=192) (z:=(-54875)) (w:=(-60086)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 4) 114049 576 (-166337) := join (a:=114049) (n:=192) (m:=384) (z:=(-51376)) (w:=(-114961)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 4) 113473 1152 (-329598) := join (a:=113473) (n:=576) (m:=576) (z:=(-163261)) (w:=(-166337)) s79_82 s82_85
private theorem s74_85 : Sum (candidate 4) 112513 2112 (-506443) := join (a:=112513) (n:=960) (m:=1152) (z:=(-176845)) (w:=(-329598)) s74_79 s79_85
private theorem s63_85 : Sum (candidate 4) 110401 4224 (-818258) := join (a:=110401) (n:=2112) (m:=2112) (z:=(-311815)) (w:=(-506443)) s63_74 s74_85
private theorem s42_85 : Sum (candidate 4) 106369 8256 (-1310999) := join (a:=106369) (n:=4032) (m:=4224) (z:=(-492741)) (w:=(-818258)) s42_63 s63_85
private theorem s0_85 : Sum (candidate 4) 98305 16320 1190273 := join (a:=98305) (n:=8064) (m:=8256) (z:=2501272) (w:=(-1310999)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 4) 114625 192 (-65015) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 4) 114817 192 (-61822) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 4) 114625 384 (-126837) := join (a:=114625) (n:=192) (m:=192) (z:=(-65015)) (w:=(-61822)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 4) 115009 192 (-66059) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 4) 115201 192 (-67491) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 4) 115393 192 (-73187) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 4) 115201 384 (-140678) := join (a:=115201) (n:=192) (m:=192) (z:=(-67491)) (w:=(-73187)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 4) 115009 576 (-206737) := join (a:=115009) (n:=192) (m:=384) (z:=(-66059)) (w:=(-140678)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 4) 114625 960 (-333574) := join (a:=114625) (n:=384) (m:=576) (z:=(-126837)) (w:=(-206737)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 4) 115585 192 (-87974) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 4) 115777 192 (-91267) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 4) 115585 384 (-179241) := join (a:=115585) (n:=192) (m:=192) (z:=(-87974)) (w:=(-91267)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 4) 115969 192 (-80888) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 4) 116161 192 (-75114) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 4) 116353 192 (-80875) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 4) 116161 384 (-155989) := join (a:=116161) (n:=192) (m:=192) (z:=(-75114)) (w:=(-80875)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 4) 115969 576 (-236877) := join (a:=115969) (n:=192) (m:=384) (z:=(-80888)) (w:=(-155989)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 4) 115585 960 (-416118) := join (a:=115585) (n:=384) (m:=576) (z:=(-179241)) (w:=(-236877)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 4) 114625 1920 (-749692) := join (a:=114625) (n:=960) (m:=960) (z:=(-333574)) (w:=(-416118)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 4) 116545 192 (-75726) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 4) 116737 192 (-70025) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 4) 116545 384 (-145751) := join (a:=116545) (n:=192) (m:=192) (z:=(-75726)) (w:=(-70025)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 4) 116929 192 (-78009) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 4) 117121 192 (-87776) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 4) 117313 192 (-80116) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 4) 117121 384 (-167892) := join (a:=117121) (n:=192) (m:=192) (z:=(-87776)) (w:=(-80116)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 4) 116929 576 (-245901) := join (a:=116929) (n:=192) (m:=384) (z:=(-78009)) (w:=(-167892)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 4) 116545 960 (-391652) := join (a:=116545) (n:=384) (m:=576) (z:=(-145751)) (w:=(-245901)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 4) 117505 192 (-81946) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 4) 117697 192 (-75292) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 4) 117889 192 (-78344) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 4) 117697 384 (-153636) := join (a:=117697) (n:=192) (m:=192) (z:=(-75292)) (w:=(-78344)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 4) 117505 576 (-235582) := join (a:=117505) (n:=192) (m:=384) (z:=(-81946)) (w:=(-153636)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 4) 118081 192 (-78522) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 4) 118273 192 (-90904) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 4) 118465 192 (-87084) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 4) 118273 384 (-177988) := join (a:=118273) (n:=192) (m:=192) (z:=(-90904)) (w:=(-87084)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 4) 118081 576 (-256510) := join (a:=118081) (n:=192) (m:=384) (z:=(-78522)) (w:=(-177988)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 4) 117505 1152 (-492092) := join (a:=117505) (n:=576) (m:=576) (z:=(-235582)) (w:=(-256510)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 4) 116545 2112 (-883744) := join (a:=116545) (n:=960) (m:=1152) (z:=(-391652)) (w:=(-492092)) s95_100 s100_106
private theorem s85_106 : Sum (candidate 4) 114625 4032 (-1633436) := join (a:=114625) (n:=1920) (m:=2112) (z:=(-749692)) (w:=(-883744)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 4) 118657 192 (-84962) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 4) 118849 192 (-75373) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 4) 118657 384 (-160335) := join (a:=118657) (n:=192) (m:=192) (z:=(-84962)) (w:=(-75373)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 4) 119041 192 (-68975) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 4) 119233 192 (-70132) := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 4) 119425 192 (-64179) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 4) 119233 384 (-134311) := join (a:=119233) (n:=192) (m:=192) (z:=(-70132)) (w:=(-64179)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 4) 119041 576 (-203286) := join (a:=119041) (n:=192) (m:=384) (z:=(-68975)) (w:=(-134311)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 4) 118657 960 (-363621) := join (a:=118657) (n:=384) (m:=576) (z:=(-160335)) (w:=(-203286)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 4) 119617 192 (-65587) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 4) 119809 192 (-64973) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 4) 120001 192 (-65166) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 4) 119809 384 (-130139) := join (a:=119809) (n:=192) (m:=192) (z:=(-64973)) (w:=(-65166)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 4) 119617 576 (-195726) := join (a:=119617) (n:=192) (m:=384) (z:=(-65587)) (w:=(-130139)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 4) 120193 192 (-55536) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 4) 120385 192 (-56998) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 4) 120577 192 (-64467) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 4) 120385 384 (-121465) := join (a:=120385) (n:=192) (m:=192) (z:=(-56998)) (w:=(-64467)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 4) 120193 576 (-177001) := join (a:=120193) (n:=192) (m:=384) (z:=(-55536)) (w:=(-121465)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 4) 119617 1152 (-372727) := join (a:=119617) (n:=576) (m:=576) (z:=(-195726)) (w:=(-177001)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 4) 118657 2112 (-736348) := join (a:=118657) (n:=960) (m:=1152) (z:=(-363621)) (w:=(-372727)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 4) 120769 192 (-61634) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 4) 120961 192 (-59149) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 4) 120769 384 (-120783) := join (a:=120769) (n:=192) (m:=192) (z:=(-61634)) (w:=(-59149)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 4) 121153 192 (-48224) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 4) 121345 192 (-51465) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 4) 121537 192 (-56722) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 4) 121345 384 (-108187) := join (a:=121345) (n:=192) (m:=192) (z:=(-51465)) (w:=(-56722)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 4) 121153 576 (-156411) := join (a:=121153) (n:=192) (m:=384) (z:=(-48224)) (w:=(-108187)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 4) 120769 960 (-277194) := join (a:=120769) (n:=384) (m:=576) (z:=(-120783)) (w:=(-156411)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 4) 121729 192 (-54077) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 4) 121921 192 (-50033) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 4) 122113 192 (-55065) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 4) 121921 384 (-105098) := join (a:=121921) (n:=192) (m:=192) (z:=(-50033)) (w:=(-55065)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 4) 121729 576 (-159175) := join (a:=121729) (n:=192) (m:=384) (z:=(-54077)) (w:=(-105098)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 4) 122305 192 (-57153) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 4) 122497 192 (-66135) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 4) 122689 192 (-78207) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 4) 122497 384 (-144342) := join (a:=122497) (n:=192) (m:=192) (z:=(-66135)) (w:=(-78207)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 4) 122305 576 (-201495) := join (a:=122305) (n:=192) (m:=384) (z:=(-57153)) (w:=(-144342)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 4) 121729 1152 (-360670) := join (a:=121729) (n:=576) (m:=576) (z:=(-159175)) (w:=(-201495)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 4) 120769 2112 (-637864) := join (a:=120769) (n:=960) (m:=1152) (z:=(-277194)) (w:=(-360670)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 4) 118657 4224 (-1374212) := join (a:=118657) (n:=2112) (m:=2112) (z:=(-736348)) (w:=(-637864)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 4) 114625 8256 (-3007648) := join (a:=114625) (n:=4032) (m:=4224) (z:=(-1633436)) (w:=(-1374212)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 4) 122881 192 (-76218) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 4) 123073 192 (-65681) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 4) 122881 384 (-141899) := join (a:=122881) (n:=192) (m:=192) (z:=(-76218)) (w:=(-65681)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 4) 123265 192 (-58530) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 4) 123457 192 (-68147) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 4) 123649 192 (-62577) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 4) 123457 384 (-130724) := join (a:=123457) (n:=192) (m:=192) (z:=(-68147)) (w:=(-62577)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 4) 123265 576 (-189254) := join (a:=123265) (n:=192) (m:=384) (z:=(-58530)) (w:=(-130724)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 4) 122881 960 (-331153) := join (a:=122881) (n:=384) (m:=576) (z:=(-141899)) (w:=(-189254)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 4) 123841 192 (-66647) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 4) 124033 192 (-66257) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 4) 123841 384 (-132904) := join (a:=123841) (n:=192) (m:=192) (z:=(-66647)) (w:=(-66257)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 4) 124225 192 (-61947) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 4) 124417 192 (-56696) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 4) 124609 192 (-53498) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 4) 124417 384 (-110194) := join (a:=124417) (n:=192) (m:=192) (z:=(-56696)) (w:=(-53498)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 4) 124225 576 (-172141) := join (a:=124225) (n:=192) (m:=384) (z:=(-61947)) (w:=(-110194)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 4) 123841 960 (-305045) := join (a:=123841) (n:=384) (m:=576) (z:=(-132904)) (w:=(-172141)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 4) 122881 1920 (-636198) := join (a:=122881) (n:=960) (m:=960) (z:=(-331153)) (w:=(-305045)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 4) 124801 192 (-47452) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 4) 124993 192 (-48984) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 4) 124801 384 (-96436) := join (a:=124801) (n:=192) (m:=192) (z:=(-47452)) (w:=(-48984)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 4) 125185 192 (-42121) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 4) 125377 192 (-46233) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 4) 125569 192 (-54556) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 4) 125377 384 (-100789) := join (a:=125377) (n:=192) (m:=192) (z:=(-46233)) (w:=(-54556)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 4) 125185 576 (-142910) := join (a:=125185) (n:=192) (m:=384) (z:=(-42121)) (w:=(-100789)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 4) 124801 960 (-239346) := join (a:=124801) (n:=384) (m:=576) (z:=(-96436)) (w:=(-142910)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 4) 125761 192 (-54301) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 4) 125953 192 (-42894) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 4) 126145 192 (-36975) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 4) 125953 384 (-79869) := join (a:=125953) (n:=192) (m:=192) (z:=(-42894)) (w:=(-36975)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 4) 125761 576 (-134170) := join (a:=125761) (n:=192) (m:=384) (z:=(-54301)) (w:=(-79869)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 4) 126337 192 (-33149) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 4) 126529 192 (-36043) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 4) 126721 192 (-42825) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 4) 126529 384 (-78868) := join (a:=126529) (n:=192) (m:=192) (z:=(-36043)) (w:=(-42825)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 4) 126337 576 (-112017) := join (a:=126337) (n:=192) (m:=384) (z:=(-33149)) (w:=(-78868)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 4) 125761 1152 (-246187) := join (a:=125761) (n:=576) (m:=576) (z:=(-134170)) (w:=(-112017)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 4) 124801 2112 (-485533) := join (a:=124801) (n:=960) (m:=1152) (z:=(-239346)) (w:=(-246187)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 4) 122881 4032 (-1121731) := join (a:=122881) (n:=1920) (m:=2112) (z:=(-636198)) (w:=(-485533)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 4) 126913 192 (-51491) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 4) 127105 192 (-53761) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 4) 126913 384 (-105252) := join (a:=126913) (n:=192) (m:=192) (z:=(-51491)) (w:=(-53761)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 4) 127297 192 (-57980) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 4) 127489 192 (-54658) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 4) 127681 192 (-55060) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 4) 127489 384 (-109718) := join (a:=127489) (n:=192) (m:=192) (z:=(-54658)) (w:=(-55060)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 4) 127297 576 (-167698) := join (a:=127297) (n:=192) (m:=384) (z:=(-57980)) (w:=(-109718)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 4) 126913 960 (-272950) := join (a:=126913) (n:=384) (m:=576) (z:=(-105252)) (w:=(-167698)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 4) 127873 192 (-46647) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 4) 128065 192 (-45869) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 4) 128257 192 (-46418) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 4) 128065 384 (-92287) := join (a:=128065) (n:=192) (m:=192) (z:=(-45869)) (w:=(-46418)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 4) 127873 576 (-138934) := join (a:=127873) (n:=192) (m:=384) (z:=(-46647)) (w:=(-92287)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 4) 128449 192 (-33269) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 4) 128641 192 (-39581) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 4) 128833 192 (-43715) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 4) 128641 384 (-83296) := join (a:=128641) (n:=192) (m:=192) (z:=(-39581)) (w:=(-43715)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 4) 128449 576 (-116565) := join (a:=128449) (n:=192) (m:=384) (z:=(-33269)) (w:=(-83296)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 4) 127873 1152 (-255499) := join (a:=127873) (n:=576) (m:=576) (z:=(-138934)) (w:=(-116565)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 4) 126913 2112 (-528449) := join (a:=126913) (n:=960) (m:=1152) (z:=(-272950)) (w:=(-255499)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 4) 129025 192 (-44826) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 4) 129217 192 (-43431) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 4) 129025 384 (-88257) := join (a:=129025) (n:=192) (m:=192) (z:=(-44826)) (w:=(-43431)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 4) 129409 192 (-44166) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 4) 129601 192 (-37075) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 4) 129793 192 (-28670) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 4) 129601 384 (-65745) := join (a:=129601) (n:=192) (m:=192) (z:=(-37075)) (w:=(-28670)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 4) 129409 576 (-109911) := join (a:=129409) (n:=192) (m:=384) (z:=(-44166)) (w:=(-65745)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 4) 129025 960 (-198168) := join (a:=129025) (n:=384) (m:=576) (z:=(-88257)) (w:=(-109911)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 4) 129985 192 (-30646) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 4) 130177 192 (-30720) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 4) 130369 192 (-24286) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 4) 130177 384 (-55006) := join (a:=130177) (n:=192) (m:=192) (z:=(-30720)) (w:=(-24286)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 4) 129985 576 (-85652) := join (a:=129985) (n:=192) (m:=384) (z:=(-30646)) (w:=(-55006)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 4) 130561 192 (-9383) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 4) 130753 192 75 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 4) 130945 128 4375 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 4) 130753 320 4450 := join (a:=130753) (n:=192) (m:=128) (z:=75) (w:=4375) s169_170 s170_171
private theorem s168_171 : Sum (candidate 4) 130561 512 (-4933) := join (a:=130561) (n:=192) (m:=320) (z:=(-9383)) (w:=4450) s168_169 s169_171
private theorem s165_171 : Sum (candidate 4) 129985 1088 (-90585) := join (a:=129985) (n:=576) (m:=512) (z:=(-85652)) (w:=(-4933)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 4) 129025 2048 (-288753) := join (a:=129025) (n:=960) (m:=1088) (z:=(-198168)) (w:=(-90585)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 4) 126913 4160 (-817202) := join (a:=126913) (n:=2112) (m:=2048) (z:=(-528449)) (w:=(-288753)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 4) 122881 8192 (-1938933) := join (a:=122881) (n:=4032) (m:=4160) (z:=(-1121731)) (w:=(-817202)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 4) 114625 16448 (-4946581) := join (a:=114625) (n:=8256) (m:=8192) (z:=(-3007648)) (w:=(-1938933)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 4) 98305 32768 (-3756308) := join (a:=98305) (n:=16320) (m:=16448) (z:=1190273) (w:=(-4946581)) s0_85 s85_171
public theorem bound : Sum (candidate 4) 98305 32768 (-3756308) := s0_171
end ButheNumeric.Rect.RectHead4Part03
