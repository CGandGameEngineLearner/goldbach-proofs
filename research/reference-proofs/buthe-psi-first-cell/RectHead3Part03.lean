module
public import RectOps
namespace ButheNumeric.Rect.RectHead3Part03
private theorem s0_1 : Sum (candidate 3) 98305 192 (-74397) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 3) 98497 192 (-62414) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 3) 98305 384 (-136811) := join (a:=98305) (n:=192) (m:=192) (z:=(-74397)) (w:=(-62414)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 3) 98689 192 (-57806) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 3) 98881 192 (-51015) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 3) 99073 192 (-40179) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 3) 98881 384 (-91194) := join (a:=98881) (n:=192) (m:=192) (z:=(-51015)) (w:=(-40179)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 3) 98689 576 (-149000) := join (a:=98689) (n:=192) (m:=384) (z:=(-57806)) (w:=(-91194)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 3) 98305 960 (-285811) := join (a:=98305) (n:=384) (m:=576) (z:=(-136811)) (w:=(-149000)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 3) 99265 192 (-55743) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 3) 99457 192 (-64652) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 3) 99265 384 (-120395) := join (a:=99265) (n:=192) (m:=192) (z:=(-55743)) (w:=(-64652)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 3) 99649 192 (-70387) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 3) 99841 192 (-65631) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 3) 100033 192 (-80766) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 3) 99841 384 (-146397) := join (a:=99841) (n:=192) (m:=192) (z:=(-65631)) (w:=(-80766)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 3) 99649 576 (-216784) := join (a:=99649) (n:=192) (m:=384) (z:=(-70387)) (w:=(-146397)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 3) 99265 960 (-337179) := join (a:=99265) (n:=384) (m:=576) (z:=(-120395)) (w:=(-216784)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 3) 98305 1920 (-622990) := join (a:=98305) (n:=960) (m:=960) (z:=(-285811)) (w:=(-337179)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 3) 100225 192 (-84328) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 3) 100417 192 (-91785) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 3) 100225 384 (-176113) := join (a:=100225) (n:=192) (m:=192) (z:=(-84328)) (w:=(-91785)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 3) 100609 192 (-103810) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 3) 100801 192 (-101971) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 3) 100993 192 (-116402) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 3) 100801 384 (-218373) := join (a:=100801) (n:=192) (m:=192) (z:=(-101971)) (w:=(-116402)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 3) 100609 576 (-322183) := join (a:=100609) (n:=192) (m:=384) (z:=(-103810)) (w:=(-218373)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 3) 100225 960 (-498296) := join (a:=100225) (n:=384) (m:=576) (z:=(-176113)) (w:=(-322183)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 3) 101185 192 (-115873) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 3) 101377 192 (-109641) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 3) 101569 192 (-114938) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 3) 101377 384 (-224579) := join (a:=101377) (n:=192) (m:=192) (z:=(-109641)) (w:=(-114938)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 3) 101185 576 (-340452) := join (a:=101185) (n:=192) (m:=384) (z:=(-115873)) (w:=(-224579)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 3) 101761 192 (-105870) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 3) 101953 192 (-110532) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 3) 102145 192 (-117773) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 3) 101953 384 (-228305) := join (a:=101953) (n:=192) (m:=192) (z:=(-110532)) (w:=(-117773)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 3) 101761 576 (-334175) := join (a:=101761) (n:=192) (m:=384) (z:=(-105870)) (w:=(-228305)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 3) 101185 1152 (-674627) := join (a:=101185) (n:=576) (m:=576) (z:=(-340452)) (w:=(-334175)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 3) 100225 2112 (-1172923) := join (a:=100225) (n:=960) (m:=1152) (z:=(-498296)) (w:=(-674627)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 3) 98305 4032 (-1795913) := join (a:=98305) (n:=1920) (m:=2112) (z:=(-622990)) (w:=(-1172923)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 3) 102337 192 (-120030) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 3) 102529 192 (-122057) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 3) 102337 384 (-242087) := join (a:=102337) (n:=192) (m:=192) (z:=(-120030)) (w:=(-122057)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 3) 102721 192 (-124322) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 3) 102913 192 (-123539) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 3) 103105 192 (-117245) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 3) 102913 384 (-240784) := join (a:=102913) (n:=192) (m:=192) (z:=(-123539)) (w:=(-117245)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 3) 102721 576 (-365106) := join (a:=102721) (n:=192) (m:=384) (z:=(-124322)) (w:=(-240784)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 3) 102337 960 (-607193) := join (a:=102337) (n:=384) (m:=576) (z:=(-242087)) (w:=(-365106)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 3) 103297 192 (-117283) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 3) 103489 192 (-112886) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 3) 103297 384 (-230169) := join (a:=103297) (n:=192) (m:=192) (z:=(-117283)) (w:=(-112886)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 3) 103681 192 (-100063) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 3) 103873 192 (-92736) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 3) 104065 192 (-90112) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 3) 103873 384 (-182848) := join (a:=103873) (n:=192) (m:=192) (z:=(-92736)) (w:=(-90112)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 3) 103681 576 (-282911) := join (a:=103681) (n:=192) (m:=384) (z:=(-100063)) (w:=(-182848)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 3) 103297 960 (-513080) := join (a:=103297) (n:=384) (m:=576) (z:=(-230169)) (w:=(-282911)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 3) 102337 1920 (-1120273) := join (a:=102337) (n:=960) (m:=960) (z:=(-607193)) (w:=(-513080)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 3) 104257 192 (-64716) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 3) 104449 192 (-56596) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 3) 104257 384 (-121312) := join (a:=104257) (n:=192) (m:=192) (z:=(-64716)) (w:=(-56596)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 3) 104641 192 (-46347) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 3) 104833 192 (-47993) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 3) 105025 192 (-38644) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 3) 104833 384 (-86637) := join (a:=104833) (n:=192) (m:=192) (z:=(-47993)) (w:=(-38644)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 3) 104641 576 (-132984) := join (a:=104641) (n:=192) (m:=384) (z:=(-46347)) (w:=(-86637)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 3) 104257 960 (-254296) := join (a:=104257) (n:=384) (m:=576) (z:=(-121312)) (w:=(-132984)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 3) 105217 192 (-25624) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 3) 105409 192 (-23872) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 3) 105601 192 (-17314) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 3) 105409 384 (-41186) := join (a:=105409) (n:=192) (m:=192) (z:=(-23872)) (w:=(-17314)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 3) 105217 576 (-66810) := join (a:=105217) (n:=192) (m:=384) (z:=(-25624)) (w:=(-41186)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 3) 105793 192 (-5182) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 3) 105985 192 (-13704) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 3) 106177 192 (-1183) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 3) 105985 384 (-14887) := join (a:=105985) (n:=192) (m:=192) (z:=(-13704)) (w:=(-1183)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 3) 105793 576 (-20069) := join (a:=105793) (n:=192) (m:=384) (z:=(-5182)) (w:=(-14887)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 3) 105217 1152 (-86879) := join (a:=105217) (n:=576) (m:=576) (z:=(-66810)) (w:=(-20069)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 3) 104257 2112 (-341175) := join (a:=104257) (n:=960) (m:=1152) (z:=(-254296)) (w:=(-86879)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 3) 102337 4032 (-1461448) := join (a:=102337) (n:=1920) (m:=2112) (z:=(-1120273)) (w:=(-341175)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 3) 98305 8064 (-3257361) := join (a:=98305) (n:=4032) (m:=4032) (z:=(-1795913)) (w:=(-1461448)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 3) 106369 192 5508 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 3) 106561 192 9948 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 3) 106369 384 15456 := join (a:=106369) (n:=192) (m:=192) (z:=5508) (w:=9948) s42_43 s43_44
private theorem s44_45 : Sum (candidate 3) 106753 192 11449 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 3) 106945 192 25178 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 3) 107137 192 28373 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 3) 106945 384 53551 := join (a:=106945) (n:=192) (m:=192) (z:=25178) (w:=28373) s45_46 s46_47
private theorem s44_47 : Sum (candidate 3) 106753 576 65000 := join (a:=106753) (n:=192) (m:=384) (z:=11449) (w:=53551) s44_45 s45_47
private theorem s42_47 : Sum (candidate 3) 106369 960 80456 := join (a:=106369) (n:=384) (m:=576) (z:=15456) (w:=65000) s42_44 s44_47
private theorem s47_48 : Sum (candidate 3) 107329 192 38541 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 3) 107521 192 35108 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 3) 107329 384 73649 := join (a:=107329) (n:=192) (m:=192) (z:=38541) (w:=35108) s47_48 s48_49
private theorem s49_50 : Sum (candidate 3) 107713 192 36579 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 3) 107905 192 44044 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 3) 108097 192 43585 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 3) 107905 384 87629 := join (a:=107905) (n:=192) (m:=192) (z:=44044) (w:=43585) s50_51 s51_52
private theorem s49_52 : Sum (candidate 3) 107713 576 124208 := join (a:=107713) (n:=192) (m:=384) (z:=36579) (w:=87629) s49_50 s50_52
private theorem s47_52 : Sum (candidate 3) 107329 960 197857 := join (a:=107329) (n:=384) (m:=576) (z:=73649) (w:=124208) s47_49 s49_52
private theorem s42_52 : Sum (candidate 3) 106369 1920 278313 := join (a:=106369) (n:=960) (m:=960) (z:=80456) (w:=197857) s42_47 s47_52
private theorem s52_53 : Sum (candidate 3) 108289 192 56068 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 3) 108481 192 66171 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 3) 108289 384 122239 := join (a:=108289) (n:=192) (m:=192) (z:=56068) (w:=66171) s52_53 s53_54
private theorem s54_55 : Sum (candidate 3) 108673 192 73900 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 3) 108865 192 76505 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 3) 109057 192 73481 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 3) 108865 384 149986 := join (a:=108865) (n:=192) (m:=192) (z:=76505) (w:=73481) s55_56 s56_57
private theorem s54_57 : Sum (candidate 3) 108673 576 223886 := join (a:=108673) (n:=192) (m:=384) (z:=73900) (w:=149986) s54_55 s55_57
private theorem s52_57 : Sum (candidate 3) 108289 960 346125 := join (a:=108289) (n:=384) (m:=576) (z:=122239) (w:=223886) s52_54 s54_57
private theorem s57_58 : Sum (candidate 3) 109249 192 67378 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 3) 109441 192 59335 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 3) 109633 192 63254 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 3) 109441 384 122589 := join (a:=109441) (n:=192) (m:=192) (z:=59335) (w:=63254) s58_59 s59_60
private theorem s57_60 : Sum (candidate 3) 109249 576 189967 := join (a:=109249) (n:=192) (m:=384) (z:=67378) (w:=122589) s57_58 s58_60
private theorem s60_61 : Sum (candidate 3) 109825 192 50248 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 3) 110017 192 57764 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 3) 110209 192 51178 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 3) 110017 384 108942 := join (a:=110017) (n:=192) (m:=192) (z:=57764) (w:=51178) s61_62 s62_63
private theorem s60_63 : Sum (candidate 3) 109825 576 159190 := join (a:=109825) (n:=192) (m:=384) (z:=50248) (w:=108942) s60_61 s61_63
private theorem s57_63 : Sum (candidate 3) 109249 1152 349157 := join (a:=109249) (n:=576) (m:=576) (z:=189967) (w:=159190) s57_60 s60_63
private theorem s52_63 : Sum (candidate 3) 108289 2112 695282 := join (a:=108289) (n:=960) (m:=1152) (z:=346125) (w:=349157) s52_57 s57_63
private theorem s42_63 : Sum (candidate 3) 106369 4032 973595 := join (a:=106369) (n:=1920) (m:=2112) (z:=278313) (w:=695282) s42_52 s52_63
private theorem s63_64 : Sum (candidate 3) 110401 192 38606 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 3) 110593 192 32020 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 3) 110401 384 70626 := join (a:=110401) (n:=192) (m:=192) (z:=38606) (w:=32020) s63_64 s64_65
private theorem s65_66 : Sum (candidate 3) 110785 192 27583 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 3) 110977 192 24616 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 3) 111169 192 30373 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 3) 110977 384 54989 := join (a:=110977) (n:=192) (m:=192) (z:=24616) (w:=30373) s66_67 s67_68
private theorem s65_68 : Sum (candidate 3) 110785 576 82572 := join (a:=110785) (n:=192) (m:=384) (z:=27583) (w:=54989) s65_66 s66_68
private theorem s63_68 : Sum (candidate 3) 110401 960 153198 := join (a:=110401) (n:=384) (m:=576) (z:=70626) (w:=82572) s63_65 s65_68
private theorem s68_69 : Sum (candidate 3) 111361 192 28568 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 3) 111553 192 5868 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 3) 111745 192 13781 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 3) 111553 384 19649 := join (a:=111553) (n:=192) (m:=192) (z:=5868) (w:=13781) s69_70 s70_71
private theorem s68_71 : Sum (candidate 3) 111361 576 48217 := join (a:=111361) (n:=192) (m:=384) (z:=28568) (w:=19649) s68_69 s69_71
private theorem s71_72 : Sum (candidate 3) 111937 192 9285 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 3) 112129 192 5054 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 3) 112321 192 5619 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 3) 112129 384 10673 := join (a:=112129) (n:=192) (m:=192) (z:=5054) (w:=5619) s72_73 s73_74
private theorem s71_74 : Sum (candidate 3) 111937 576 19958 := join (a:=111937) (n:=192) (m:=384) (z:=9285) (w:=10673) s71_72 s72_74
private theorem s68_74 : Sum (candidate 3) 111361 1152 68175 := join (a:=111361) (n:=576) (m:=576) (z:=48217) (w:=19958) s68_71 s71_74
private theorem s63_74 : Sum (candidate 3) 110401 2112 221373 := join (a:=110401) (n:=960) (m:=1152) (z:=153198) (w:=68175) s63_68 s68_74
private theorem s74_75 : Sum (candidate 3) 112513 192 8531 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 3) 112705 192 (-6307) := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 3) 112513 384 2224 := join (a:=112513) (n:=192) (m:=192) (z:=8531) (w:=(-6307)) s74_75 s75_76
private theorem s76_77 : Sum (candidate 3) 112897 192 2252 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 3) 113089 192 5013 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 3) 113281 192 (-2972) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 3) 113089 384 2041 := join (a:=113089) (n:=192) (m:=192) (z:=5013) (w:=(-2972)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 3) 112897 576 4293 := join (a:=112897) (n:=192) (m:=384) (z:=2252) (w:=2041) s76_77 s77_79
private theorem s74_79 : Sum (candidate 3) 112513 960 6517 := join (a:=112513) (n:=384) (m:=576) (z:=2224) (w:=4293) s74_76 s76_79
private theorem s79_80 : Sum (candidate 3) 113473 192 9776 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 3) 113665 192 6293 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 3) 113857 192 (-1346) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 3) 113665 384 4947 := join (a:=113665) (n:=192) (m:=192) (z:=6293) (w:=(-1346)) s80_81 s81_82
private theorem s79_82 : Sum (candidate 3) 113473 576 14723 := join (a:=113473) (n:=192) (m:=384) (z:=9776) (w:=4947) s79_80 s80_82
private theorem s82_83 : Sum (candidate 3) 114049 192 3043 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 3) 114241 192 5244 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 3) 114433 192 (-8162) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 3) 114241 384 (-2918) := join (a:=114241) (n:=192) (m:=192) (z:=5244) (w:=(-8162)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 3) 114049 576 125 := join (a:=114049) (n:=192) (m:=384) (z:=3043) (w:=(-2918)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 3) 113473 1152 14848 := join (a:=113473) (n:=576) (m:=576) (z:=14723) (w:=125) s79_82 s82_85
private theorem s74_85 : Sum (candidate 3) 112513 2112 21365 := join (a:=112513) (n:=960) (m:=1152) (z:=6517) (w:=14848) s74_79 s79_85
private theorem s63_85 : Sum (candidate 3) 110401 4224 242738 := join (a:=110401) (n:=2112) (m:=2112) (z:=221373) (w:=21365) s63_74 s74_85
private theorem s42_85 : Sum (candidate 3) 106369 8256 1216333 := join (a:=106369) (n:=4032) (m:=4224) (z:=973595) (w:=242738) s42_63 s63_85
private theorem s0_85 : Sum (candidate 3) 98305 16320 (-2041028) := join (a:=98305) (n:=8064) (m:=8256) (z:=(-3257361)) (w:=1216333) s0_42 s42_85
private theorem s85_86 : Sum (candidate 3) 114625 192 (-14641) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 3) 114817 192 (-14534) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 3) 114625 384 (-29175) := join (a:=114625) (n:=192) (m:=192) (z:=(-14641)) (w:=(-14534)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 3) 115009 192 (-11173) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 3) 115201 192 (-13721) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 3) 115393 192 (-19671) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 3) 115201 384 (-33392) := join (a:=115201) (n:=192) (m:=192) (z:=(-13721)) (w:=(-19671)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 3) 115009 576 (-44565) := join (a:=115009) (n:=192) (m:=384) (z:=(-11173)) (w:=(-33392)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 3) 114625 960 (-73740) := join (a:=114625) (n:=384) (m:=576) (z:=(-29175)) (w:=(-44565)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 3) 115585 192 (-20329) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 3) 115777 192 (-34281) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 3) 115585 384 (-54610) := join (a:=115585) (n:=192) (m:=192) (z:=(-20329)) (w:=(-34281)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 3) 115969 192 (-36214) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 3) 116161 192 (-32696) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 3) 116353 192 (-37050) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 3) 116161 384 (-69746) := join (a:=116161) (n:=192) (m:=192) (z:=(-32696)) (w:=(-37050)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 3) 115969 576 (-105960) := join (a:=115969) (n:=192) (m:=384) (z:=(-36214)) (w:=(-69746)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 3) 115585 960 (-160570) := join (a:=115585) (n:=384) (m:=576) (z:=(-54610)) (w:=(-105960)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 3) 114625 1920 (-234310) := join (a:=114625) (n:=960) (m:=960) (z:=(-73740)) (w:=(-160570)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 3) 116545 192 (-46600) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 3) 116737 192 (-47285) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 3) 116545 384 (-93885) := join (a:=116545) (n:=192) (m:=192) (z:=(-46600)) (w:=(-47285)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 3) 116929 192 (-54234) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 3) 117121 192 (-43864) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 3) 117313 192 (-33314) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 3) 117121 384 (-77178) := join (a:=117121) (n:=192) (m:=192) (z:=(-43864)) (w:=(-33314)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 3) 116929 576 (-131412) := join (a:=116929) (n:=192) (m:=384) (z:=(-54234)) (w:=(-77178)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 3) 116545 960 (-225297) := join (a:=116545) (n:=384) (m:=576) (z:=(-93885)) (w:=(-131412)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 3) 117505 192 (-21756) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 3) 117697 192 (-3417) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 3) 117889 192 (-2903) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 3) 117697 384 (-6320) := join (a:=117697) (n:=192) (m:=192) (z:=(-3417)) (w:=(-2903)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 3) 117505 576 (-28076) := join (a:=117505) (n:=192) (m:=384) (z:=(-21756)) (w:=(-6320)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 3) 118081 192 (-160) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 3) 118273 192 10511 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 3) 118465 192 20020 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 3) 118273 384 30531 := join (a:=118273) (n:=192) (m:=192) (z:=10511) (w:=20020) s104_105 s105_106
private theorem s103_106 : Sum (candidate 3) 118081 576 30371 := join (a:=118081) (n:=192) (m:=384) (z:=(-160)) (w:=30531) s103_104 s104_106
private theorem s100_106 : Sum (candidate 3) 117505 1152 2295 := join (a:=117505) (n:=576) (m:=576) (z:=(-28076)) (w:=30371) s100_103 s103_106
private theorem s95_106 : Sum (candidate 3) 116545 2112 (-223002) := join (a:=116545) (n:=960) (m:=1152) (z:=(-225297)) (w:=2295) s95_100 s100_106
private theorem s85_106 : Sum (candidate 3) 114625 4032 (-457312) := join (a:=114625) (n:=1920) (m:=2112) (z:=(-234310)) (w:=(-223002)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 3) 118657 192 38569 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 3) 118849 192 51720 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 3) 118657 384 90289 := join (a:=118657) (n:=192) (m:=192) (z:=38569) (w:=51720) s106_107 s107_108
private theorem s108_109 : Sum (candidate 3) 119041 192 51935 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 3) 119233 192 32695 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 3) 119425 192 21207 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 3) 119233 384 53902 := join (a:=119233) (n:=192) (m:=192) (z:=32695) (w:=21207) s109_110 s110_111
private theorem s108_111 : Sum (candidate 3) 119041 576 105837 := join (a:=119041) (n:=192) (m:=384) (z:=51935) (w:=53902) s108_109 s109_111
private theorem s106_111 : Sum (candidate 3) 118657 960 196126 := join (a:=118657) (n:=384) (m:=576) (z:=90289) (w:=105837) s106_108 s108_111
private theorem s111_112 : Sum (candidate 3) 119617 192 28570 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 3) 119809 192 32053 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 3) 120001 192 33025 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 3) 119809 384 65078 := join (a:=119809) (n:=192) (m:=192) (z:=32053) (w:=33025) s112_113 s113_114
private theorem s111_114 : Sum (candidate 3) 119617 576 93648 := join (a:=119617) (n:=192) (m:=384) (z:=28570) (w:=65078) s111_112 s112_114
private theorem s114_115 : Sum (candidate 3) 120193 192 30403 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 3) 120385 192 27008 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 3) 120577 192 29403 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 3) 120385 384 56411 := join (a:=120385) (n:=192) (m:=192) (z:=27008) (w:=29403) s115_116 s116_117
private theorem s114_117 : Sum (candidate 3) 120193 576 86814 := join (a:=120193) (n:=192) (m:=384) (z:=30403) (w:=56411) s114_115 s115_117
private theorem s111_117 : Sum (candidate 3) 119617 1152 180462 := join (a:=119617) (n:=576) (m:=576) (z:=93648) (w:=86814) s111_114 s114_117
private theorem s106_117 : Sum (candidate 3) 118657 2112 376588 := join (a:=118657) (n:=960) (m:=1152) (z:=196126) (w:=180462) s106_111 s111_117
private theorem s117_118 : Sum (candidate 3) 120769 192 31024 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 3) 120961 192 21467 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 3) 120769 384 52491 := join (a:=120769) (n:=192) (m:=192) (z:=31024) (w:=21467) s117_118 s118_119
private theorem s119_120 : Sum (candidate 3) 121153 192 18364 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 3) 121345 192 9673 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 3) 121537 192 11966 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 3) 121345 384 21639 := join (a:=121345) (n:=192) (m:=192) (z:=9673) (w:=11966) s120_121 s121_122
private theorem s119_122 : Sum (candidate 3) 121153 576 40003 := join (a:=121153) (n:=192) (m:=384) (z:=18364) (w:=21639) s119_120 s120_122
private theorem s117_122 : Sum (candidate 3) 120769 960 92494 := join (a:=120769) (n:=384) (m:=576) (z:=52491) (w:=40003) s117_119 s119_122
private theorem s122_123 : Sum (candidate 3) 121729 192 13029 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 3) 121921 192 6711 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 3) 122113 192 2762 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 3) 121921 384 9473 := join (a:=121921) (n:=192) (m:=192) (z:=6711) (w:=2762) s123_124 s124_125
private theorem s122_125 : Sum (candidate 3) 121729 576 22502 := join (a:=121729) (n:=192) (m:=384) (z:=13029) (w:=9473) s122_123 s123_125
private theorem s125_126 : Sum (candidate 3) 122305 192 (-6346) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 3) 122497 192 (-16286) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 3) 122689 192 (-10930) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 3) 122497 384 (-27216) := join (a:=122497) (n:=192) (m:=192) (z:=(-16286)) (w:=(-10930)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 3) 122305 576 (-33562) := join (a:=122305) (n:=192) (m:=384) (z:=(-6346)) (w:=(-27216)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 3) 121729 1152 (-11060) := join (a:=121729) (n:=576) (m:=576) (z:=22502) (w:=(-33562)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 3) 120769 2112 81434 := join (a:=120769) (n:=960) (m:=1152) (z:=92494) (w:=(-11060)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 3) 118657 4224 458022 := join (a:=118657) (n:=2112) (m:=2112) (z:=376588) (w:=81434) s106_117 s117_128
private theorem s85_128 : Sum (candidate 3) 114625 8256 710 := join (a:=114625) (n:=4032) (m:=4224) (z:=(-457312)) (w:=458022) s85_106 s106_128
private theorem s128_129 : Sum (candidate 3) 122881 192 (-10610) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 3) 123073 192 269 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 3) 122881 384 (-10341) := join (a:=122881) (n:=192) (m:=192) (z:=(-10610)) (w:=269) s128_129 s129_130
private theorem s130_131 : Sum (candidate 3) 123265 192 8703 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 3) 123457 192 16118 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 3) 123649 192 27343 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 3) 123457 384 43461 := join (a:=123457) (n:=192) (m:=192) (z:=16118) (w:=27343) s131_132 s132_133
private theorem s130_133 : Sum (candidate 3) 123265 576 52164 := join (a:=123265) (n:=192) (m:=384) (z:=8703) (w:=43461) s130_131 s131_133
private theorem s128_133 : Sum (candidate 3) 122881 960 41823 := join (a:=122881) (n:=384) (m:=576) (z:=(-10341)) (w:=52164) s128_130 s130_133
private theorem s133_134 : Sum (candidate 3) 123841 192 23804 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 3) 124033 192 26141 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 3) 123841 384 49945 := join (a:=123841) (n:=192) (m:=192) (z:=23804) (w:=26141) s133_134 s134_135
private theorem s135_136 : Sum (candidate 3) 124225 192 19124 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 3) 124417 192 11659 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 3) 124609 192 18179 := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 3) 124417 384 29838 := join (a:=124417) (n:=192) (m:=192) (z:=11659) (w:=18179) s136_137 s137_138
private theorem s135_138 : Sum (candidate 3) 124225 576 48962 := join (a:=124225) (n:=192) (m:=384) (z:=19124) (w:=29838) s135_136 s136_138
private theorem s133_138 : Sum (candidate 3) 123841 960 98907 := join (a:=123841) (n:=384) (m:=576) (z:=49945) (w:=48962) s133_135 s135_138
private theorem s128_138 : Sum (candidate 3) 122881 1920 140730 := join (a:=122881) (n:=960) (m:=960) (z:=41823) (w:=98907) s128_133 s133_138
private theorem s138_139 : Sum (candidate 3) 124801 192 6624 := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 3) 124993 192 (-154) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 3) 124801 384 6470 := join (a:=124801) (n:=192) (m:=192) (z:=6624) (w:=(-154)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 3) 125185 192 (-263) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 3) 125377 192 10919 := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 3) 125569 192 26900 := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 3) 125377 384 37819 := join (a:=125377) (n:=192) (m:=192) (z:=10919) (w:=26900) s141_142 s142_143
private theorem s140_143 : Sum (candidate 3) 125185 576 37556 := join (a:=125185) (n:=192) (m:=384) (z:=(-263)) (w:=37819) s140_141 s141_143
private theorem s138_143 : Sum (candidate 3) 124801 960 44026 := join (a:=124801) (n:=384) (m:=576) (z:=6470) (w:=37556) s138_140 s140_143
private theorem s143_144 : Sum (candidate 3) 125761 192 30406 := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 3) 125953 192 36266 := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 3) 126145 192 37543 := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 3) 125953 384 73809 := join (a:=125953) (n:=192) (m:=192) (z:=36266) (w:=37543) s144_145 s145_146
private theorem s143_146 : Sum (candidate 3) 125761 576 104215 := join (a:=125761) (n:=192) (m:=384) (z:=30406) (w:=73809) s143_144 s144_146
private theorem s146_147 : Sum (candidate 3) 126337 192 42154 := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 3) 126529 192 39405 := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 3) 126721 192 43381 := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 3) 126529 384 82786 := join (a:=126529) (n:=192) (m:=192) (z:=39405) (w:=43381) s147_148 s148_149
private theorem s146_149 : Sum (candidate 3) 126337 576 124940 := join (a:=126337) (n:=192) (m:=384) (z:=42154) (w:=82786) s146_147 s147_149
private theorem s143_149 : Sum (candidate 3) 125761 1152 229155 := join (a:=125761) (n:=576) (m:=576) (z:=104215) (w:=124940) s143_146 s146_149
private theorem s138_149 : Sum (candidate 3) 124801 2112 273181 := join (a:=124801) (n:=960) (m:=1152) (z:=44026) (w:=229155) s138_143 s143_149
private theorem s128_149 : Sum (candidate 3) 122881 4032 413911 := join (a:=122881) (n:=1920) (m:=2112) (z:=140730) (w:=273181) s128_138 s138_149
private theorem s149_150 : Sum (candidate 3) 126913 192 35005 := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 3) 127105 192 32535 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 3) 126913 384 67540 := join (a:=126913) (n:=192) (m:=192) (z:=35005) (w:=32535) s149_150 s150_151
private theorem s151_152 : Sum (candidate 3) 127297 192 26746 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 3) 127489 192 41126 := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 3) 127681 192 44342 := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 3) 127489 384 85468 := join (a:=127489) (n:=192) (m:=192) (z:=41126) (w:=44342) s152_153 s153_154
private theorem s151_154 : Sum (candidate 3) 127297 576 112214 := join (a:=127297) (n:=192) (m:=384) (z:=26746) (w:=85468) s151_152 s152_154
private theorem s149_154 : Sum (candidate 3) 126913 960 179754 := join (a:=126913) (n:=384) (m:=576) (z:=67540) (w:=112214) s149_151 s151_154
private theorem s154_155 : Sum (candidate 3) 127873 192 34818 := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 3) 128065 192 32420 := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 3) 128257 192 35521 := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 3) 128065 384 67941 := join (a:=128065) (n:=192) (m:=192) (z:=32420) (w:=35521) s155_156 s156_157
private theorem s154_157 : Sum (candidate 3) 127873 576 102759 := join (a:=127873) (n:=192) (m:=384) (z:=34818) (w:=67941) s154_155 s155_157
private theorem s157_158 : Sum (candidate 3) 128449 192 35905 := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 3) 128641 192 41552 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 3) 128833 192 43845 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 3) 128641 384 85397 := join (a:=128641) (n:=192) (m:=192) (z:=41552) (w:=43845) s158_159 s159_160
private theorem s157_160 : Sum (candidate 3) 128449 576 121302 := join (a:=128449) (n:=192) (m:=384) (z:=35905) (w:=85397) s157_158 s158_160
private theorem s154_160 : Sum (candidate 3) 127873 1152 224061 := join (a:=127873) (n:=576) (m:=576) (z:=102759) (w:=121302) s154_157 s157_160
private theorem s149_160 : Sum (candidate 3) 126913 2112 403815 := join (a:=126913) (n:=960) (m:=1152) (z:=179754) (w:=224061) s149_154 s154_160
private theorem s160_161 : Sum (candidate 3) 129025 192 41308 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 3) 129217 192 43267 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 3) 129025 384 84575 := join (a:=129025) (n:=192) (m:=192) (z:=41308) (w:=43267) s160_161 s161_162
private theorem s162_163 : Sum (candidate 3) 129409 192 52084 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 3) 129601 192 55113 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 3) 129793 192 54952 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 3) 129601 384 110065 := join (a:=129601) (n:=192) (m:=192) (z:=55113) (w:=54952) s163_164 s164_165
private theorem s162_165 : Sum (candidate 3) 129409 576 162149 := join (a:=129409) (n:=192) (m:=384) (z:=52084) (w:=110065) s162_163 s163_165
private theorem s160_165 : Sum (candidate 3) 129025 960 246724 := join (a:=129025) (n:=384) (m:=576) (z:=84575) (w:=162149) s160_162 s162_165
private theorem s165_166 : Sum (candidate 3) 129985 192 54268 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 3) 130177 192 65092 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 3) 130369 192 61196 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 3) 130177 384 126288 := join (a:=130177) (n:=192) (m:=192) (z:=65092) (w:=61196) s166_167 s167_168
private theorem s165_168 : Sum (candidate 3) 129985 576 180556 := join (a:=129985) (n:=192) (m:=384) (z:=54268) (w:=126288) s165_166 s166_168
private theorem s168_169 : Sum (candidate 3) 130561 192 71452 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 3) 130753 192 77664 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 3) 130945 128 51558 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 3) 130753 320 129222 := join (a:=130753) (n:=192) (m:=128) (z:=77664) (w:=51558) s169_170 s170_171
private theorem s168_171 : Sum (candidate 3) 130561 512 200674 := join (a:=130561) (n:=192) (m:=320) (z:=71452) (w:=129222) s168_169 s169_171
private theorem s165_171 : Sum (candidate 3) 129985 1088 381230 := join (a:=129985) (n:=576) (m:=512) (z:=180556) (w:=200674) s165_168 s168_171
private theorem s160_171 : Sum (candidate 3) 129025 2048 627954 := join (a:=129025) (n:=960) (m:=1088) (z:=246724) (w:=381230) s160_165 s165_171
private theorem s149_171 : Sum (candidate 3) 126913 4160 1031769 := join (a:=126913) (n:=2112) (m:=2048) (z:=403815) (w:=627954) s149_160 s160_171
private theorem s128_171 : Sum (candidate 3) 122881 8192 1445680 := join (a:=122881) (n:=4032) (m:=4160) (z:=413911) (w:=1031769) s128_149 s149_171
private theorem s85_171 : Sum (candidate 3) 114625 16448 1446390 := join (a:=114625) (n:=8256) (m:=8192) (z:=710) (w:=1445680) s85_128 s128_171
private theorem s0_171 : Sum (candidate 3) 98305 32768 (-594638) := join (a:=98305) (n:=16320) (m:=16448) (z:=(-2041028)) (w:=1446390) s0_85 s85_171
public theorem bound : Sum (candidate 3) 98305 32768 (-594638) := s0_171
end ButheNumeric.Rect.RectHead3Part03
