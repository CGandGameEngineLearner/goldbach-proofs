module
public import RectOps
namespace ButheNumeric.Rect.RectHead5Part03
private theorem s0_1 : Sum (candidate 5) 98305 192 (-75369) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 5) 98497 192 (-61468) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 5) 98305 384 (-136837) := join (a:=98305) (n:=192) (m:=192) (z:=(-75369)) (w:=(-61468)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 5) 98689 192 (-64743) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 5) 98881 192 (-63364) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 5) 99073 192 (-68063) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 5) 98881 384 (-131427) := join (a:=98881) (n:=192) (m:=192) (z:=(-63364)) (w:=(-68063)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 5) 98689 576 (-196170) := join (a:=98689) (n:=192) (m:=384) (z:=(-64743)) (w:=(-131427)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 5) 98305 960 (-333007) := join (a:=98305) (n:=384) (m:=576) (z:=(-136837)) (w:=(-196170)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 5) 99265 192 (-63287) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 5) 99457 192 (-58993) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 5) 99265 384 (-122280) := join (a:=99265) (n:=192) (m:=192) (z:=(-63287)) (w:=(-58993)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 5) 99649 192 (-53695) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 5) 99841 192 (-47768) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 5) 100033 192 (-46185) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 5) 99841 384 (-93953) := join (a:=99841) (n:=192) (m:=192) (z:=(-47768)) (w:=(-46185)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 5) 99649 576 (-147648) := join (a:=99649) (n:=192) (m:=384) (z:=(-53695)) (w:=(-93953)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 5) 99265 960 (-269928) := join (a:=99265) (n:=384) (m:=576) (z:=(-122280)) (w:=(-147648)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 5) 98305 1920 (-602935) := join (a:=98305) (n:=960) (m:=960) (z:=(-333007)) (w:=(-269928)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 5) 100225 192 (-44455) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 5) 100417 192 (-53091) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 5) 100225 384 (-97546) := join (a:=100225) (n:=192) (m:=192) (z:=(-44455)) (w:=(-53091)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 5) 100609 192 (-53130) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 5) 100801 192 (-39877) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 5) 100993 192 (-34040) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 5) 100801 384 (-73917) := join (a:=100801) (n:=192) (m:=192) (z:=(-39877)) (w:=(-34040)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 5) 100609 576 (-127047) := join (a:=100609) (n:=192) (m:=384) (z:=(-53130)) (w:=(-73917)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 5) 100225 960 (-224593) := join (a:=100225) (n:=384) (m:=576) (z:=(-97546)) (w:=(-127047)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 5) 101185 192 (-35619) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 5) 101377 192 (-44184) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 5) 101569 192 (-52860) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 5) 101377 384 (-97044) := join (a:=101377) (n:=192) (m:=192) (z:=(-44184)) (w:=(-52860)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 5) 101185 576 (-132663) := join (a:=101185) (n:=192) (m:=384) (z:=(-35619)) (w:=(-97044)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 5) 101761 192 (-55825) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 5) 101953 192 (-55667) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 5) 102145 192 (-54718) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 5) 101953 384 (-110385) := join (a:=101953) (n:=192) (m:=192) (z:=(-55667)) (w:=(-54718)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 5) 101761 576 (-166210) := join (a:=101761) (n:=192) (m:=384) (z:=(-55825)) (w:=(-110385)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 5) 101185 1152 (-298873) := join (a:=101185) (n:=576) (m:=576) (z:=(-132663)) (w:=(-166210)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 5) 100225 2112 (-523466) := join (a:=100225) (n:=960) (m:=1152) (z:=(-224593)) (w:=(-298873)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 5) 98305 4032 (-1126401) := join (a:=98305) (n:=1920) (m:=2112) (z:=(-602935)) (w:=(-523466)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 5) 102337 192 (-44968) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 5) 102529 192 (-48094) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 5) 102337 384 (-93062) := join (a:=102337) (n:=192) (m:=192) (z:=(-44968)) (w:=(-48094)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 5) 102721 192 (-34033) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 5) 102913 192 (-40138) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 5) 103105 192 (-44986) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 5) 102913 384 (-85124) := join (a:=102913) (n:=192) (m:=192) (z:=(-40138)) (w:=(-44986)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 5) 102721 576 (-119157) := join (a:=102721) (n:=192) (m:=384) (z:=(-34033)) (w:=(-85124)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 5) 102337 960 (-212219) := join (a:=102337) (n:=384) (m:=576) (z:=(-93062)) (w:=(-119157)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 5) 103297 192 (-42326) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 5) 103489 192 (-45154) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 5) 103297 384 (-87480) := join (a:=103297) (n:=192) (m:=192) (z:=(-42326)) (w:=(-45154)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 5) 103681 192 (-35199) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 5) 103873 192 (-29253) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 5) 104065 192 (-30425) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 5) 103873 384 (-59678) := join (a:=103873) (n:=192) (m:=192) (z:=(-29253)) (w:=(-30425)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 5) 103681 576 (-94877) := join (a:=103681) (n:=192) (m:=384) (z:=(-35199)) (w:=(-59678)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 5) 103297 960 (-182357) := join (a:=103297) (n:=384) (m:=576) (z:=(-87480)) (w:=(-94877)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 5) 102337 1920 (-394576) := join (a:=102337) (n:=960) (m:=960) (z:=(-212219)) (w:=(-182357)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 5) 104257 192 (-26254) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 5) 104449 192 (-8632) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 5) 104257 384 (-34886) := join (a:=104257) (n:=192) (m:=192) (z:=(-26254)) (w:=(-8632)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 5) 104641 192 3631 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 5) 104833 192 8212 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 5) 105025 192 2558 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 5) 104833 384 10770 := join (a:=104833) (n:=192) (m:=192) (z:=8212) (w:=2558) s34_35 s35_36
private theorem s33_36 : Sum (candidate 5) 104641 576 14401 := join (a:=104641) (n:=192) (m:=384) (z:=3631) (w:=10770) s33_34 s34_36
private theorem s31_36 : Sum (candidate 5) 104257 960 (-20485) := join (a:=104257) (n:=384) (m:=576) (z:=(-34886)) (w:=14401) s31_33 s33_36
private theorem s36_37 : Sum (candidate 5) 105217 192 3069 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 5) 105409 192 7987 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 5) 105601 192 10631 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 5) 105409 384 18618 := join (a:=105409) (n:=192) (m:=192) (z:=7987) (w:=10631) s37_38 s38_39
private theorem s36_39 : Sum (candidate 5) 105217 576 21687 := join (a:=105217) (n:=192) (m:=384) (z:=3069) (w:=18618) s36_37 s37_39
private theorem s39_40 : Sum (candidate 5) 105793 192 15663 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 5) 105985 192 16302 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 5) 106177 192 20127 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 5) 105985 384 36429 := join (a:=105985) (n:=192) (m:=192) (z:=16302) (w:=20127) s40_41 s41_42
private theorem s39_42 : Sum (candidate 5) 105793 576 52092 := join (a:=105793) (n:=192) (m:=384) (z:=15663) (w:=36429) s39_40 s40_42
private theorem s36_42 : Sum (candidate 5) 105217 1152 73779 := join (a:=105217) (n:=576) (m:=576) (z:=21687) (w:=52092) s36_39 s39_42
private theorem s31_42 : Sum (candidate 5) 104257 2112 53294 := join (a:=104257) (n:=960) (m:=1152) (z:=(-20485)) (w:=73779) s31_36 s36_42
private theorem s21_42 : Sum (candidate 5) 102337 4032 (-341282) := join (a:=102337) (n:=1920) (m:=2112) (z:=(-394576)) (w:=53294) s21_31 s31_42
private theorem s0_42 : Sum (candidate 5) 98305 8064 (-1467683) := join (a:=98305) (n:=4032) (m:=4032) (z:=(-1126401)) (w:=(-341282)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 5) 106369 192 23252 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 5) 106561 192 33092 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 5) 106369 384 56344 := join (a:=106369) (n:=192) (m:=192) (z:=23252) (w:=33092) s42_43 s43_44
private theorem s44_45 : Sum (candidate 5) 106753 192 26355 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 5) 106945 192 24275 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 5) 107137 192 33066 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 5) 106945 384 57341 := join (a:=106945) (n:=192) (m:=192) (z:=24275) (w:=33066) s45_46 s46_47
private theorem s44_47 : Sum (candidate 5) 106753 576 83696 := join (a:=106753) (n:=192) (m:=384) (z:=26355) (w:=57341) s44_45 s45_47
private theorem s42_47 : Sum (candidate 5) 106369 960 140040 := join (a:=106369) (n:=384) (m:=576) (z:=56344) (w:=83696) s42_44 s44_47
private theorem s47_48 : Sum (candidate 5) 107329 192 34761 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 5) 107521 192 39121 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 5) 107329 384 73882 := join (a:=107329) (n:=192) (m:=192) (z:=34761) (w:=39121) s47_48 s48_49
private theorem s49_50 : Sum (candidate 5) 107713 192 58230 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 5) 107905 192 70317 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 5) 108097 192 64561 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 5) 107905 384 134878 := join (a:=107905) (n:=192) (m:=192) (z:=70317) (w:=64561) s50_51 s51_52
private theorem s49_52 : Sum (candidate 5) 107713 576 193108 := join (a:=107713) (n:=192) (m:=384) (z:=58230) (w:=134878) s49_50 s50_52
private theorem s47_52 : Sum (candidate 5) 107329 960 266990 := join (a:=107329) (n:=384) (m:=576) (z:=73882) (w:=193108) s47_49 s49_52
private theorem s42_52 : Sum (candidate 5) 106369 1920 407030 := join (a:=106369) (n:=960) (m:=960) (z:=140040) (w:=266990) s42_47 s47_52
private theorem s52_53 : Sum (candidate 5) 108289 192 66073 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 5) 108481 192 66430 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 5) 108289 384 132503 := join (a:=108289) (n:=192) (m:=192) (z:=66073) (w:=66430) s52_53 s53_54
private theorem s54_55 : Sum (candidate 5) 108673 192 62653 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 5) 108865 192 49162 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 5) 109057 192 52555 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 5) 108865 384 101717 := join (a:=108865) (n:=192) (m:=192) (z:=49162) (w:=52555) s55_56 s56_57
private theorem s54_57 : Sum (candidate 5) 108673 576 164370 := join (a:=108673) (n:=192) (m:=384) (z:=62653) (w:=101717) s54_55 s55_57
private theorem s52_57 : Sum (candidate 5) 108289 960 296873 := join (a:=108289) (n:=384) (m:=576) (z:=132503) (w:=164370) s52_54 s54_57
private theorem s57_58 : Sum (candidate 5) 109249 192 57423 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 5) 109441 192 59885 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 5) 109633 192 75133 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 5) 109441 384 135018 := join (a:=109441) (n:=192) (m:=192) (z:=59885) (w:=75133) s58_59 s59_60
private theorem s57_60 : Sum (candidate 5) 109249 576 192441 := join (a:=109249) (n:=192) (m:=384) (z:=57423) (w:=135018) s57_58 s58_60
private theorem s60_61 : Sum (candidate 5) 109825 192 76158 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 5) 110017 192 68793 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 5) 110209 192 71287 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 5) 110017 384 140080 := join (a:=110017) (n:=192) (m:=192) (z:=68793) (w:=71287) s61_62 s62_63
private theorem s60_63 : Sum (candidate 5) 109825 576 216238 := join (a:=109825) (n:=192) (m:=384) (z:=76158) (w:=140080) s60_61 s61_63
private theorem s57_63 : Sum (candidate 5) 109249 1152 408679 := join (a:=109249) (n:=576) (m:=576) (z:=192441) (w:=216238) s57_60 s60_63
private theorem s52_63 : Sum (candidate 5) 108289 2112 705552 := join (a:=108289) (n:=960) (m:=1152) (z:=296873) (w:=408679) s52_57 s57_63
private theorem s42_63 : Sum (candidate 5) 106369 4032 1112582 := join (a:=106369) (n:=1920) (m:=2112) (z:=407030) (w:=705552) s42_52 s52_63
private theorem s63_64 : Sum (candidate 5) 110401 192 72231 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 5) 110593 192 72361 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 5) 110401 384 144592 := join (a:=110401) (n:=192) (m:=192) (z:=72231) (w:=72361) s63_64 s64_65
private theorem s65_66 : Sum (candidate 5) 110785 192 81135 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 5) 110977 192 80279 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 5) 111169 192 96100 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 5) 110977 384 176379 := join (a:=110977) (n:=192) (m:=192) (z:=80279) (w:=96100) s66_67 s67_68
private theorem s65_68 : Sum (candidate 5) 110785 576 257514 := join (a:=110785) (n:=192) (m:=384) (z:=81135) (w:=176379) s65_66 s66_68
private theorem s63_68 : Sum (candidate 5) 110401 960 402106 := join (a:=110401) (n:=384) (m:=576) (z:=144592) (w:=257514) s63_65 s65_68
private theorem s68_69 : Sum (candidate 5) 111361 192 100965 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 5) 111553 192 98984 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 5) 111745 192 94563 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 5) 111553 384 193547 := join (a:=111553) (n:=192) (m:=192) (z:=98984) (w:=94563) s69_70 s70_71
private theorem s68_71 : Sum (candidate 5) 111361 576 294512 := join (a:=111361) (n:=192) (m:=384) (z:=100965) (w:=193547) s68_69 s69_71
private theorem s71_72 : Sum (candidate 5) 111937 192 89224 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 5) 112129 192 82258 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 5) 112321 192 88860 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 5) 112129 384 171118 := join (a:=112129) (n:=192) (m:=192) (z:=82258) (w:=88860) s72_73 s73_74
private theorem s71_74 : Sum (candidate 5) 111937 576 260342 := join (a:=111937) (n:=192) (m:=384) (z:=89224) (w:=171118) s71_72 s72_74
private theorem s68_74 : Sum (candidate 5) 111361 1152 554854 := join (a:=111361) (n:=576) (m:=576) (z:=294512) (w:=260342) s68_71 s71_74
private theorem s63_74 : Sum (candidate 5) 110401 2112 956960 := join (a:=110401) (n:=960) (m:=1152) (z:=402106) (w:=554854) s63_68 s68_74
private theorem s74_75 : Sum (candidate 5) 112513 192 86260 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 5) 112705 192 89086 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 5) 112513 384 175346 := join (a:=112513) (n:=192) (m:=192) (z:=86260) (w:=89086) s74_75 s75_76
private theorem s76_77 : Sum (candidate 5) 112897 192 84878 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 5) 113089 192 83146 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 5) 113281 192 86769 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 5) 113089 384 169915 := join (a:=113089) (n:=192) (m:=192) (z:=83146) (w:=86769) s77_78 s78_79
private theorem s76_79 : Sum (candidate 5) 112897 576 254793 := join (a:=112897) (n:=192) (m:=384) (z:=84878) (w:=169915) s76_77 s77_79
private theorem s74_79 : Sum (candidate 5) 112513 960 430139 := join (a:=112513) (n:=384) (m:=576) (z:=175346) (w:=254793) s74_76 s76_79
private theorem s79_80 : Sum (candidate 5) 113473 192 78393 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 5) 113665 192 60155 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 5) 113857 192 52995 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 5) 113665 384 113150 := join (a:=113665) (n:=192) (m:=192) (z:=60155) (w:=52995) s80_81 s81_82
private theorem s79_82 : Sum (candidate 5) 113473 576 191543 := join (a:=113473) (n:=192) (m:=384) (z:=78393) (w:=113150) s79_80 s80_82
private theorem s82_83 : Sum (candidate 5) 114049 192 55199 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 5) 114241 192 53103 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 5) 114433 192 66006 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 5) 114241 384 119109 := join (a:=114241) (n:=192) (m:=192) (z:=53103) (w:=66006) s83_84 s84_85
private theorem s82_85 : Sum (candidate 5) 114049 576 174308 := join (a:=114049) (n:=192) (m:=384) (z:=55199) (w:=119109) s82_83 s83_85
private theorem s79_85 : Sum (candidate 5) 113473 1152 365851 := join (a:=113473) (n:=576) (m:=576) (z:=191543) (w:=174308) s79_82 s82_85
private theorem s74_85 : Sum (candidate 5) 112513 2112 795990 := join (a:=112513) (n:=960) (m:=1152) (z:=430139) (w:=365851) s74_79 s79_85
private theorem s63_85 : Sum (candidate 5) 110401 4224 1752950 := join (a:=110401) (n:=2112) (m:=2112) (z:=956960) (w:=795990) s63_74 s74_85
private theorem s42_85 : Sum (candidate 5) 106369 8256 2865532 := join (a:=106369) (n:=4032) (m:=4224) (z:=1112582) (w:=1752950) s42_63 s63_85
private theorem s0_85 : Sum (candidate 5) 98305 16320 1397849 := join (a:=98305) (n:=8064) (m:=8256) (z:=(-1467683)) (w:=2865532) s0_42 s42_85
private theorem s85_86 : Sum (candidate 5) 114625 192 64271 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 5) 114817 192 63216 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 5) 114625 384 127487 := join (a:=114625) (n:=192) (m:=192) (z:=64271) (w:=63216) s85_86 s86_87
private theorem s87_88 : Sum (candidate 5) 115009 192 67771 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 5) 115201 192 59342 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 5) 115393 192 53517 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 5) 115201 384 112859 := join (a:=115201) (n:=192) (m:=192) (z:=59342) (w:=53517) s88_89 s89_90
private theorem s87_90 : Sum (candidate 5) 115009 576 180630 := join (a:=115009) (n:=192) (m:=384) (z:=67771) (w:=112859) s87_88 s88_90
private theorem s85_90 : Sum (candidate 5) 114625 960 308117 := join (a:=114625) (n:=384) (m:=576) (z:=127487) (w:=180630) s85_87 s87_90
private theorem s90_91 : Sum (candidate 5) 115585 192 44635 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 5) 115777 192 40027 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 5) 115585 384 84662 := join (a:=115585) (n:=192) (m:=192) (z:=44635) (w:=40027) s90_91 s91_92
private theorem s92_93 : Sum (candidate 5) 115969 192 31166 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 5) 116161 192 26619 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 5) 116353 192 20280 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 5) 116161 384 46899 := join (a:=116161) (n:=192) (m:=192) (z:=26619) (w:=20280) s93_94 s94_95
private theorem s92_95 : Sum (candidate 5) 115969 576 78065 := join (a:=115969) (n:=192) (m:=384) (z:=31166) (w:=46899) s92_93 s93_95
private theorem s90_95 : Sum (candidate 5) 115585 960 162727 := join (a:=115585) (n:=384) (m:=576) (z:=84662) (w:=78065) s90_92 s92_95
private theorem s85_95 : Sum (candidate 5) 114625 1920 470844 := join (a:=114625) (n:=960) (m:=960) (z:=308117) (w:=162727) s85_90 s90_95
private theorem s95_96 : Sum (candidate 5) 116545 192 24328 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 5) 116737 192 14238 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 5) 116545 384 38566 := join (a:=116545) (n:=192) (m:=192) (z:=24328) (w:=14238) s95_96 s96_97
private theorem s97_98 : Sum (candidate 5) 116929 192 8475 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 5) 117121 192 15014 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 5) 117313 192 14194 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 5) 117121 384 29208 := join (a:=117121) (n:=192) (m:=192) (z:=15014) (w:=14194) s98_99 s99_100
private theorem s97_100 : Sum (candidate 5) 116929 576 37683 := join (a:=116929) (n:=192) (m:=384) (z:=8475) (w:=29208) s97_98 s98_100
private theorem s95_100 : Sum (candidate 5) 116545 960 76249 := join (a:=116545) (n:=384) (m:=576) (z:=38566) (w:=37683) s95_97 s97_100
private theorem s100_101 : Sum (candidate 5) 117505 192 18512 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 5) 117697 192 32028 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 5) 117889 192 36780 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 5) 117697 384 68808 := join (a:=117697) (n:=192) (m:=192) (z:=32028) (w:=36780) s101_102 s102_103
private theorem s100_103 : Sum (candidate 5) 117505 576 87320 := join (a:=117505) (n:=192) (m:=384) (z:=18512) (w:=68808) s100_101 s101_103
private theorem s103_104 : Sum (candidate 5) 118081 192 41453 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 5) 118273 192 40716 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 5) 118465 192 31047 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 5) 118273 384 71763 := join (a:=118273) (n:=192) (m:=192) (z:=40716) (w:=31047) s104_105 s105_106
private theorem s103_106 : Sum (candidate 5) 118081 576 113216 := join (a:=118081) (n:=192) (m:=384) (z:=41453) (w:=71763) s103_104 s104_106
private theorem s100_106 : Sum (candidate 5) 117505 1152 200536 := join (a:=117505) (n:=576) (m:=576) (z:=87320) (w:=113216) s100_103 s103_106
private theorem s95_106 : Sum (candidate 5) 116545 2112 276785 := join (a:=116545) (n:=960) (m:=1152) (z:=76249) (w:=200536) s95_100 s100_106
private theorem s85_106 : Sum (candidate 5) 114625 4032 747629 := join (a:=114625) (n:=1920) (m:=2112) (z:=470844) (w:=276785) s85_95 s95_106
private theorem s106_107 : Sum (candidate 5) 118657 192 30898 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 5) 118849 192 24354 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 5) 118657 384 55252 := join (a:=118657) (n:=192) (m:=192) (z:=30898) (w:=24354) s106_107 s107_108
private theorem s108_109 : Sum (candidate 5) 119041 192 18540 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 5) 119233 192 19835 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 5) 119425 192 27139 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 5) 119233 384 46974 := join (a:=119233) (n:=192) (m:=192) (z:=19835) (w:=27139) s109_110 s110_111
private theorem s108_111 : Sum (candidate 5) 119041 576 65514 := join (a:=119041) (n:=192) (m:=384) (z:=18540) (w:=46974) s108_109 s109_111
private theorem s106_111 : Sum (candidate 5) 118657 960 120766 := join (a:=118657) (n:=384) (m:=576) (z:=55252) (w:=65514) s106_108 s108_111
private theorem s111_112 : Sum (candidate 5) 119617 192 24358 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 5) 119809 192 27031 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 5) 120001 192 35120 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 5) 119809 384 62151 := join (a:=119809) (n:=192) (m:=192) (z:=27031) (w:=35120) s112_113 s113_114
private theorem s111_114 : Sum (candidate 5) 119617 576 86509 := join (a:=119617) (n:=192) (m:=384) (z:=24358) (w:=62151) s111_112 s112_114
private theorem s114_115 : Sum (candidate 5) 120193 192 30647 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 5) 120385 192 28732 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 5) 120577 192 29728 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 5) 120385 384 58460 := join (a:=120385) (n:=192) (m:=192) (z:=28732) (w:=29728) s115_116 s116_117
private theorem s114_117 : Sum (candidate 5) 120193 576 89107 := join (a:=120193) (n:=192) (m:=384) (z:=30647) (w:=58460) s114_115 s115_117
private theorem s111_117 : Sum (candidate 5) 119617 1152 175616 := join (a:=119617) (n:=576) (m:=576) (z:=86509) (w:=89107) s111_114 s114_117
private theorem s106_117 : Sum (candidate 5) 118657 2112 296382 := join (a:=118657) (n:=960) (m:=1152) (z:=120766) (w:=175616) s106_111 s111_117
private theorem s117_118 : Sum (candidate 5) 120769 192 41980 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 5) 120961 192 42122 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 5) 120769 384 84102 := join (a:=120769) (n:=192) (m:=192) (z:=41980) (w:=42122) s117_118 s118_119
private theorem s119_120 : Sum (candidate 5) 121153 192 39053 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 5) 121345 192 37863 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 5) 121537 192 33635 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 5) 121345 384 71498 := join (a:=121345) (n:=192) (m:=192) (z:=37863) (w:=33635) s120_121 s121_122
private theorem s119_122 : Sum (candidate 5) 121153 576 110551 := join (a:=121153) (n:=192) (m:=384) (z:=39053) (w:=71498) s119_120 s120_122
private theorem s117_122 : Sum (candidate 5) 120769 960 194653 := join (a:=120769) (n:=384) (m:=576) (z:=84102) (w:=110551) s117_119 s119_122
private theorem s122_123 : Sum (candidate 5) 121729 192 31379 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 5) 121921 192 19226 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 5) 122113 192 10063 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 5) 121921 384 29289 := join (a:=121921) (n:=192) (m:=192) (z:=19226) (w:=10063) s123_124 s124_125
private theorem s122_125 : Sum (candidate 5) 121729 576 60668 := join (a:=121729) (n:=192) (m:=384) (z:=31379) (w:=29289) s122_123 s123_125
private theorem s125_126 : Sum (candidate 5) 122305 192 15326 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 5) 122497 192 25430 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 5) 122689 192 26307 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 5) 122497 384 51737 := join (a:=122497) (n:=192) (m:=192) (z:=25430) (w:=26307) s126_127 s127_128
private theorem s125_128 : Sum (candidate 5) 122305 576 67063 := join (a:=122305) (n:=192) (m:=384) (z:=15326) (w:=51737) s125_126 s126_128
private theorem s122_128 : Sum (candidate 5) 121729 1152 127731 := join (a:=121729) (n:=576) (m:=576) (z:=60668) (w:=67063) s122_125 s125_128
private theorem s117_128 : Sum (candidate 5) 120769 2112 322384 := join (a:=120769) (n:=960) (m:=1152) (z:=194653) (w:=127731) s117_122 s122_128
private theorem s106_128 : Sum (candidate 5) 118657 4224 618766 := join (a:=118657) (n:=2112) (m:=2112) (z:=296382) (w:=322384) s106_117 s117_128
private theorem s85_128 : Sum (candidate 5) 114625 8256 1366395 := join (a:=114625) (n:=4032) (m:=4224) (z:=747629) (w:=618766) s85_106 s106_128
private theorem s128_129 : Sum (candidate 5) 122881 192 36752 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 5) 123073 192 39326 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 5) 122881 384 76078 := join (a:=122881) (n:=192) (m:=192) (z:=36752) (w:=39326) s128_129 s129_130
private theorem s130_131 : Sum (candidate 5) 123265 192 37027 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 5) 123457 192 34048 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 5) 123649 192 38361 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 5) 123457 384 72409 := join (a:=123457) (n:=192) (m:=192) (z:=34048) (w:=38361) s131_132 s132_133
private theorem s130_133 : Sum (candidate 5) 123265 576 109436 := join (a:=123265) (n:=192) (m:=384) (z:=37027) (w:=72409) s130_131 s131_133
private theorem s128_133 : Sum (candidate 5) 122881 960 185514 := join (a:=122881) (n:=384) (m:=576) (z:=76078) (w:=109436) s128_130 s130_133
private theorem s133_134 : Sum (candidate 5) 123841 192 37613 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 5) 124033 192 36319 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 5) 123841 384 73932 := join (a:=123841) (n:=192) (m:=192) (z:=37613) (w:=36319) s133_134 s134_135
private theorem s135_136 : Sum (candidate 5) 124225 192 22699 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 5) 124417 192 22821 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 5) 124609 192 30765 := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 5) 124417 384 53586 := join (a:=124417) (n:=192) (m:=192) (z:=22821) (w:=30765) s136_137 s137_138
private theorem s135_138 : Sum (candidate 5) 124225 576 76285 := join (a:=124225) (n:=192) (m:=384) (z:=22699) (w:=53586) s135_136 s136_138
private theorem s133_138 : Sum (candidate 5) 123841 960 150217 := join (a:=123841) (n:=384) (m:=576) (z:=73932) (w:=76285) s133_135 s135_138
private theorem s128_138 : Sum (candidate 5) 122881 1920 335731 := join (a:=122881) (n:=960) (m:=960) (z:=185514) (w:=150217) s128_133 s133_138
private theorem s138_139 : Sum (candidate 5) 124801 192 34353 := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 5) 124993 192 29451 := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 5) 124801 384 63804 := join (a:=124801) (n:=192) (m:=192) (z:=34353) (w:=29451) s138_139 s139_140
private theorem s140_141 : Sum (candidate 5) 125185 192 30556 := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 5) 125377 192 35180 := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 5) 125569 192 30936 := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 5) 125377 384 66116 := join (a:=125377) (n:=192) (m:=192) (z:=35180) (w:=30936) s141_142 s142_143
private theorem s140_143 : Sum (candidate 5) 125185 576 96672 := join (a:=125185) (n:=192) (m:=384) (z:=30556) (w:=66116) s140_141 s141_143
private theorem s138_143 : Sum (candidate 5) 124801 960 160476 := join (a:=124801) (n:=384) (m:=576) (z:=63804) (w:=96672) s138_140 s140_143
private theorem s143_144 : Sum (candidate 5) 125761 192 27316 := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 5) 125953 192 17849 := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 5) 126145 192 14077 := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 5) 125953 384 31926 := join (a:=125953) (n:=192) (m:=192) (z:=17849) (w:=14077) s144_145 s145_146
private theorem s143_146 : Sum (candidate 5) 125761 576 59242 := join (a:=125761) (n:=192) (m:=384) (z:=27316) (w:=31926) s143_144 s144_146
private theorem s146_147 : Sum (candidate 5) 126337 192 17734 := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 5) 126529 192 13376 := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 5) 126721 192 3075 := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 5) 126529 384 16451 := join (a:=126529) (n:=192) (m:=192) (z:=13376) (w:=3075) s147_148 s148_149
private theorem s146_149 : Sum (candidate 5) 126337 576 34185 := join (a:=126337) (n:=192) (m:=384) (z:=17734) (w:=16451) s146_147 s147_149
private theorem s143_149 : Sum (candidate 5) 125761 1152 93427 := join (a:=125761) (n:=576) (m:=576) (z:=59242) (w:=34185) s143_146 s146_149
private theorem s138_149 : Sum (candidate 5) 124801 2112 253903 := join (a:=124801) (n:=960) (m:=1152) (z:=160476) (w:=93427) s138_143 s143_149
private theorem s128_149 : Sum (candidate 5) 122881 4032 589634 := join (a:=122881) (n:=1920) (m:=2112) (z:=335731) (w:=253903) s128_138 s138_149
private theorem s149_150 : Sum (candidate 5) 126913 192 (-3772) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 5) 127105 192 1030 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 5) 126913 384 (-2742) := join (a:=126913) (n:=192) (m:=192) (z:=(-3772)) (w:=1030) s149_150 s150_151
private theorem s151_152 : Sum (candidate 5) 127297 192 6580 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 5) 127489 192 (-1626) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 5) 127681 192 (-1006) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 5) 127489 384 (-2632) := join (a:=127489) (n:=192) (m:=192) (z:=(-1626)) (w:=(-1006)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 5) 127297 576 3948 := join (a:=127297) (n:=192) (m:=384) (z:=6580) (w:=(-2632)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 5) 126913 960 1206 := join (a:=126913) (n:=384) (m:=576) (z:=(-2742)) (w:=3948) s149_151 s151_154
private theorem s154_155 : Sum (candidate 5) 127873 192 (-855) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 5) 128065 192 (-10922) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 5) 128257 192 (-9596) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 5) 128065 384 (-20518) := join (a:=128065) (n:=192) (m:=192) (z:=(-10922)) (w:=(-9596)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 5) 127873 576 (-21373) := join (a:=127873) (n:=192) (m:=384) (z:=(-855)) (w:=(-20518)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 5) 128449 192 (-13291) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 5) 128641 192 (-15974) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 5) 128833 192 (-16757) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 5) 128641 384 (-32731) := join (a:=128641) (n:=192) (m:=192) (z:=(-15974)) (w:=(-16757)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 5) 128449 576 (-46022) := join (a:=128449) (n:=192) (m:=384) (z:=(-13291)) (w:=(-32731)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 5) 127873 1152 (-67395) := join (a:=127873) (n:=576) (m:=576) (z:=(-21373)) (w:=(-46022)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 5) 126913 2112 (-66189) := join (a:=126913) (n:=960) (m:=1152) (z:=1206) (w:=(-67395)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 5) 129025 192 (-21867) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 5) 129217 192 (-23794) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 5) 129025 384 (-45661) := join (a:=129025) (n:=192) (m:=192) (z:=(-21867)) (w:=(-23794)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 5) 129409 192 (-24221) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 5) 129601 192 (-26147) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 5) 129793 192 (-31470) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 5) 129601 384 (-57617) := join (a:=129601) (n:=192) (m:=192) (z:=(-26147)) (w:=(-31470)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 5) 129409 576 (-81838) := join (a:=129409) (n:=192) (m:=384) (z:=(-24221)) (w:=(-57617)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 5) 129025 960 (-127499) := join (a:=129025) (n:=384) (m:=576) (z:=(-45661)) (w:=(-81838)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 5) 129985 192 (-35555) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 5) 130177 192 (-32216) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 5) 130369 192 (-33099) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 5) 130177 384 (-65315) := join (a:=130177) (n:=192) (m:=192) (z:=(-32216)) (w:=(-33099)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 5) 129985 576 (-100870) := join (a:=129985) (n:=192) (m:=384) (z:=(-35555)) (w:=(-65315)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 5) 130561 192 (-41282) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 5) 130753 192 (-45985) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 5) 130945 128 (-33456) := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 5) 130753 320 (-79441) := join (a:=130753) (n:=192) (m:=128) (z:=(-45985)) (w:=(-33456)) s169_170 s170_171
private theorem s168_171 : Sum (candidate 5) 130561 512 (-120723) := join (a:=130561) (n:=192) (m:=320) (z:=(-41282)) (w:=(-79441)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 5) 129985 1088 (-221593) := join (a:=129985) (n:=576) (m:=512) (z:=(-100870)) (w:=(-120723)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 5) 129025 2048 (-349092) := join (a:=129025) (n:=960) (m:=1088) (z:=(-127499)) (w:=(-221593)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 5) 126913 4160 (-415281) := join (a:=126913) (n:=2112) (m:=2048) (z:=(-66189)) (w:=(-349092)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 5) 122881 8192 174353 := join (a:=122881) (n:=4032) (m:=4160) (z:=589634) (w:=(-415281)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 5) 114625 16448 1540748 := join (a:=114625) (n:=8256) (m:=8192) (z:=1366395) (w:=174353) s85_128 s128_171
private theorem s0_171 : Sum (candidate 5) 98305 32768 2938597 := join (a:=98305) (n:=16320) (m:=16448) (z:=1397849) (w:=1540748) s0_85 s85_171
public theorem bound : Sum (candidate 5) 98305 32768 2938597 := s0_171
end ButheNumeric.Rect.RectHead5Part03
