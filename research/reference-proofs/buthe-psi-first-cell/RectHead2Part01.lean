module
public import RectOps
namespace ButheNumeric.Rect.RectHead2Part01
private theorem s0_1 : Sum (candidate 2) 32769 192 115225 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 2) 32961 192 115427 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 2) 32769 384 230652 := join (a:=32769) (n:=192) (m:=192) (z:=115225) (w:=115427) s0_1 s1_2
private theorem s2_3 : Sum (candidate 2) 33153 192 103479 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 2) 33345 192 119723 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 2) 33537 192 95759 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 2) 33345 384 215482 := join (a:=33345) (n:=192) (m:=192) (z:=119723) (w:=95759) s3_4 s4_5
private theorem s2_5 : Sum (candidate 2) 33153 576 318961 := join (a:=33153) (n:=192) (m:=384) (z:=103479) (w:=215482) s2_3 s3_5
private theorem s0_5 : Sum (candidate 2) 32769 960 549613 := join (a:=32769) (n:=384) (m:=576) (z:=230652) (w:=318961) s0_2 s2_5
private theorem s5_6 : Sum (candidate 2) 33729 192 103578 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 2) 33921 192 106739 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 2) 33729 384 210317 := join (a:=33729) (n:=192) (m:=192) (z:=103578) (w:=106739) s5_6 s6_7
private theorem s7_8 : Sum (candidate 2) 34113 192 74415 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 2) 34305 192 75828 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 2) 34497 192 44992 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 2) 34305 384 120820 := join (a:=34305) (n:=192) (m:=192) (z:=75828) (w:=44992) s8_9 s9_10
private theorem s7_10 : Sum (candidate 2) 34113 576 195235 := join (a:=34113) (n:=192) (m:=384) (z:=74415) (w:=120820) s7_8 s8_10
private theorem s5_10 : Sum (candidate 2) 33729 960 405552 := join (a:=33729) (n:=384) (m:=576) (z:=210317) (w:=195235) s5_7 s7_10
private theorem s0_10 : Sum (candidate 2) 32769 1920 955165 := join (a:=32769) (n:=960) (m:=960) (z:=549613) (w:=405552) s0_5 s5_10
private theorem s10_11 : Sum (candidate 2) 34689 192 61111 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 2) 34881 192 116154 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 2) 34689 384 177265 := join (a:=34689) (n:=192) (m:=192) (z:=61111) (w:=116154) s10_11 s11_12
private theorem s12_13 : Sum (candidate 2) 35073 192 177468 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 2) 35265 192 120933 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 2) 35457 192 91873 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 2) 35265 384 212806 := join (a:=35265) (n:=192) (m:=192) (z:=120933) (w:=91873) s13_14 s14_15
private theorem s12_15 : Sum (candidate 2) 35073 576 390274 := join (a:=35073) (n:=192) (m:=384) (z:=177468) (w:=212806) s12_13 s13_15
private theorem s10_15 : Sum (candidate 2) 34689 960 567539 := join (a:=34689) (n:=384) (m:=576) (z:=177265) (w:=390274) s10_12 s12_15
private theorem s15_16 : Sum (candidate 2) 35649 192 17373 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 2) 35841 192 (-2534) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 2) 36033 192 (-10270) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 2) 35841 384 (-12804) := join (a:=35841) (n:=192) (m:=192) (z:=(-2534)) (w:=(-10270)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 2) 35649 576 4569 := join (a:=35649) (n:=192) (m:=384) (z:=17373) (w:=(-12804)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 2) 36225 192 7990 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 2) 36417 192 (-30579) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 2) 36609 192 (-19614) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 2) 36417 384 (-50193) := join (a:=36417) (n:=192) (m:=192) (z:=(-30579)) (w:=(-19614)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 2) 36225 576 (-42203) := join (a:=36225) (n:=192) (m:=384) (z:=7990) (w:=(-50193)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 2) 35649 1152 (-37634) := join (a:=35649) (n:=576) (m:=576) (z:=4569) (w:=(-42203)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 2) 34689 2112 529905 := join (a:=34689) (n:=960) (m:=1152) (z:=567539) (w:=(-37634)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 2) 32769 4032 1485070 := join (a:=32769) (n:=1920) (m:=2112) (z:=955165) (w:=529905) s0_10 s10_21
private theorem s21_22 : Sum (candidate 2) 36801 192 51249 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 2) 36993 192 9833 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 2) 36801 384 61082 := join (a:=36801) (n:=192) (m:=192) (z:=51249) (w:=9833) s21_22 s22_23
private theorem s23_24 : Sum (candidate 2) 37185 192 (-40852) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 2) 37377 192 (-61029) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 2) 37569 192 (-71826) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 2) 37377 384 (-132855) := join (a:=37377) (n:=192) (m:=192) (z:=(-61029)) (w:=(-71826)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 2) 37185 576 (-173707) := join (a:=37185) (n:=192) (m:=384) (z:=(-40852)) (w:=(-132855)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 2) 36801 960 (-112625) := join (a:=36801) (n:=384) (m:=576) (z:=61082) (w:=(-173707)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 2) 37761 192 (-107292) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 2) 37953 192 (-119556) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 2) 37761 384 (-226848) := join (a:=37761) (n:=192) (m:=192) (z:=(-107292)) (w:=(-119556)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 2) 38145 192 (-156505) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 2) 38337 192 (-184216) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 2) 38529 192 (-226183) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 2) 38337 384 (-410399) := join (a:=38337) (n:=192) (m:=192) (z:=(-184216)) (w:=(-226183)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 2) 38145 576 (-566904) := join (a:=38145) (n:=192) (m:=384) (z:=(-156505)) (w:=(-410399)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 2) 37761 960 (-793752) := join (a:=37761) (n:=384) (m:=576) (z:=(-226848)) (w:=(-566904)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 2) 36801 1920 (-906377) := join (a:=36801) (n:=960) (m:=960) (z:=(-112625)) (w:=(-793752)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 2) 38721 192 (-250416) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 2) 38913 192 (-215084) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 2) 38721 384 (-465500) := join (a:=38721) (n:=192) (m:=192) (z:=(-250416)) (w:=(-215084)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 2) 39105 192 (-208561) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 2) 39297 192 (-146897) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 2) 39489 192 (-121958) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 2) 39297 384 (-268855) := join (a:=39297) (n:=192) (m:=192) (z:=(-146897)) (w:=(-121958)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 2) 39105 576 (-477416) := join (a:=39105) (n:=192) (m:=384) (z:=(-208561)) (w:=(-268855)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 2) 38721 960 (-942916) := join (a:=38721) (n:=384) (m:=576) (z:=(-465500)) (w:=(-477416)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 2) 39681 192 (-150662) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 2) 39873 192 (-182526) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 2) 40065 192 (-202189) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 2) 39873 384 (-384715) := join (a:=39873) (n:=192) (m:=192) (z:=(-182526)) (w:=(-202189)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 2) 39681 576 (-535377) := join (a:=39681) (n:=192) (m:=384) (z:=(-150662)) (w:=(-384715)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 2) 40257 192 (-191596) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 2) 40449 192 (-122483) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 2) 40641 192 (-91640) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 2) 40449 384 (-214123) := join (a:=40449) (n:=192) (m:=192) (z:=(-122483)) (w:=(-91640)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 2) 40257 576 (-405719) := join (a:=40257) (n:=192) (m:=384) (z:=(-191596)) (w:=(-214123)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 2) 39681 1152 (-941096) := join (a:=39681) (n:=576) (m:=576) (z:=(-535377)) (w:=(-405719)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 2) 38721 2112 (-1884012) := join (a:=38721) (n:=960) (m:=1152) (z:=(-942916)) (w:=(-941096)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 2) 36801 4032 (-2790389) := join (a:=36801) (n:=1920) (m:=2112) (z:=(-906377)) (w:=(-1884012)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 2) 32769 8064 (-1305319) := join (a:=32769) (n:=4032) (m:=4032) (z:=1485070) (w:=(-2790389)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 2) 40833 192 (-122636) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 2) 41025 192 (-113989) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 2) 40833 384 (-236625) := join (a:=40833) (n:=192) (m:=192) (z:=(-122636)) (w:=(-113989)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 2) 41217 192 (-112767) := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 2) 41409 192 (-96896) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 2) 41601 192 (-119092) := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 2) 41409 384 (-215988) := join (a:=41409) (n:=192) (m:=192) (z:=(-96896)) (w:=(-119092)) s45_46 s46_47
private theorem s44_47 : Sum (candidate 2) 41217 576 (-328755) := join (a:=41217) (n:=192) (m:=384) (z:=(-112767)) (w:=(-215988)) s44_45 s45_47
private theorem s42_47 : Sum (candidate 2) 40833 960 (-565380) := join (a:=40833) (n:=384) (m:=576) (z:=(-236625)) (w:=(-328755)) s42_44 s44_47
private theorem s47_48 : Sum (candidate 2) 41793 192 (-89229) := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 2) 41985 192 (-64019) := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 2) 41793 384 (-153248) := join (a:=41793) (n:=192) (m:=192) (z:=(-89229)) (w:=(-64019)) s47_48 s48_49
private theorem s49_50 : Sum (candidate 2) 42177 192 (-89125) := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 2) 42369 192 (-118562) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 2) 42561 192 (-123183) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 2) 42369 384 (-241745) := join (a:=42369) (n:=192) (m:=192) (z:=(-118562)) (w:=(-123183)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 2) 42177 576 (-330870) := join (a:=42177) (n:=192) (m:=384) (z:=(-89125)) (w:=(-241745)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 2) 41793 960 (-484118) := join (a:=41793) (n:=384) (m:=576) (z:=(-153248)) (w:=(-330870)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 2) 40833 1920 (-1049498) := join (a:=40833) (n:=960) (m:=960) (z:=(-565380)) (w:=(-484118)) s42_47 s47_52
private theorem s52_53 : Sum (candidate 2) 42753 192 (-117307) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 2) 42945 192 (-108549) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 2) 42753 384 (-225856) := join (a:=42753) (n:=192) (m:=192) (z:=(-117307)) (w:=(-108549)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 2) 43137 192 (-69934) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 2) 43329 192 (-20565) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 2) 43521 192 9920 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 2) 43329 384 (-10645) := join (a:=43329) (n:=192) (m:=192) (z:=(-20565)) (w:=9920) s55_56 s56_57
private theorem s54_57 : Sum (candidate 2) 43137 576 (-80579) := join (a:=43137) (n:=192) (m:=384) (z:=(-69934)) (w:=(-10645)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 2) 42753 960 (-306435) := join (a:=42753) (n:=384) (m:=576) (z:=(-225856)) (w:=(-80579)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 2) 43713 192 1013 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 2) 43905 192 (-34352) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 2) 44097 192 (-34507) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 2) 43905 384 (-68859) := join (a:=43905) (n:=192) (m:=192) (z:=(-34352)) (w:=(-34507)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 2) 43713 576 (-67846) := join (a:=43713) (n:=192) (m:=384) (z:=1013) (w:=(-68859)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 2) 44289 192 (-9491) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 2) 44481 192 (-4778) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 2) 44673 192 (-24079) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 2) 44481 384 (-28857) := join (a:=44481) (n:=192) (m:=192) (z:=(-4778)) (w:=(-24079)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 2) 44289 576 (-38348) := join (a:=44289) (n:=192) (m:=384) (z:=(-9491)) (w:=(-28857)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 2) 43713 1152 (-106194) := join (a:=43713) (n:=576) (m:=576) (z:=(-67846)) (w:=(-38348)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 2) 42753 2112 (-412629) := join (a:=42753) (n:=960) (m:=1152) (z:=(-306435)) (w:=(-106194)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 2) 40833 4032 (-1462127) := join (a:=40833) (n:=1920) (m:=2112) (z:=(-1049498)) (w:=(-412629)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 2) 44865 192 (-20439) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 2) 45057 192 16539 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 2) 44865 384 (-3900) := join (a:=44865) (n:=192) (m:=192) (z:=(-20439)) (w:=16539) s63_64 s64_65
private theorem s65_66 : Sum (candidate 2) 45249 192 41783 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 2) 45441 192 35869 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 2) 45633 192 58462 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 2) 45441 384 94331 := join (a:=45441) (n:=192) (m:=192) (z:=35869) (w:=58462) s66_67 s67_68
private theorem s65_68 : Sum (candidate 2) 45249 576 136114 := join (a:=45249) (n:=192) (m:=384) (z:=41783) (w:=94331) s65_66 s66_68
private theorem s63_68 : Sum (candidate 2) 44865 960 132214 := join (a:=44865) (n:=384) (m:=576) (z:=(-3900)) (w:=136114) s63_65 s65_68
private theorem s68_69 : Sum (candidate 2) 45825 192 85330 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 2) 46017 192 89796 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 2) 46209 192 86710 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 2) 46017 384 176506 := join (a:=46017) (n:=192) (m:=192) (z:=89796) (w:=86710) s69_70 s70_71
private theorem s68_71 : Sum (candidate 2) 45825 576 261836 := join (a:=45825) (n:=192) (m:=384) (z:=85330) (w:=176506) s68_69 s69_71
private theorem s71_72 : Sum (candidate 2) 46401 192 75405 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 2) 46593 192 69565 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 2) 46785 192 96126 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 2) 46593 384 165691 := join (a:=46593) (n:=192) (m:=192) (z:=69565) (w:=96126) s72_73 s73_74
private theorem s71_74 : Sum (candidate 2) 46401 576 241096 := join (a:=46401) (n:=192) (m:=384) (z:=75405) (w:=165691) s71_72 s72_74
private theorem s68_74 : Sum (candidate 2) 45825 1152 502932 := join (a:=45825) (n:=576) (m:=576) (z:=261836) (w:=241096) s68_71 s71_74
private theorem s63_74 : Sum (candidate 2) 44865 2112 635146 := join (a:=44865) (n:=960) (m:=1152) (z:=132214) (w:=502932) s63_68 s68_74
private theorem s74_75 : Sum (candidate 2) 46977 192 136767 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 2) 47169 192 134662 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 2) 46977 384 271429 := join (a:=46977) (n:=192) (m:=192) (z:=136767) (w:=134662) s74_75 s75_76
private theorem s76_77 : Sum (candidate 2) 47361 192 153225 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 2) 47553 192 166135 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 2) 47745 192 179787 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 2) 47553 384 345922 := join (a:=47553) (n:=192) (m:=192) (z:=166135) (w:=179787) s77_78 s78_79
private theorem s76_79 : Sum (candidate 2) 47361 576 499147 := join (a:=47361) (n:=192) (m:=384) (z:=153225) (w:=345922) s76_77 s77_79
private theorem s74_79 : Sum (candidate 2) 46977 960 770576 := join (a:=46977) (n:=384) (m:=576) (z:=271429) (w:=499147) s74_76 s76_79
private theorem s79_80 : Sum (candidate 2) 47937 192 197044 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 2) 48129 192 209274 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 2) 48321 192 209918 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 2) 48129 384 419192 := join (a:=48129) (n:=192) (m:=192) (z:=209274) (w:=209918) s80_81 s81_82
private theorem s79_82 : Sum (candidate 2) 47937 576 616236 := join (a:=47937) (n:=192) (m:=384) (z:=197044) (w:=419192) s79_80 s80_82
private theorem s82_83 : Sum (candidate 2) 48513 192 199711 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 2) 48705 192 204724 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 2) 48897 192 215977 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 2) 48705 384 420701 := join (a:=48705) (n:=192) (m:=192) (z:=204724) (w:=215977) s83_84 s84_85
private theorem s82_85 : Sum (candidate 2) 48513 576 620412 := join (a:=48513) (n:=192) (m:=384) (z:=199711) (w:=420701) s82_83 s83_85
private theorem s79_85 : Sum (candidate 2) 47937 1152 1236648 := join (a:=47937) (n:=576) (m:=576) (z:=616236) (w:=620412) s79_82 s82_85
private theorem s74_85 : Sum (candidate 2) 46977 2112 2007224 := join (a:=46977) (n:=960) (m:=1152) (z:=770576) (w:=1236648) s74_79 s79_85
private theorem s63_85 : Sum (candidate 2) 44865 4224 2642370 := join (a:=44865) (n:=2112) (m:=2112) (z:=635146) (w:=2007224) s63_74 s74_85
private theorem s42_85 : Sum (candidate 2) 40833 8256 1180243 := join (a:=40833) (n:=4032) (m:=4224) (z:=(-1462127)) (w:=2642370) s42_63 s63_85
private theorem s0_85 : Sum (candidate 2) 32769 16320 (-125076) := join (a:=32769) (n:=8064) (m:=8256) (z:=(-1305319)) (w:=1180243) s0_42 s42_85
private theorem s85_86 : Sum (candidate 2) 49089 192 189597 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 2) 49281 192 171674 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 2) 49089 384 361271 := join (a:=49089) (n:=192) (m:=192) (z:=189597) (w:=171674) s85_86 s86_87
private theorem s87_88 : Sum (candidate 2) 49473 192 162630 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 2) 49665 192 190930 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 2) 49857 192 204565 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 2) 49665 384 395495 := join (a:=49665) (n:=192) (m:=192) (z:=190930) (w:=204565) s88_89 s89_90
private theorem s87_90 : Sum (candidate 2) 49473 576 558125 := join (a:=49473) (n:=192) (m:=384) (z:=162630) (w:=395495) s87_88 s88_90
private theorem s85_90 : Sum (candidate 2) 49089 960 919396 := join (a:=49089) (n:=384) (m:=576) (z:=361271) (w:=558125) s85_87 s87_90
private theorem s90_91 : Sum (candidate 2) 50049 192 168864 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 2) 50241 192 156588 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 2) 50049 384 325452 := join (a:=50049) (n:=192) (m:=192) (z:=168864) (w:=156588) s90_91 s91_92
private theorem s92_93 : Sum (candidate 2) 50433 192 142271 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 2) 50625 192 133377 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 2) 50817 192 113426 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 2) 50625 384 246803 := join (a:=50625) (n:=192) (m:=192) (z:=133377) (w:=113426) s93_94 s94_95
private theorem s92_95 : Sum (candidate 2) 50433 576 389074 := join (a:=50433) (n:=192) (m:=384) (z:=142271) (w:=246803) s92_93 s93_95
private theorem s90_95 : Sum (candidate 2) 50049 960 714526 := join (a:=50049) (n:=384) (m:=576) (z:=325452) (w:=389074) s90_92 s92_95
private theorem s85_95 : Sum (candidate 2) 49089 1920 1633922 := join (a:=49089) (n:=960) (m:=960) (z:=919396) (w:=714526) s85_90 s90_95
private theorem s95_96 : Sum (candidate 2) 51009 192 91854 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 2) 51201 192 53814 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 2) 51009 384 145668 := join (a:=51009) (n:=192) (m:=192) (z:=91854) (w:=53814) s95_96 s96_97
private theorem s97_98 : Sum (candidate 2) 51393 192 50425 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 2) 51585 192 42663 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 2) 51777 192 36266 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 2) 51585 384 78929 := join (a:=51585) (n:=192) (m:=192) (z:=42663) (w:=36266) s98_99 s99_100
private theorem s97_100 : Sum (candidate 2) 51393 576 129354 := join (a:=51393) (n:=192) (m:=384) (z:=50425) (w:=78929) s97_98 s98_100
private theorem s95_100 : Sum (candidate 2) 51009 960 275022 := join (a:=51009) (n:=384) (m:=576) (z:=145668) (w:=129354) s95_97 s97_100
private theorem s100_101 : Sum (candidate 2) 51969 192 15511 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 2) 52161 192 8314 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 2) 52353 192 10926 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 2) 52161 384 19240 := join (a:=52161) (n:=192) (m:=192) (z:=8314) (w:=10926) s101_102 s102_103
private theorem s100_103 : Sum (candidate 2) 51969 576 34751 := join (a:=51969) (n:=192) (m:=384) (z:=15511) (w:=19240) s100_101 s101_103
private theorem s103_104 : Sum (candidate 2) 52545 192 6421 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 2) 52737 192 (-3903) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 2) 52929 192 (-11907) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 2) 52737 384 (-15810) := join (a:=52737) (n:=192) (m:=192) (z:=(-3903)) (w:=(-11907)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 2) 52545 576 (-9389) := join (a:=52545) (n:=192) (m:=384) (z:=6421) (w:=(-15810)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 2) 51969 1152 25362 := join (a:=51969) (n:=576) (m:=576) (z:=34751) (w:=(-9389)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 2) 51009 2112 300384 := join (a:=51009) (n:=960) (m:=1152) (z:=275022) (w:=25362) s95_100 s100_106
private theorem s85_106 : Sum (candidate 2) 49089 4032 1934306 := join (a:=49089) (n:=1920) (m:=2112) (z:=1633922) (w:=300384) s85_95 s95_106
private theorem s106_107 : Sum (candidate 2) 53121 192 (-36385) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 2) 53313 192 (-68207) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 2) 53121 384 (-104592) := join (a:=53121) (n:=192) (m:=192) (z:=(-36385)) (w:=(-68207)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 2) 53505 192 (-83162) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 2) 53697 192 (-59150) := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 2) 53889 192 (-68647) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 2) 53697 384 (-127797) := join (a:=53697) (n:=192) (m:=192) (z:=(-59150)) (w:=(-68647)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 2) 53505 576 (-210959) := join (a:=53505) (n:=192) (m:=384) (z:=(-83162)) (w:=(-127797)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 2) 53121 960 (-315551) := join (a:=53121) (n:=384) (m:=576) (z:=(-104592)) (w:=(-210959)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 2) 54081 192 (-76078) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 2) 54273 192 (-67606) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 2) 54465 192 (-58200) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 2) 54273 384 (-125806) := join (a:=54273) (n:=192) (m:=192) (z:=(-67606)) (w:=(-58200)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 2) 54081 576 (-201884) := join (a:=54081) (n:=192) (m:=384) (z:=(-76078)) (w:=(-125806)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 2) 54657 192 (-63595) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 2) 54849 192 (-74590) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 2) 55041 192 (-56496) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 2) 54849 384 (-131086) := join (a:=54849) (n:=192) (m:=192) (z:=(-74590)) (w:=(-56496)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 2) 54657 576 (-194681) := join (a:=54657) (n:=192) (m:=384) (z:=(-63595)) (w:=(-131086)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 2) 54081 1152 (-396565) := join (a:=54081) (n:=576) (m:=576) (z:=(-201884)) (w:=(-194681)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 2) 53121 2112 (-712116) := join (a:=53121) (n:=960) (m:=1152) (z:=(-315551)) (w:=(-396565)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 2) 55233 192 (-47380) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 2) 55425 192 (-61257) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 2) 55233 384 (-108637) := join (a:=55233) (n:=192) (m:=192) (z:=(-47380)) (w:=(-61257)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 2) 55617 192 (-83512) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 2) 55809 192 (-101316) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 2) 56001 192 (-82243) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 2) 55809 384 (-183559) := join (a:=55809) (n:=192) (m:=192) (z:=(-101316)) (w:=(-82243)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 2) 55617 576 (-267071) := join (a:=55617) (n:=192) (m:=384) (z:=(-83512)) (w:=(-183559)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 2) 55233 960 (-375708) := join (a:=55233) (n:=384) (m:=576) (z:=(-108637)) (w:=(-267071)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 2) 56193 192 (-89661) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 2) 56385 192 (-114571) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 2) 56577 192 (-145868) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 2) 56385 384 (-260439) := join (a:=56385) (n:=192) (m:=192) (z:=(-114571)) (w:=(-145868)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 2) 56193 576 (-350100) := join (a:=56193) (n:=192) (m:=384) (z:=(-89661)) (w:=(-260439)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 2) 56769 192 (-158116) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 2) 56961 192 (-129773) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 2) 57153 192 (-144204) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 2) 56961 384 (-273977) := join (a:=56961) (n:=192) (m:=192) (z:=(-129773)) (w:=(-144204)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 2) 56769 576 (-432093) := join (a:=56769) (n:=192) (m:=384) (z:=(-158116)) (w:=(-273977)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 2) 56193 1152 (-782193) := join (a:=56193) (n:=576) (m:=576) (z:=(-350100)) (w:=(-432093)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 2) 55233 2112 (-1157901) := join (a:=55233) (n:=960) (m:=1152) (z:=(-375708)) (w:=(-782193)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 2) 53121 4224 (-1870017) := join (a:=53121) (n:=2112) (m:=2112) (z:=(-712116)) (w:=(-1157901)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 2) 49089 8256 64289 := join (a:=49089) (n:=4032) (m:=4224) (z:=1934306) (w:=(-1870017)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 2) 57345 192 (-129375) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 2) 57537 192 (-100487) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 2) 57345 384 (-229862) := join (a:=57345) (n:=192) (m:=192) (z:=(-129375)) (w:=(-100487)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 2) 57729 192 (-76665) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 2) 57921 192 (-39258) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 2) 58113 192 (-18665) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 2) 57921 384 (-57923) := join (a:=57921) (n:=192) (m:=192) (z:=(-39258)) (w:=(-18665)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 2) 57729 576 (-134588) := join (a:=57729) (n:=192) (m:=384) (z:=(-76665)) (w:=(-57923)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 2) 57345 960 (-364450) := join (a:=57345) (n:=384) (m:=576) (z:=(-229862)) (w:=(-134588)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 2) 58305 192 12286 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 2) 58497 192 41164 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 2) 58305 384 53450 := join (a:=58305) (n:=192) (m:=192) (z:=12286) (w:=41164) s133_134 s134_135
private theorem s135_136 : Sum (candidate 2) 58689 192 46045 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 2) 58881 192 30130 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 2) 59073 192 30054 := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 2) 58881 384 60184 := join (a:=58881) (n:=192) (m:=192) (z:=30130) (w:=30054) s136_137 s137_138
private theorem s135_138 : Sum (candidate 2) 58689 576 106229 := join (a:=58689) (n:=192) (m:=384) (z:=46045) (w:=60184) s135_136 s136_138
private theorem s133_138 : Sum (candidate 2) 58305 960 159679 := join (a:=58305) (n:=384) (m:=576) (z:=53450) (w:=106229) s133_135 s135_138
private theorem s128_138 : Sum (candidate 2) 57345 1920 (-204771) := join (a:=57345) (n:=960) (m:=960) (z:=(-364450)) (w:=159679) s128_133 s133_138
private theorem s138_139 : Sum (candidate 2) 59265 192 19801 := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 2) 59457 192 (-8768) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 2) 59265 384 11033 := join (a:=59265) (n:=192) (m:=192) (z:=19801) (w:=(-8768)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 2) 59649 192 (-4256) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 2) 59841 192 (-6411) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 2) 60033 192 (-2546) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 2) 59841 384 (-8957) := join (a:=59841) (n:=192) (m:=192) (z:=(-6411)) (w:=(-2546)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 2) 59649 576 (-13213) := join (a:=59649) (n:=192) (m:=384) (z:=(-4256)) (w:=(-8957)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 2) 59265 960 (-2180) := join (a:=59265) (n:=384) (m:=576) (z:=11033) (w:=(-13213)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 2) 60225 192 (-10840) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 2) 60417 192 (-24671) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 2) 60609 192 (-17325) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 2) 60417 384 (-41996) := join (a:=60417) (n:=192) (m:=192) (z:=(-24671)) (w:=(-17325)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 2) 60225 576 (-52836) := join (a:=60225) (n:=192) (m:=384) (z:=(-10840)) (w:=(-41996)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 2) 60801 192 11660 := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 2) 60993 192 49736 := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 2) 61185 192 55502 := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 2) 60993 384 105238 := join (a:=60993) (n:=192) (m:=192) (z:=49736) (w:=55502) s147_148 s148_149
private theorem s146_149 : Sum (candidate 2) 60801 576 116898 := join (a:=60801) (n:=192) (m:=384) (z:=11660) (w:=105238) s146_147 s147_149
private theorem s143_149 : Sum (candidate 2) 60225 1152 64062 := join (a:=60225) (n:=576) (m:=576) (z:=(-52836)) (w:=116898) s143_146 s146_149
private theorem s138_149 : Sum (candidate 2) 59265 2112 61882 := join (a:=59265) (n:=960) (m:=1152) (z:=(-2180)) (w:=64062) s138_143 s143_149
private theorem s128_149 : Sum (candidate 2) 57345 4032 (-142889) := join (a:=57345) (n:=1920) (m:=2112) (z:=(-204771)) (w:=61882) s128_138 s138_149
private theorem s149_150 : Sum (candidate 2) 61377 192 32205 := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 2) 61569 192 21478 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 2) 61377 384 53683 := join (a:=61377) (n:=192) (m:=192) (z:=32205) (w:=21478) s149_150 s150_151
private theorem s151_152 : Sum (candidate 2) 61761 192 (-4591) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 2) 61953 192 (-30843) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 2) 62145 192 (-25837) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 2) 61953 384 (-56680) := join (a:=61953) (n:=192) (m:=192) (z:=(-30843)) (w:=(-25837)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 2) 61761 576 (-61271) := join (a:=61761) (n:=192) (m:=384) (z:=(-4591)) (w:=(-56680)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 2) 61377 960 (-7588) := join (a:=61377) (n:=384) (m:=576) (z:=53683) (w:=(-61271)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 2) 62337 192 (-38541) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 2) 62529 192 (-31017) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 2) 62721 192 (-33222) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 2) 62529 384 (-64239) := join (a:=62529) (n:=192) (m:=192) (z:=(-31017)) (w:=(-33222)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 2) 62337 576 (-102780) := join (a:=62337) (n:=192) (m:=384) (z:=(-38541)) (w:=(-64239)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 2) 62913 192 (-40136) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 2) 63105 192 (-36886) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 2) 63297 192 (-36689) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 2) 63105 384 (-73575) := join (a:=63105) (n:=192) (m:=192) (z:=(-36886)) (w:=(-36689)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 2) 62913 576 (-113711) := join (a:=62913) (n:=192) (m:=384) (z:=(-40136)) (w:=(-73575)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 2) 62337 1152 (-216491) := join (a:=62337) (n:=576) (m:=576) (z:=(-102780)) (w:=(-113711)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 2) 61377 2112 (-224079) := join (a:=61377) (n:=960) (m:=1152) (z:=(-7588)) (w:=(-216491)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 2) 63489 192 (-26689) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 2) 63681 192 (-11227) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 2) 63489 384 (-37916) := join (a:=63489) (n:=192) (m:=192) (z:=(-26689)) (w:=(-11227)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 2) 63873 192 (-3559) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 2) 64065 192 14307 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 2) 64257 192 (-10049) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 2) 64065 384 4258 := join (a:=64065) (n:=192) (m:=192) (z:=14307) (w:=(-10049)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 2) 63873 576 699 := join (a:=63873) (n:=192) (m:=384) (z:=(-3559)) (w:=4258) s162_163 s163_165
private theorem s160_165 : Sum (candidate 2) 63489 960 (-37217) := join (a:=63489) (n:=384) (m:=576) (z:=(-37916)) (w:=699) s160_162 s162_165
private theorem s165_166 : Sum (candidate 2) 64449 192 (-27200) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 2) 64641 192 (-54898) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 2) 64833 192 (-49969) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 2) 64641 384 (-104867) := join (a:=64641) (n:=192) (m:=192) (z:=(-54898)) (w:=(-49969)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 2) 64449 576 (-132067) := join (a:=64449) (n:=192) (m:=384) (z:=(-27200)) (w:=(-104867)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 2) 65025 192 (-45853) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 2) 65217 192 (-40377) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 2) 65409 128 (-39460) := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 2) 65217 320 (-79837) := join (a:=65217) (n:=192) (m:=128) (z:=(-40377)) (w:=(-39460)) s169_170 s170_171
private theorem s168_171 : Sum (candidate 2) 65025 512 (-125690) := join (a:=65025) (n:=192) (m:=320) (z:=(-45853)) (w:=(-79837)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 2) 64449 1088 (-257757) := join (a:=64449) (n:=576) (m:=512) (z:=(-132067)) (w:=(-125690)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 2) 63489 2048 (-294974) := join (a:=63489) (n:=960) (m:=1088) (z:=(-37217)) (w:=(-257757)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 2) 61377 4160 (-519053) := join (a:=61377) (n:=2112) (m:=2048) (z:=(-224079)) (w:=(-294974)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 2) 57345 8192 (-661942) := join (a:=57345) (n:=4032) (m:=4160) (z:=(-142889)) (w:=(-519053)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 2) 49089 16448 (-597653) := join (a:=49089) (n:=8256) (m:=8192) (z:=64289) (w:=(-661942)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 2) 32769 32768 (-722729) := join (a:=32769) (n:=16320) (m:=16448) (z:=(-125076)) (w:=(-597653)) s0_85 s85_171
public theorem bound : Sum (candidate 2) 32769 32768 (-722729) := s0_171
end ButheNumeric.Rect.RectHead2Part01
