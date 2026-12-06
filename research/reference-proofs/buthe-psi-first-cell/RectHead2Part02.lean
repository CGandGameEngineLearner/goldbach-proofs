module
public import RectOps
namespace ButheNumeric.Rect.RectHead2Part02
private theorem s0_1 : Sum (candidate 2) 65537 192 (-61807) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 2) 65729 192 (-36295) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 2) 65537 384 (-98102) := join (a:=65537) (n:=192) (m:=192) (z:=(-61807)) (w:=(-36295)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 2) 65921 192 (-31744) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 2) 66113 192 (-44319) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 2) 66305 192 (-24596) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 2) 66113 384 (-68915) := join (a:=66113) (n:=192) (m:=192) (z:=(-44319)) (w:=(-24596)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 2) 65921 576 (-100659) := join (a:=65921) (n:=192) (m:=384) (z:=(-31744)) (w:=(-68915)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 2) 65537 960 (-198761) := join (a:=65537) (n:=384) (m:=576) (z:=(-98102)) (w:=(-100659)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 2) 66497 192 (-16638) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 2) 66689 192 (-25923) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 2) 66497 384 (-42561) := join (a:=66497) (n:=192) (m:=192) (z:=(-16638)) (w:=(-25923)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 2) 66881 192 (-39497) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 2) 67073 192 (-86658) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 2) 67265 192 (-77328) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 2) 67073 384 (-163986) := join (a:=67073) (n:=192) (m:=192) (z:=(-86658)) (w:=(-77328)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 2) 66881 576 (-203483) := join (a:=66881) (n:=192) (m:=384) (z:=(-39497)) (w:=(-163986)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 2) 66497 960 (-246044) := join (a:=66497) (n:=384) (m:=576) (z:=(-42561)) (w:=(-203483)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 2) 65537 1920 (-444805) := join (a:=65537) (n:=960) (m:=960) (z:=(-198761)) (w:=(-246044)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 2) 67457 192 (-90116) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 2) 67649 192 (-124974) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 2) 67457 384 (-215090) := join (a:=67457) (n:=192) (m:=192) (z:=(-90116)) (w:=(-124974)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 2) 67841 192 (-121593) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 2) 68033 192 (-123715) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 2) 68225 192 (-139143) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 2) 68033 384 (-262858) := join (a:=68033) (n:=192) (m:=192) (z:=(-123715)) (w:=(-139143)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 2) 67841 576 (-384451) := join (a:=67841) (n:=192) (m:=384) (z:=(-121593)) (w:=(-262858)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 2) 67457 960 (-599541) := join (a:=67457) (n:=384) (m:=576) (z:=(-215090)) (w:=(-384451)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 2) 68417 192 (-126227) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 2) 68609 192 (-107743) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 2) 68801 192 (-105004) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 2) 68609 384 (-212747) := join (a:=68609) (n:=192) (m:=192) (z:=(-107743)) (w:=(-105004)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 2) 68417 576 (-338974) := join (a:=68417) (n:=192) (m:=384) (z:=(-126227)) (w:=(-212747)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 2) 68993 192 (-108935) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 2) 69185 192 (-109251) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 2) 69377 192 (-129963) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 2) 69185 384 (-239214) := join (a:=69185) (n:=192) (m:=192) (z:=(-109251)) (w:=(-129963)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 2) 68993 576 (-348149) := join (a:=68993) (n:=192) (m:=384) (z:=(-108935)) (w:=(-239214)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 2) 68417 1152 (-687123) := join (a:=68417) (n:=576) (m:=576) (z:=(-338974)) (w:=(-348149)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 2) 67457 2112 (-1286664) := join (a:=67457) (n:=960) (m:=1152) (z:=(-599541)) (w:=(-687123)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 2) 65537 4032 (-1731469) := join (a:=65537) (n:=1920) (m:=2112) (z:=(-444805)) (w:=(-1286664)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 2) 69569 192 (-140866) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 2) 69761 192 (-148075) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 2) 69569 384 (-288941) := join (a:=69569) (n:=192) (m:=192) (z:=(-140866)) (w:=(-148075)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 2) 69953 192 (-155666) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 2) 70145 192 (-186088) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 2) 70337 192 (-179123) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 2) 70145 384 (-365211) := join (a:=70145) (n:=192) (m:=192) (z:=(-186088)) (w:=(-179123)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 2) 69953 576 (-520877) := join (a:=69953) (n:=192) (m:=384) (z:=(-155666)) (w:=(-365211)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 2) 69569 960 (-809818) := join (a:=69569) (n:=384) (m:=576) (z:=(-288941)) (w:=(-520877)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 2) 70529 192 (-149037) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 2) 70721 192 (-122787) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 2) 70529 384 (-271824) := join (a:=70529) (n:=192) (m:=192) (z:=(-149037)) (w:=(-122787)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 2) 70913 192 (-92810) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 2) 71105 192 (-57687) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 2) 71297 192 (-39621) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 2) 71105 384 (-97308) := join (a:=71105) (n:=192) (m:=192) (z:=(-57687)) (w:=(-39621)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 2) 70913 576 (-190118) := join (a:=70913) (n:=192) (m:=384) (z:=(-92810)) (w:=(-97308)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 2) 70529 960 (-461942) := join (a:=70529) (n:=384) (m:=576) (z:=(-271824)) (w:=(-190118)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 2) 69569 1920 (-1271760) := join (a:=69569) (n:=960) (m:=960) (z:=(-809818)) (w:=(-461942)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 2) 71489 192 (-46154) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 2) 71681 192 (-33570) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 2) 71489 384 (-79724) := join (a:=71489) (n:=192) (m:=192) (z:=(-46154)) (w:=(-33570)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 2) 71873 192 4575 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 2) 72065 192 34937 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 2) 72257 192 51910 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 2) 72065 384 86847 := join (a:=72065) (n:=192) (m:=192) (z:=34937) (w:=51910) s34_35 s35_36
private theorem s33_36 : Sum (candidate 2) 71873 576 91422 := join (a:=71873) (n:=192) (m:=384) (z:=4575) (w:=86847) s33_34 s34_36
private theorem s31_36 : Sum (candidate 2) 71489 960 11698 := join (a:=71489) (n:=384) (m:=576) (z:=(-79724)) (w:=91422) s31_33 s33_36
private theorem s36_37 : Sum (candidate 2) 72449 192 55202 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 2) 72641 192 70504 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 2) 72833 192 76243 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 2) 72641 384 146747 := join (a:=72641) (n:=192) (m:=192) (z:=70504) (w:=76243) s37_38 s38_39
private theorem s36_39 : Sum (candidate 2) 72449 576 201949 := join (a:=72449) (n:=192) (m:=384) (z:=55202) (w:=146747) s36_37 s37_39
private theorem s39_40 : Sum (candidate 2) 73025 192 103102 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 2) 73217 192 106858 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 2) 73409 192 104552 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 2) 73217 384 211410 := join (a:=73217) (n:=192) (m:=192) (z:=106858) (w:=104552) s40_41 s41_42
private theorem s39_42 : Sum (candidate 2) 73025 576 314512 := join (a:=73025) (n:=192) (m:=384) (z:=103102) (w:=211410) s39_40 s40_42
private theorem s36_42 : Sum (candidate 2) 72449 1152 516461 := join (a:=72449) (n:=576) (m:=576) (z:=201949) (w:=314512) s36_39 s39_42
private theorem s31_42 : Sum (candidate 2) 71489 2112 528159 := join (a:=71489) (n:=960) (m:=1152) (z:=11698) (w:=516461) s31_36 s36_42
private theorem s21_42 : Sum (candidate 2) 69569 4032 (-743601) := join (a:=69569) (n:=1920) (m:=2112) (z:=(-1271760)) (w:=528159) s21_31 s31_42
private theorem s0_42 : Sum (candidate 2) 65537 8064 (-2475070) := join (a:=65537) (n:=4032) (m:=4032) (z:=(-1731469)) (w:=(-743601)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 2) 73601 192 80276 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 2) 73793 192 65353 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 2) 73601 384 145629 := join (a:=73601) (n:=192) (m:=192) (z:=80276) (w:=65353) s42_43 s43_44
private theorem s44_45 : Sum (candidate 2) 73985 192 87988 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 2) 74177 192 76926 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 2) 74369 192 91874 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 2) 74177 384 168800 := join (a:=74177) (n:=192) (m:=192) (z:=76926) (w:=91874) s45_46 s46_47
private theorem s44_47 : Sum (candidate 2) 73985 576 256788 := join (a:=73985) (n:=192) (m:=384) (z:=87988) (w:=168800) s44_45 s45_47
private theorem s42_47 : Sum (candidate 2) 73601 960 402417 := join (a:=73601) (n:=384) (m:=576) (z:=145629) (w:=256788) s42_44 s44_47
private theorem s47_48 : Sum (candidate 2) 74561 192 110704 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 2) 74753 192 110577 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 2) 74561 384 221281 := join (a:=74561) (n:=192) (m:=192) (z:=110704) (w:=110577) s47_48 s48_49
private theorem s49_50 : Sum (candidate 2) 74945 192 100712 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 2) 75137 192 110332 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 2) 75329 192 133277 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 2) 75137 384 243609 := join (a:=75137) (n:=192) (m:=192) (z:=110332) (w:=133277) s50_51 s51_52
private theorem s49_52 : Sum (candidate 2) 74945 576 344321 := join (a:=74945) (n:=192) (m:=384) (z:=100712) (w:=243609) s49_50 s50_52
private theorem s47_52 : Sum (candidate 2) 74561 960 565602 := join (a:=74561) (n:=384) (m:=576) (z:=221281) (w:=344321) s47_49 s49_52
private theorem s42_52 : Sum (candidate 2) 73601 1920 968019 := join (a:=73601) (n:=960) (m:=960) (z:=402417) (w:=565602) s42_47 s47_52
private theorem s52_53 : Sum (candidate 2) 75521 192 124846 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 2) 75713 192 148460 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 2) 75521 384 273306 := join (a:=75521) (n:=192) (m:=192) (z:=124846) (w:=148460) s52_53 s53_54
private theorem s54_55 : Sum (candidate 2) 75905 192 164707 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 2) 76097 192 170579 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 2) 76289 192 179354 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 2) 76097 384 349933 := join (a:=76097) (n:=192) (m:=192) (z:=170579) (w:=179354) s55_56 s56_57
private theorem s54_57 : Sum (candidate 2) 75905 576 514640 := join (a:=75905) (n:=192) (m:=384) (z:=164707) (w:=349933) s54_55 s55_57
private theorem s52_57 : Sum (candidate 2) 75521 960 787946 := join (a:=75521) (n:=384) (m:=576) (z:=273306) (w:=514640) s52_54 s54_57
private theorem s57_58 : Sum (candidate 2) 76481 192 174576 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 2) 76673 192 167610 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 2) 76865 192 180521 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 2) 76673 384 348131 := join (a:=76673) (n:=192) (m:=192) (z:=167610) (w:=180521) s58_59 s59_60
private theorem s57_60 : Sum (candidate 2) 76481 576 522707 := join (a:=76481) (n:=192) (m:=384) (z:=174576) (w:=348131) s57_58 s58_60
private theorem s60_61 : Sum (candidate 2) 77057 192 194844 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 2) 77249 192 174802 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 2) 77441 192 176568 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 2) 77249 384 351370 := join (a:=77249) (n:=192) (m:=192) (z:=174802) (w:=176568) s61_62 s62_63
private theorem s60_63 : Sum (candidate 2) 77057 576 546214 := join (a:=77057) (n:=192) (m:=384) (z:=194844) (w:=351370) s60_61 s61_63
private theorem s57_63 : Sum (candidate 2) 76481 1152 1068921 := join (a:=76481) (n:=576) (m:=576) (z:=522707) (w:=546214) s57_60 s60_63
private theorem s52_63 : Sum (candidate 2) 75521 2112 1856867 := join (a:=75521) (n:=960) (m:=1152) (z:=787946) (w:=1068921) s52_57 s57_63
private theorem s42_63 : Sum (candidate 2) 73601 4032 2824886 := join (a:=73601) (n:=1920) (m:=2112) (z:=968019) (w:=1856867) s42_52 s52_63
private theorem s63_64 : Sum (candidate 2) 77633 192 167869 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 2) 77825 192 139587 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 2) 77633 384 307456 := join (a:=77633) (n:=192) (m:=192) (z:=167869) (w:=139587) s63_64 s64_65
private theorem s65_66 : Sum (candidate 2) 78017 192 131159 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 2) 78209 192 102805 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 2) 78401 192 80700 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 2) 78209 384 183505 := join (a:=78209) (n:=192) (m:=192) (z:=102805) (w:=80700) s66_67 s67_68
private theorem s65_68 : Sum (candidate 2) 78017 576 314664 := join (a:=78017) (n:=192) (m:=384) (z:=131159) (w:=183505) s65_66 s66_68
private theorem s63_68 : Sum (candidate 2) 77633 960 622120 := join (a:=77633) (n:=384) (m:=576) (z:=307456) (w:=314664) s63_65 s65_68
private theorem s68_69 : Sum (candidate 2) 78593 192 66941 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 2) 78785 192 47598 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 2) 78977 192 32521 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 2) 78785 384 80119 := join (a:=78785) (n:=192) (m:=192) (z:=47598) (w:=32521) s69_70 s70_71
private theorem s68_71 : Sum (candidate 2) 78593 576 147060 := join (a:=78593) (n:=192) (m:=384) (z:=66941) (w:=80119) s68_69 s69_71
private theorem s71_72 : Sum (candidate 2) 79169 192 44098 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 2) 79361 192 51494 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 2) 79553 192 66071 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 2) 79361 384 117565 := join (a:=79361) (n:=192) (m:=192) (z:=51494) (w:=66071) s72_73 s73_74
private theorem s71_74 : Sum (candidate 2) 79169 576 161663 := join (a:=79169) (n:=192) (m:=384) (z:=44098) (w:=117565) s71_72 s72_74
private theorem s68_74 : Sum (candidate 2) 78593 1152 308723 := join (a:=78593) (n:=576) (m:=576) (z:=147060) (w:=161663) s68_71 s71_74
private theorem s63_74 : Sum (candidate 2) 77633 2112 930843 := join (a:=77633) (n:=960) (m:=1152) (z:=622120) (w:=308723) s63_68 s68_74
private theorem s74_75 : Sum (candidate 2) 79745 192 65611 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 2) 79937 192 67576 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 2) 79745 384 133187 := join (a:=79745) (n:=192) (m:=192) (z:=65611) (w:=67576) s74_75 s75_76
private theorem s76_77 : Sum (candidate 2) 80129 192 54037 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 2) 80321 192 46824 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 2) 80513 192 35049 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 2) 80321 384 81873 := join (a:=80321) (n:=192) (m:=192) (z:=46824) (w:=35049) s77_78 s78_79
private theorem s76_79 : Sum (candidate 2) 80129 576 135910 := join (a:=80129) (n:=192) (m:=384) (z:=54037) (w:=81873) s76_77 s77_79
private theorem s74_79 : Sum (candidate 2) 79745 960 269097 := join (a:=79745) (n:=384) (m:=576) (z:=133187) (w:=135910) s74_76 s76_79
private theorem s79_80 : Sum (candidate 2) 80705 192 37488 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 2) 80897 192 32015 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 2) 81089 192 42333 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 2) 80897 384 74348 := join (a:=80897) (n:=192) (m:=192) (z:=32015) (w:=42333) s80_81 s81_82
private theorem s79_82 : Sum (candidate 2) 80705 576 111836 := join (a:=80705) (n:=192) (m:=384) (z:=37488) (w:=74348) s79_80 s80_82
private theorem s82_83 : Sum (candidate 2) 81281 192 26754 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 2) 81473 192 26002 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 2) 81665 192 24383 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 2) 81473 384 50385 := join (a:=81473) (n:=192) (m:=192) (z:=26002) (w:=24383) s83_84 s84_85
private theorem s82_85 : Sum (candidate 2) 81281 576 77139 := join (a:=81281) (n:=192) (m:=384) (z:=26754) (w:=50385) s82_83 s83_85
private theorem s79_85 : Sum (candidate 2) 80705 1152 188975 := join (a:=80705) (n:=576) (m:=576) (z:=111836) (w:=77139) s79_82 s82_85
private theorem s74_85 : Sum (candidate 2) 79745 2112 458072 := join (a:=79745) (n:=960) (m:=1152) (z:=269097) (w:=188975) s74_79 s79_85
private theorem s63_85 : Sum (candidate 2) 77633 4224 1388915 := join (a:=77633) (n:=2112) (m:=2112) (z:=930843) (w:=458072) s63_74 s74_85
private theorem s42_85 : Sum (candidate 2) 73601 8256 4213801 := join (a:=73601) (n:=4032) (m:=4224) (z:=2824886) (w:=1388915) s42_63 s63_85
private theorem s0_85 : Sum (candidate 2) 65537 16320 1738731 := join (a:=65537) (n:=8064) (m:=8256) (z:=(-2475070)) (w:=4213801) s0_42 s42_85
private theorem s85_86 : Sum (candidate 2) 81857 192 48672 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 2) 82049 192 46956 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 2) 81857 384 95628 := join (a:=81857) (n:=192) (m:=192) (z:=48672) (w:=46956) s85_86 s86_87
private theorem s87_88 : Sum (candidate 2) 82241 192 43302 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 2) 82433 192 42108 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 2) 82625 192 45876 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 2) 82433 384 87984 := join (a:=82433) (n:=192) (m:=192) (z:=42108) (w:=45876) s88_89 s89_90
private theorem s87_90 : Sum (candidate 2) 82241 576 131286 := join (a:=82241) (n:=192) (m:=384) (z:=43302) (w:=87984) s87_88 s88_90
private theorem s85_90 : Sum (candidate 2) 81857 960 226914 := join (a:=81857) (n:=384) (m:=576) (z:=95628) (w:=131286) s85_87 s87_90
private theorem s90_91 : Sum (candidate 2) 82817 192 30117 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 2) 83009 192 29486 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 2) 82817 384 59603 := join (a:=82817) (n:=192) (m:=192) (z:=30117) (w:=29486) s90_91 s91_92
private theorem s92_93 : Sum (candidate 2) 83201 192 43562 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 2) 83393 192 36358 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 2) 83585 192 50067 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 2) 83393 384 86425 := join (a:=83393) (n:=192) (m:=192) (z:=36358) (w:=50067) s93_94 s94_95
private theorem s92_95 : Sum (candidate 2) 83201 576 129987 := join (a:=83201) (n:=192) (m:=384) (z:=43562) (w:=86425) s92_93 s93_95
private theorem s90_95 : Sum (candidate 2) 82817 960 189590 := join (a:=82817) (n:=384) (m:=576) (z:=59603) (w:=129987) s90_92 s92_95
private theorem s85_95 : Sum (candidate 2) 81857 1920 416504 := join (a:=81857) (n:=960) (m:=960) (z:=226914) (w:=189590) s85_90 s90_95
private theorem s95_96 : Sum (candidate 2) 83777 192 44929 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 2) 83969 192 29763 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 2) 83777 384 74692 := join (a:=83777) (n:=192) (m:=192) (z:=44929) (w:=29763) s95_96 s96_97
private theorem s97_98 : Sum (candidate 2) 84161 192 28966 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 2) 84353 192 43449 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 2) 84545 192 72463 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 2) 84353 384 115912 := join (a:=84353) (n:=192) (m:=192) (z:=43449) (w:=72463) s98_99 s99_100
private theorem s97_100 : Sum (candidate 2) 84161 576 144878 := join (a:=84161) (n:=192) (m:=384) (z:=28966) (w:=115912) s97_98 s98_100
private theorem s95_100 : Sum (candidate 2) 83777 960 219570 := join (a:=83777) (n:=384) (m:=576) (z:=74692) (w:=144878) s95_97 s97_100
private theorem s100_101 : Sum (candidate 2) 84737 192 72293 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 2) 84929 192 91256 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 2) 85121 192 91098 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 2) 84929 384 182354 := join (a:=84929) (n:=192) (m:=192) (z:=91256) (w:=91098) s101_102 s102_103
private theorem s100_103 : Sum (candidate 2) 84737 576 254647 := join (a:=84737) (n:=192) (m:=384) (z:=72293) (w:=182354) s100_101 s101_103
private theorem s103_104 : Sum (candidate 2) 85313 192 93715 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 2) 85505 192 99862 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 2) 85697 192 101110 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 2) 85505 384 200972 := join (a:=85505) (n:=192) (m:=192) (z:=99862) (w:=101110) s104_105 s105_106
private theorem s103_106 : Sum (candidate 2) 85313 576 294687 := join (a:=85313) (n:=192) (m:=384) (z:=93715) (w:=200972) s103_104 s104_106
private theorem s100_106 : Sum (candidate 2) 84737 1152 549334 := join (a:=84737) (n:=576) (m:=576) (z:=254647) (w:=294687) s100_103 s103_106
private theorem s95_106 : Sum (candidate 2) 83777 2112 768904 := join (a:=83777) (n:=960) (m:=1152) (z:=219570) (w:=549334) s95_100 s100_106
private theorem s85_106 : Sum (candidate 2) 81857 4032 1185408 := join (a:=81857) (n:=1920) (m:=2112) (z:=416504) (w:=768904) s85_95 s95_106
private theorem s106_107 : Sum (candidate 2) 85889 192 94711 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 2) 86081 192 93995 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 2) 85889 384 188706 := join (a:=85889) (n:=192) (m:=192) (z:=94711) (w:=93995) s106_107 s107_108
private theorem s108_109 : Sum (candidate 2) 86273 192 96189 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 2) 86465 192 80349 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 2) 86657 192 72017 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 2) 86465 384 152366 := join (a:=86465) (n:=192) (m:=192) (z:=80349) (w:=72017) s109_110 s110_111
private theorem s108_111 : Sum (candidate 2) 86273 576 248555 := join (a:=86273) (n:=192) (m:=384) (z:=96189) (w:=152366) s108_109 s109_111
private theorem s106_111 : Sum (candidate 2) 85889 960 437261 := join (a:=85889) (n:=384) (m:=576) (z:=188706) (w:=248555) s106_108 s108_111
private theorem s111_112 : Sum (candidate 2) 86849 192 75926 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 2) 87041 192 61174 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 2) 87233 192 43788 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 2) 87041 384 104962 := join (a:=87041) (n:=192) (m:=192) (z:=61174) (w:=43788) s112_113 s113_114
private theorem s111_114 : Sum (candidate 2) 86849 576 180888 := join (a:=86849) (n:=192) (m:=384) (z:=75926) (w:=104962) s111_112 s112_114
private theorem s114_115 : Sum (candidate 2) 87425 192 57484 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 2) 87617 192 63981 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 2) 87809 192 80398 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 2) 87617 384 144379 := join (a:=87617) (n:=192) (m:=192) (z:=63981) (w:=80398) s115_116 s116_117
private theorem s114_117 : Sum (candidate 2) 87425 576 201863 := join (a:=87425) (n:=192) (m:=384) (z:=57484) (w:=144379) s114_115 s115_117
private theorem s111_117 : Sum (candidate 2) 86849 1152 382751 := join (a:=86849) (n:=576) (m:=576) (z:=180888) (w:=201863) s111_114 s114_117
private theorem s106_117 : Sum (candidate 2) 85889 2112 820012 := join (a:=85889) (n:=960) (m:=1152) (z:=437261) (w:=382751) s106_111 s111_117
private theorem s117_118 : Sum (candidate 2) 88001 192 68340 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 2) 88193 192 41406 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 2) 88001 384 109746 := join (a:=88001) (n:=192) (m:=192) (z:=68340) (w:=41406) s117_118 s118_119
private theorem s119_120 : Sum (candidate 2) 88385 192 36472 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 2) 88577 192 24424 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 2) 88769 192 4617 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 2) 88577 384 29041 := join (a:=88577) (n:=192) (m:=192) (z:=24424) (w:=4617) s120_121 s121_122
private theorem s119_122 : Sum (candidate 2) 88385 576 65513 := join (a:=88385) (n:=192) (m:=384) (z:=36472) (w:=29041) s119_120 s120_122
private theorem s117_122 : Sum (candidate 2) 88001 960 175259 := join (a:=88001) (n:=384) (m:=576) (z:=109746) (w:=65513) s117_119 s119_122
private theorem s122_123 : Sum (candidate 2) 88961 192 (-11026) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 2) 89153 192 (-24497) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 2) 89345 192 (-23003) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 2) 89153 384 (-47500) := join (a:=89153) (n:=192) (m:=192) (z:=(-24497)) (w:=(-23003)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 2) 88961 576 (-58526) := join (a:=88961) (n:=192) (m:=384) (z:=(-11026)) (w:=(-47500)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 2) 89537 192 (-14823) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 2) 89729 192 (-34506) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 2) 89921 192 (-55804) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 2) 89729 384 (-90310) := join (a:=89729) (n:=192) (m:=192) (z:=(-34506)) (w:=(-55804)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 2) 89537 576 (-105133) := join (a:=89537) (n:=192) (m:=384) (z:=(-14823)) (w:=(-90310)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 2) 88961 1152 (-163659) := join (a:=88961) (n:=576) (m:=576) (z:=(-58526)) (w:=(-105133)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 2) 88001 2112 11600 := join (a:=88001) (n:=960) (m:=1152) (z:=175259) (w:=(-163659)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 2) 85889 4224 831612 := join (a:=85889) (n:=2112) (m:=2112) (z:=820012) (w:=11600) s106_117 s117_128
private theorem s85_128 : Sum (candidate 2) 81857 8256 2017020 := join (a:=81857) (n:=4032) (m:=4224) (z:=1185408) (w:=831612) s85_106 s106_128
private theorem s128_129 : Sum (candidate 2) 90113 192 (-74004) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 2) 90305 192 (-70962) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 2) 90113 384 (-144966) := join (a:=90113) (n:=192) (m:=192) (z:=(-74004)) (w:=(-70962)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 2) 90497 192 (-80772) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 2) 90689 192 (-94313) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 2) 90881 192 (-92079) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 2) 90689 384 (-186392) := join (a:=90689) (n:=192) (m:=192) (z:=(-94313)) (w:=(-92079)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 2) 90497 576 (-267164) := join (a:=90497) (n:=192) (m:=384) (z:=(-80772)) (w:=(-186392)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 2) 90113 960 (-412130) := join (a:=90113) (n:=384) (m:=576) (z:=(-144966)) (w:=(-267164)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 2) 91073 192 (-84068) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 2) 91265 192 (-104896) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 2) 91073 384 (-188964) := join (a:=91073) (n:=192) (m:=192) (z:=(-84068)) (w:=(-104896)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 2) 91457 192 (-110541) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 2) 91649 192 (-95115) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 2) 91841 192 (-93771) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 2) 91649 384 (-188886) := join (a:=91649) (n:=192) (m:=192) (z:=(-95115)) (w:=(-93771)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 2) 91457 576 (-299427) := join (a:=91457) (n:=192) (m:=384) (z:=(-110541)) (w:=(-188886)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 2) 91073 960 (-488391) := join (a:=91073) (n:=384) (m:=576) (z:=(-188964)) (w:=(-299427)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 2) 90113 1920 (-900521) := join (a:=90113) (n:=960) (m:=960) (z:=(-412130)) (w:=(-488391)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 2) 92033 192 (-98706) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 2) 92225 192 (-98339) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 2) 92033 384 (-197045) := join (a:=92033) (n:=192) (m:=192) (z:=(-98706)) (w:=(-98339)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 2) 92417 192 (-107627) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 2) 92609 192 (-133669) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 2) 92801 192 (-141627) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 2) 92609 384 (-275296) := join (a:=92609) (n:=192) (m:=192) (z:=(-133669)) (w:=(-141627)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 2) 92417 576 (-382923) := join (a:=92417) (n:=192) (m:=384) (z:=(-107627)) (w:=(-275296)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 2) 92033 960 (-579968) := join (a:=92033) (n:=384) (m:=576) (z:=(-197045)) (w:=(-382923)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 2) 92993 192 (-140942) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 2) 93185 192 (-133388) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 2) 93377 192 (-140428) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 2) 93185 384 (-273816) := join (a:=93185) (n:=192) (m:=192) (z:=(-133388)) (w:=(-140428)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 2) 92993 576 (-414758) := join (a:=92993) (n:=192) (m:=384) (z:=(-140942)) (w:=(-273816)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 2) 93569 192 (-140080) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 2) 93761 192 (-124233) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 2) 93953 192 (-130654) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 2) 93761 384 (-254887) := join (a:=93761) (n:=192) (m:=192) (z:=(-124233)) (w:=(-130654)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 2) 93569 576 (-394967) := join (a:=93569) (n:=192) (m:=384) (z:=(-140080)) (w:=(-254887)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 2) 92993 1152 (-809725) := join (a:=92993) (n:=576) (m:=576) (z:=(-414758)) (w:=(-394967)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 2) 92033 2112 (-1389693) := join (a:=92033) (n:=960) (m:=1152) (z:=(-579968)) (w:=(-809725)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 2) 90113 4032 (-2290214) := join (a:=90113) (n:=1920) (m:=2112) (z:=(-900521)) (w:=(-1389693)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 2) 94145 192 (-138299) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 2) 94337 192 (-129420) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 2) 94145 384 (-267719) := join (a:=94145) (n:=192) (m:=192) (z:=(-138299)) (w:=(-129420)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 2) 94529 192 (-134952) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 2) 94721 192 (-128627) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 2) 94913 192 (-121669) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 2) 94721 384 (-250296) := join (a:=94721) (n:=192) (m:=192) (z:=(-128627)) (w:=(-121669)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 2) 94529 576 (-385248) := join (a:=94529) (n:=192) (m:=384) (z:=(-134952)) (w:=(-250296)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 2) 94145 960 (-652967) := join (a:=94145) (n:=384) (m:=576) (z:=(-267719)) (w:=(-385248)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 2) 95105 192 (-132615) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 2) 95297 192 (-119537) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 2) 95489 192 (-116143) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 2) 95297 384 (-235680) := join (a:=95297) (n:=192) (m:=192) (z:=(-119537)) (w:=(-116143)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 2) 95105 576 (-368295) := join (a:=95105) (n:=192) (m:=384) (z:=(-132615)) (w:=(-235680)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 2) 95681 192 (-118155) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 2) 95873 192 (-101730) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 2) 96065 192 (-81585) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 2) 95873 384 (-183315) := join (a:=95873) (n:=192) (m:=192) (z:=(-101730)) (w:=(-81585)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 2) 95681 576 (-301470) := join (a:=95681) (n:=192) (m:=384) (z:=(-118155)) (w:=(-183315)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 2) 95105 1152 (-669765) := join (a:=95105) (n:=576) (m:=576) (z:=(-368295)) (w:=(-301470)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 2) 94145 2112 (-1322732) := join (a:=94145) (n:=960) (m:=1152) (z:=(-652967)) (w:=(-669765)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 2) 96257 192 (-69896) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 2) 96449 192 (-74438) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 2) 96257 384 (-144334) := join (a:=96257) (n:=192) (m:=192) (z:=(-69896)) (w:=(-74438)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 2) 96641 192 (-74531) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 2) 96833 192 (-70884) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 2) 97025 192 (-75508) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 2) 96833 384 (-146392) := join (a:=96833) (n:=192) (m:=192) (z:=(-70884)) (w:=(-75508)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 2) 96641 576 (-220923) := join (a:=96641) (n:=192) (m:=384) (z:=(-74531)) (w:=(-146392)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 2) 96257 960 (-365257) := join (a:=96257) (n:=384) (m:=576) (z:=(-144334)) (w:=(-220923)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 2) 97217 192 (-86323) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 2) 97409 192 (-76620) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 2) 97601 192 (-83356) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 2) 97409 384 (-159976) := join (a:=97409) (n:=192) (m:=192) (z:=(-76620)) (w:=(-83356)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 2) 97217 576 (-246299) := join (a:=97217) (n:=192) (m:=384) (z:=(-86323)) (w:=(-159976)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 2) 97793 192 (-90404) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 2) 97985 192 (-116880) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 2) 98177 128 (-79400) := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 2) 97985 320 (-196280) := join (a:=97985) (n:=192) (m:=128) (z:=(-116880)) (w:=(-79400)) s169_170 s170_171
private theorem s168_171 : Sum (candidate 2) 97793 512 (-286684) := join (a:=97793) (n:=192) (m:=320) (z:=(-90404)) (w:=(-196280)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 2) 97217 1088 (-532983) := join (a:=97217) (n:=576) (m:=512) (z:=(-246299)) (w:=(-286684)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 2) 96257 2048 (-898240) := join (a:=96257) (n:=960) (m:=1088) (z:=(-365257)) (w:=(-532983)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 2) 94145 4160 (-2220972) := join (a:=94145) (n:=2112) (m:=2048) (z:=(-1322732)) (w:=(-898240)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 2) 90113 8192 (-4511186) := join (a:=90113) (n:=4032) (m:=4160) (z:=(-2290214)) (w:=(-2220972)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 2) 81857 16448 (-2494166) := join (a:=81857) (n:=8256) (m:=8192) (z:=2017020) (w:=(-4511186)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 2) 65537 32768 (-755435) := join (a:=65537) (n:=16320) (m:=16448) (z:=1738731) (w:=(-2494166)) s0_85 s85_171
public theorem bound : Sum (candidate 2) 65537 32768 (-755435) := s0_171
end ButheNumeric.Rect.RectHead2Part02
