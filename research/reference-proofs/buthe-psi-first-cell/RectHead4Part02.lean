module
public import RectOps
namespace ButheNumeric.Rect.RectHead4Part02
private theorem s0_1 : Sum (candidate 4) 65537 192 32778 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 4) 65729 192 32895 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 4) 65537 384 65673 := join (a:=65537) (n:=192) (m:=192) (z:=32778) (w:=32895) s0_1 s1_2
private theorem s2_3 : Sum (candidate 4) 65921 192 33553 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 4) 66113 192 25756 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 4) 66305 192 5950 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 4) 66113 384 31706 := join (a:=66113) (n:=192) (m:=192) (z:=25756) (w:=5950) s3_4 s4_5
private theorem s2_5 : Sum (candidate 4) 65921 576 65259 := join (a:=65921) (n:=192) (m:=384) (z:=33553) (w:=31706) s2_3 s3_5
private theorem s0_5 : Sum (candidate 4) 65537 960 130932 := join (a:=65537) (n:=384) (m:=576) (z:=65673) (w:=65259) s0_2 s2_5
private theorem s5_6 : Sum (candidate 4) 66497 192 (-23119) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 4) 66689 192 (-21578) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 4) 66497 384 (-44697) := join (a:=66497) (n:=192) (m:=192) (z:=(-23119)) (w:=(-21578)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 4) 66881 192 (-31348) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 4) 67073 192 (-8480) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 4) 67265 192 (-5042) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 4) 67073 384 (-13522) := join (a:=67073) (n:=192) (m:=192) (z:=(-8480)) (w:=(-5042)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 4) 66881 576 (-44870) := join (a:=66881) (n:=192) (m:=384) (z:=(-31348)) (w:=(-13522)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 4) 66497 960 (-89567) := join (a:=66497) (n:=384) (m:=576) (z:=(-44697)) (w:=(-44870)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 4) 65537 1920 41365 := join (a:=65537) (n:=960) (m:=960) (z:=130932) (w:=(-89567)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 4) 67457 192 (-1343) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 4) 67649 192 7005 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 4) 67457 384 5662 := join (a:=67457) (n:=192) (m:=192) (z:=(-1343)) (w:=7005) s10_11 s11_12
private theorem s12_13 : Sum (candidate 4) 67841 192 12795 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 4) 68033 192 30987 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 4) 68225 192 39196 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 4) 68033 384 70183 := join (a:=68033) (n:=192) (m:=192) (z:=30987) (w:=39196) s13_14 s14_15
private theorem s12_15 : Sum (candidate 4) 67841 576 82978 := join (a:=67841) (n:=192) (m:=384) (z:=12795) (w:=70183) s12_13 s13_15
private theorem s10_15 : Sum (candidate 4) 67457 960 88640 := join (a:=67457) (n:=384) (m:=576) (z:=5662) (w:=82978) s10_12 s12_15
private theorem s15_16 : Sum (candidate 4) 68417 192 21444 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 4) 68609 192 1042 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 4) 68801 192 (-5212) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 4) 68609 384 (-4170) := join (a:=68609) (n:=192) (m:=192) (z:=1042) (w:=(-5212)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 4) 68417 576 17274 := join (a:=68417) (n:=192) (m:=384) (z:=21444) (w:=(-4170)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 4) 68993 192 4945 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 4) 69185 192 24443 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 4) 69377 192 34627 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 4) 69185 384 59070 := join (a:=69185) (n:=192) (m:=192) (z:=24443) (w:=34627) s19_20 s20_21
private theorem s18_21 : Sum (candidate 4) 68993 576 64015 := join (a:=68993) (n:=192) (m:=384) (z:=4945) (w:=59070) s18_19 s19_21
private theorem s15_21 : Sum (candidate 4) 68417 1152 81289 := join (a:=68417) (n:=576) (m:=576) (z:=17274) (w:=64015) s15_18 s18_21
private theorem s10_21 : Sum (candidate 4) 67457 2112 169929 := join (a:=67457) (n:=960) (m:=1152) (z:=88640) (w:=81289) s10_15 s15_21
private theorem s0_21 : Sum (candidate 4) 65537 4032 211294 := join (a:=65537) (n:=1920) (m:=2112) (z:=41365) (w:=169929) s0_10 s10_21
private theorem s21_22 : Sum (candidate 4) 69569 192 32918 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 4) 69761 192 37654 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 4) 69569 384 70572 := join (a:=69569) (n:=192) (m:=192) (z:=32918) (w:=37654) s21_22 s22_23
private theorem s23_24 : Sum (candidate 4) 69953 192 41547 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 4) 70145 192 39370 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 4) 70337 192 39215 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 4) 70145 384 78585 := join (a:=70145) (n:=192) (m:=192) (z:=39370) (w:=39215) s24_25 s25_26
private theorem s23_26 : Sum (candidate 4) 69953 576 120132 := join (a:=69953) (n:=192) (m:=384) (z:=41547) (w:=78585) s23_24 s24_26
private theorem s21_26 : Sum (candidate 4) 69569 960 190704 := join (a:=69569) (n:=384) (m:=576) (z:=70572) (w:=120132) s21_23 s23_26
private theorem s26_27 : Sum (candidate 4) 70529 192 11764 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 4) 70721 192 (-7539) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 4) 70529 384 4225 := join (a:=70529) (n:=192) (m:=192) (z:=11764) (w:=(-7539)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 4) 70913 192 (-22404) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 4) 71105 192 (-8821) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 4) 71297 192 (-20543) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 4) 71105 384 (-29364) := join (a:=71105) (n:=192) (m:=192) (z:=(-8821)) (w:=(-20543)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 4) 70913 576 (-51768) := join (a:=70913) (n:=192) (m:=384) (z:=(-22404)) (w:=(-29364)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 4) 70529 960 (-47543) := join (a:=70529) (n:=384) (m:=576) (z:=4225) (w:=(-51768)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 4) 69569 1920 143161 := join (a:=69569) (n:=960) (m:=960) (z:=190704) (w:=(-47543)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 4) 71489 192 (-42853) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 4) 71681 192 (-62540) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 4) 71489 384 (-105393) := join (a:=71489) (n:=192) (m:=192) (z:=(-42853)) (w:=(-62540)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 4) 71873 192 (-90062) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 4) 72065 192 (-95477) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 4) 72257 192 (-99062) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 4) 72065 384 (-194539) := join (a:=72065) (n:=192) (m:=192) (z:=(-95477)) (w:=(-99062)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 4) 71873 576 (-284601) := join (a:=71873) (n:=192) (m:=384) (z:=(-90062)) (w:=(-194539)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 4) 71489 960 (-389994) := join (a:=71489) (n:=384) (m:=576) (z:=(-105393)) (w:=(-284601)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 4) 72449 192 (-100600) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 4) 72641 192 (-85379) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 4) 72833 192 (-75751) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 4) 72641 384 (-161130) := join (a:=72641) (n:=192) (m:=192) (z:=(-85379)) (w:=(-75751)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 4) 72449 576 (-261730) := join (a:=72449) (n:=192) (m:=384) (z:=(-100600)) (w:=(-161130)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 4) 73025 192 (-66851) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 4) 73217 192 (-54314) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 4) 73409 192 (-60099) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 4) 73217 384 (-114413) := join (a:=73217) (n:=192) (m:=192) (z:=(-54314)) (w:=(-60099)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 4) 73025 576 (-181264) := join (a:=73025) (n:=192) (m:=384) (z:=(-66851)) (w:=(-114413)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 4) 72449 1152 (-442994) := join (a:=72449) (n:=576) (m:=576) (z:=(-261730)) (w:=(-181264)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 4) 71489 2112 (-832988) := join (a:=71489) (n:=960) (m:=1152) (z:=(-389994)) (w:=(-442994)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 4) 69569 4032 (-689827) := join (a:=69569) (n:=1920) (m:=2112) (z:=143161) (w:=(-832988)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 4) 65537 8064 (-478533) := join (a:=65537) (n:=4032) (m:=4032) (z:=211294) (w:=(-689827)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 4) 73601 192 (-72669) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 4) 73793 192 (-66104) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 4) 73601 384 (-138773) := join (a:=73601) (n:=192) (m:=192) (z:=(-72669)) (w:=(-66104)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 4) 73985 192 (-58890) := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 4) 74177 192 (-45184) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 4) 74369 192 (-49877) := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 4) 74177 384 (-95061) := join (a:=74177) (n:=192) (m:=192) (z:=(-45184)) (w:=(-49877)) s45_46 s46_47
private theorem s44_47 : Sum (candidate 4) 73985 576 (-153951) := join (a:=73985) (n:=192) (m:=384) (z:=(-58890)) (w:=(-95061)) s44_45 s45_47
private theorem s42_47 : Sum (candidate 4) 73601 960 (-292724) := join (a:=73601) (n:=384) (m:=576) (z:=(-138773)) (w:=(-153951)) s42_44 s44_47
private theorem s47_48 : Sum (candidate 4) 74561 192 (-64944) := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 4) 74753 192 (-67150) := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 4) 74561 384 (-132094) := join (a:=74561) (n:=192) (m:=192) (z:=(-64944)) (w:=(-67150)) s47_48 s48_49
private theorem s49_50 : Sum (candidate 4) 74945 192 (-75806) := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 4) 75137 192 (-83905) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 4) 75329 192 (-95096) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 4) 75137 384 (-179001) := join (a:=75137) (n:=192) (m:=192) (z:=(-83905)) (w:=(-95096)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 4) 74945 576 (-254807) := join (a:=74945) (n:=192) (m:=384) (z:=(-75806)) (w:=(-179001)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 4) 74561 960 (-386901) := join (a:=74561) (n:=384) (m:=576) (z:=(-132094)) (w:=(-254807)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 4) 73601 1920 (-679625) := join (a:=73601) (n:=960) (m:=960) (z:=(-292724)) (w:=(-386901)) s42_47 s47_52
private theorem s52_53 : Sum (candidate 4) 75521 192 (-104605) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 4) 75713 192 (-113469) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 4) 75521 384 (-218074) := join (a:=75521) (n:=192) (m:=192) (z:=(-104605)) (w:=(-113469)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 4) 75905 192 (-113353) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 4) 76097 192 (-113924) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 4) 76289 192 (-106874) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 4) 76097 384 (-220798) := join (a:=76097) (n:=192) (m:=192) (z:=(-113924)) (w:=(-106874)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 4) 75905 576 (-334151) := join (a:=75905) (n:=192) (m:=384) (z:=(-113353)) (w:=(-220798)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 4) 75521 960 (-552225) := join (a:=75521) (n:=384) (m:=576) (z:=(-218074)) (w:=(-334151)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 4) 76481 192 (-114356) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 4) 76673 192 (-117250) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 4) 76865 192 (-122181) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 4) 76673 384 (-239431) := join (a:=76673) (n:=192) (m:=192) (z:=(-117250)) (w:=(-122181)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 4) 76481 576 (-353787) := join (a:=76481) (n:=192) (m:=384) (z:=(-114356)) (w:=(-239431)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 4) 77057 192 (-124204) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 4) 77249 192 (-120573) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 4) 77441 192 (-116471) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 4) 77249 384 (-237044) := join (a:=77249) (n:=192) (m:=192) (z:=(-120573)) (w:=(-116471)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 4) 77057 576 (-361248) := join (a:=77057) (n:=192) (m:=384) (z:=(-124204)) (w:=(-237044)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 4) 76481 1152 (-715035) := join (a:=76481) (n:=576) (m:=576) (z:=(-353787)) (w:=(-361248)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 4) 75521 2112 (-1267260) := join (a:=75521) (n:=960) (m:=1152) (z:=(-552225)) (w:=(-715035)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 4) 73601 4032 (-1946885) := join (a:=73601) (n:=1920) (m:=2112) (z:=(-679625)) (w:=(-1267260)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 4) 77633 192 (-109968) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 4) 77825 192 (-93744) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 4) 77633 384 (-203712) := join (a:=77633) (n:=192) (m:=192) (z:=(-109968)) (w:=(-93744)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 4) 78017 192 (-90054) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 4) 78209 192 (-60353) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 4) 78401 192 (-52204) := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 4) 78209 384 (-112557) := join (a:=78209) (n:=192) (m:=192) (z:=(-60353)) (w:=(-52204)) s66_67 s67_68
private theorem s65_68 : Sum (candidate 4) 78017 576 (-202611) := join (a:=78017) (n:=192) (m:=384) (z:=(-90054)) (w:=(-112557)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 4) 77633 960 (-406323) := join (a:=77633) (n:=384) (m:=576) (z:=(-203712)) (w:=(-202611)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 4) 78593 192 (-46314) := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 4) 78785 192 (-35824) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 4) 78977 192 (-21782) := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 4) 78785 384 (-57606) := join (a:=78785) (n:=192) (m:=192) (z:=(-35824)) (w:=(-21782)) s69_70 s70_71
private theorem s68_71 : Sum (candidate 4) 78593 576 (-103920) := join (a:=78593) (n:=192) (m:=384) (z:=(-46314)) (w:=(-57606)) s68_69 s69_71
private theorem s71_72 : Sum (candidate 4) 79169 192 (-18658) := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 4) 79361 192 (-7132) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 4) 79553 192 (-7559) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 4) 79361 384 (-14691) := join (a:=79361) (n:=192) (m:=192) (z:=(-7132)) (w:=(-7559)) s72_73 s73_74
private theorem s71_74 : Sum (candidate 4) 79169 576 (-33349) := join (a:=79169) (n:=192) (m:=384) (z:=(-18658)) (w:=(-14691)) s71_72 s72_74
private theorem s68_74 : Sum (candidate 4) 78593 1152 (-137269) := join (a:=78593) (n:=576) (m:=576) (z:=(-103920)) (w:=(-33349)) s68_71 s71_74
private theorem s63_74 : Sum (candidate 4) 77633 2112 (-543592) := join (a:=77633) (n:=960) (m:=1152) (z:=(-406323)) (w:=(-137269)) s63_68 s68_74
private theorem s74_75 : Sum (candidate 4) 79745 192 5041 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 4) 79937 192 11517 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 4) 79745 384 16558 := join (a:=79745) (n:=192) (m:=192) (z:=5041) (w:=11517) s74_75 s75_76
private theorem s76_77 : Sum (candidate 4) 80129 192 18439 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 4) 80321 192 28783 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 4) 80513 192 37410 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 4) 80321 384 66193 := join (a:=80321) (n:=192) (m:=192) (z:=28783) (w:=37410) s77_78 s78_79
private theorem s76_79 : Sum (candidate 4) 80129 576 84632 := join (a:=80129) (n:=192) (m:=384) (z:=18439) (w:=66193) s76_77 s77_79
private theorem s74_79 : Sum (candidate 4) 79745 960 101190 := join (a:=79745) (n:=384) (m:=576) (z:=16558) (w:=84632) s74_76 s76_79
private theorem s79_80 : Sum (candidate 4) 80705 192 36091 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 4) 80897 192 42537 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 4) 81089 192 47108 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 4) 80897 384 89645 := join (a:=80897) (n:=192) (m:=192) (z:=42537) (w:=47108) s80_81 s81_82
private theorem s79_82 : Sum (candidate 4) 80705 576 125736 := join (a:=80705) (n:=192) (m:=384) (z:=36091) (w:=89645) s79_80 s80_82
private theorem s82_83 : Sum (candidate 4) 81281 192 62119 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 4) 81473 192 73798 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 4) 81665 192 75075 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 4) 81473 384 148873 := join (a:=81473) (n:=192) (m:=192) (z:=73798) (w:=75075) s83_84 s84_85
private theorem s82_85 : Sum (candidate 4) 81281 576 210992 := join (a:=81281) (n:=192) (m:=384) (z:=62119) (w:=148873) s82_83 s83_85
private theorem s79_85 : Sum (candidate 4) 80705 1152 336728 := join (a:=80705) (n:=576) (m:=576) (z:=125736) (w:=210992) s79_82 s82_85
private theorem s74_85 : Sum (candidate 4) 79745 2112 437918 := join (a:=79745) (n:=960) (m:=1152) (z:=101190) (w:=336728) s74_79 s79_85
private theorem s63_85 : Sum (candidate 4) 77633 4224 (-105674) := join (a:=77633) (n:=2112) (m:=2112) (z:=(-543592)) (w:=437918) s63_74 s74_85
private theorem s42_85 : Sum (candidate 4) 73601 8256 (-2052559) := join (a:=73601) (n:=4032) (m:=4224) (z:=(-1946885)) (w:=(-105674)) s42_63 s63_85
private theorem s0_85 : Sum (candidate 4) 65537 16320 (-2531092) := join (a:=65537) (n:=8064) (m:=8256) (z:=(-478533)) (w:=(-2052559)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 4) 81857 192 70927 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 4) 82049 192 60407 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 4) 81857 384 131334 := join (a:=81857) (n:=192) (m:=192) (z:=70927) (w:=60407) s85_86 s86_87
private theorem s87_88 : Sum (candidate 4) 82241 192 59479 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 4) 82433 192 54278 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 4) 82625 192 52025 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 4) 82433 384 106303 := join (a:=82433) (n:=192) (m:=192) (z:=54278) (w:=52025) s88_89 s89_90
private theorem s87_90 : Sum (candidate 4) 82241 576 165782 := join (a:=82241) (n:=192) (m:=384) (z:=59479) (w:=106303) s87_88 s88_90
private theorem s85_90 : Sum (candidate 4) 81857 960 297116 := join (a:=81857) (n:=384) (m:=576) (z:=131334) (w:=165782) s85_87 s87_90
private theorem s90_91 : Sum (candidate 4) 82817 192 35089 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 4) 83009 192 29690 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 4) 82817 384 64779 := join (a:=82817) (n:=192) (m:=192) (z:=35089) (w:=29690) s90_91 s91_92
private theorem s92_93 : Sum (candidate 4) 83201 192 24746 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 4) 83393 192 32298 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 4) 83585 192 13056 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 4) 83393 384 45354 := join (a:=83393) (n:=192) (m:=192) (z:=32298) (w:=13056) s93_94 s94_95
private theorem s92_95 : Sum (candidate 4) 83201 576 70100 := join (a:=83201) (n:=192) (m:=384) (z:=24746) (w:=45354) s92_93 s93_95
private theorem s90_95 : Sum (candidate 4) 82817 960 134879 := join (a:=82817) (n:=384) (m:=576) (z:=64779) (w:=70100) s90_92 s92_95
private theorem s85_95 : Sum (candidate 4) 81857 1920 431995 := join (a:=81857) (n:=960) (m:=960) (z:=297116) (w:=134879) s85_90 s90_95
private theorem s95_96 : Sum (candidate 4) 83777 192 13110 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 4) 83969 192 7096 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 4) 83777 384 20206 := join (a:=83777) (n:=192) (m:=192) (z:=13110) (w:=7096) s95_96 s96_97
private theorem s97_98 : Sum (candidate 4) 84161 192 5482 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 4) 84353 192 7408 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 4) 84545 192 (-5624) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 4) 84353 384 1784 := join (a:=84353) (n:=192) (m:=192) (z:=7408) (w:=(-5624)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 4) 84161 576 7266 := join (a:=84161) (n:=192) (m:=384) (z:=5482) (w:=1784) s97_98 s98_100
private theorem s95_100 : Sum (candidate 4) 83777 960 27472 := join (a:=83777) (n:=384) (m:=576) (z:=20206) (w:=7266) s95_97 s97_100
private theorem s100_101 : Sum (candidate 4) 84737 192 6557 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 4) 84929 192 (-1984) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 4) 85121 192 9230 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 4) 84929 384 7246 := join (a:=84929) (n:=192) (m:=192) (z:=(-1984)) (w:=9230) s101_102 s102_103
private theorem s100_103 : Sum (candidate 4) 84737 576 13803 := join (a:=84737) (n:=192) (m:=384) (z:=6557) (w:=7246) s100_101 s101_103
private theorem s103_104 : Sum (candidate 4) 85313 192 2398 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 4) 85505 192 2278 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 4) 85697 192 1852 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 4) 85505 384 4130 := join (a:=85505) (n:=192) (m:=192) (z:=2278) (w:=1852) s104_105 s105_106
private theorem s103_106 : Sum (candidate 4) 85313 576 6528 := join (a:=85313) (n:=192) (m:=384) (z:=2398) (w:=4130) s103_104 s104_106
private theorem s100_106 : Sum (candidate 4) 84737 1152 20331 := join (a:=84737) (n:=576) (m:=576) (z:=13803) (w:=6528) s100_103 s103_106
private theorem s95_106 : Sum (candidate 4) 83777 2112 47803 := join (a:=83777) (n:=960) (m:=1152) (z:=27472) (w:=20331) s95_100 s100_106
private theorem s85_106 : Sum (candidate 4) 81857 4032 479798 := join (a:=81857) (n:=1920) (m:=2112) (z:=431995) (w:=47803) s85_95 s95_106
private theorem s106_107 : Sum (candidate 4) 85889 192 (-13564) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 4) 86081 192 (-14359) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 4) 85889 384 (-27923) := join (a:=85889) (n:=192) (m:=192) (z:=(-13564)) (w:=(-14359)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 4) 86273 192 (-11602) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 4) 86465 192 (-16882) := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 4) 86657 192 (-20649) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 4) 86465 384 (-37531) := join (a:=86465) (n:=192) (m:=192) (z:=(-16882)) (w:=(-20649)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 4) 86273 576 (-49133) := join (a:=86273) (n:=192) (m:=384) (z:=(-11602)) (w:=(-37531)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 4) 85889 960 (-77056) := join (a:=85889) (n:=384) (m:=576) (z:=(-27923)) (w:=(-49133)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 4) 86849 192 (-38433) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 4) 87041 192 (-32798) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 4) 87233 192 (-35709) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 4) 87041 384 (-68507) := join (a:=87041) (n:=192) (m:=192) (z:=(-32798)) (w:=(-35709)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 4) 86849 576 (-106940) := join (a:=86849) (n:=192) (m:=384) (z:=(-38433)) (w:=(-68507)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 4) 87425 192 (-46448) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 4) 87617 192 (-52975) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 4) 87809 192 (-43766) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 4) 87617 384 (-96741) := join (a:=87617) (n:=192) (m:=192) (z:=(-52975)) (w:=(-43766)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 4) 87425 576 (-143189) := join (a:=87425) (n:=192) (m:=384) (z:=(-46448)) (w:=(-96741)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 4) 86849 1152 (-250129) := join (a:=86849) (n:=576) (m:=576) (z:=(-106940)) (w:=(-143189)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 4) 85889 2112 (-327185) := join (a:=85889) (n:=960) (m:=1152) (z:=(-77056)) (w:=(-250129)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 4) 88001 192 (-30866) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 4) 88193 192 (-11104) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 4) 88001 384 (-41970) := join (a:=88001) (n:=192) (m:=192) (z:=(-30866)) (w:=(-11104)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 4) 88385 192 (-1866) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 4) 88577 192 2885 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 4) 88769 192 15492 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 4) 88577 384 18377 := join (a:=88577) (n:=192) (m:=192) (z:=2885) (w:=15492) s120_121 s121_122
private theorem s119_122 : Sum (candidate 4) 88385 576 16511 := join (a:=88385) (n:=192) (m:=384) (z:=(-1866)) (w:=18377) s119_120 s120_122
private theorem s117_122 : Sum (candidate 4) 88001 960 (-25459) := join (a:=88001) (n:=384) (m:=576) (z:=(-41970)) (w:=16511) s117_119 s119_122
private theorem s122_123 : Sum (candidate 4) 88961 192 37464 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 4) 89153 192 54908 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 4) 89345 192 38652 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 4) 89153 384 93560 := join (a:=89153) (n:=192) (m:=192) (z:=54908) (w:=38652) s123_124 s124_125
private theorem s122_125 : Sum (candidate 4) 88961 576 131024 := join (a:=88961) (n:=192) (m:=384) (z:=37464) (w:=93560) s122_123 s123_125
private theorem s125_126 : Sum (candidate 4) 89537 192 22380 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 4) 89729 192 31019 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 4) 89921 192 32465 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 4) 89729 384 63484 := join (a:=89729) (n:=192) (m:=192) (z:=31019) (w:=32465) s126_127 s127_128
private theorem s125_128 : Sum (candidate 4) 89537 576 85864 := join (a:=89537) (n:=192) (m:=384) (z:=22380) (w:=63484) s125_126 s126_128
private theorem s122_128 : Sum (candidate 4) 88961 1152 216888 := join (a:=88961) (n:=576) (m:=576) (z:=131024) (w:=85864) s122_125 s125_128
private theorem s117_128 : Sum (candidate 4) 88001 2112 191429 := join (a:=88001) (n:=960) (m:=1152) (z:=(-25459)) (w:=216888) s117_122 s122_128
private theorem s106_128 : Sum (candidate 4) 85889 4224 (-135756) := join (a:=85889) (n:=2112) (m:=2112) (z:=(-327185)) (w:=191429) s106_117 s117_128
private theorem s85_128 : Sum (candidate 4) 81857 8256 344042 := join (a:=81857) (n:=4032) (m:=4224) (z:=479798) (w:=(-135756)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 4) 90113 192 30261 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 4) 90305 192 28201 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 4) 90113 384 58462 := join (a:=90113) (n:=192) (m:=192) (z:=30261) (w:=28201) s128_129 s129_130
private theorem s130_131 : Sum (candidate 4) 90497 192 29903 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 4) 90689 192 22943 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 4) 90881 192 17073 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 4) 90689 384 40016 := join (a:=90689) (n:=192) (m:=192) (z:=22943) (w:=17073) s131_132 s132_133
private theorem s130_133 : Sum (candidate 4) 90497 576 69919 := join (a:=90497) (n:=192) (m:=384) (z:=29903) (w:=40016) s130_131 s131_133
private theorem s128_133 : Sum (candidate 4) 90113 960 128381 := join (a:=90113) (n:=384) (m:=576) (z:=58462) (w:=69919) s128_130 s130_133
private theorem s133_134 : Sum (candidate 4) 91073 192 7453 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 4) 91265 192 14057 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 4) 91073 384 21510 := join (a:=91073) (n:=192) (m:=192) (z:=7453) (w:=14057) s133_134 s134_135
private theorem s135_136 : Sum (candidate 4) 91457 192 6798 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 4) 91649 192 (-3459) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 4) 91841 192 (-14661) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 4) 91649 384 (-18120) := join (a:=91649) (n:=192) (m:=192) (z:=(-3459)) (w:=(-14661)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 4) 91457 576 (-11322) := join (a:=91457) (n:=192) (m:=384) (z:=6798) (w:=(-18120)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 4) 91073 960 10188 := join (a:=91073) (n:=384) (m:=576) (z:=21510) (w:=(-11322)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 4) 90113 1920 138569 := join (a:=90113) (n:=960) (m:=960) (z:=128381) (w:=10188) s128_133 s133_138
private theorem s138_139 : Sum (candidate 4) 92033 192 (-11321) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 4) 92225 192 (-4868) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 4) 92033 384 (-16189) := join (a:=92033) (n:=192) (m:=192) (z:=(-11321)) (w:=(-4868)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 4) 92417 192 8578 := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 4) 92609 192 19510 := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 4) 92801 192 25614 := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 4) 92609 384 45124 := join (a:=92609) (n:=192) (m:=192) (z:=19510) (w:=25614) s141_142 s142_143
private theorem s140_143 : Sum (candidate 4) 92417 576 53702 := join (a:=92417) (n:=192) (m:=384) (z:=8578) (w:=45124) s140_141 s141_143
private theorem s138_143 : Sum (candidate 4) 92033 960 37513 := join (a:=92033) (n:=384) (m:=576) (z:=(-16189)) (w:=53702) s138_140 s140_143
private theorem s143_144 : Sum (candidate 4) 92993 192 25926 := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 4) 93185 192 16693 := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 4) 93377 192 15235 := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 4) 93185 384 31928 := join (a:=93185) (n:=192) (m:=192) (z:=16693) (w:=15235) s144_145 s145_146
private theorem s143_146 : Sum (candidate 4) 92993 576 57854 := join (a:=92993) (n:=192) (m:=384) (z:=25926) (w:=31928) s143_144 s144_146
private theorem s146_147 : Sum (candidate 4) 93569 192 8228 := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 4) 93761 192 (-1816) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 4) 93953 192 6743 := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 4) 93761 384 4927 := join (a:=93761) (n:=192) (m:=192) (z:=(-1816)) (w:=6743) s147_148 s148_149
private theorem s146_149 : Sum (candidate 4) 93569 576 13155 := join (a:=93569) (n:=192) (m:=384) (z:=8228) (w:=4927) s146_147 s147_149
private theorem s143_149 : Sum (candidate 4) 92993 1152 71009 := join (a:=92993) (n:=576) (m:=576) (z:=57854) (w:=13155) s143_146 s146_149
private theorem s138_149 : Sum (candidate 4) 92033 2112 108522 := join (a:=92033) (n:=960) (m:=1152) (z:=37513) (w:=71009) s138_143 s143_149
private theorem s128_149 : Sum (candidate 4) 90113 4032 247091 := join (a:=90113) (n:=1920) (m:=2112) (z:=138569) (w:=108522) s128_138 s138_149
private theorem s149_150 : Sum (candidate 4) 94145 192 25323 := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 4) 94337 192 31521 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 4) 94145 384 56844 := join (a:=94145) (n:=192) (m:=192) (z:=25323) (w:=31521) s149_150 s150_151
private theorem s151_152 : Sum (candidate 4) 94529 192 37696 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 4) 94721 192 41538 := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 4) 94913 192 41545 := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 4) 94721 384 83083 := join (a:=94721) (n:=192) (m:=192) (z:=41538) (w:=41545) s152_153 s153_154
private theorem s151_154 : Sum (candidate 4) 94529 576 120779 := join (a:=94529) (n:=192) (m:=384) (z:=37696) (w:=83083) s151_152 s152_154
private theorem s149_154 : Sum (candidate 4) 94145 960 177623 := join (a:=94145) (n:=384) (m:=576) (z:=56844) (w:=120779) s149_151 s151_154
private theorem s154_155 : Sum (candidate 4) 95105 192 37290 := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 4) 95297 192 32571 := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 4) 95489 192 31036 := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 4) 95297 384 63607 := join (a:=95297) (n:=192) (m:=192) (z:=32571) (w:=31036) s155_156 s156_157
private theorem s154_157 : Sum (candidate 4) 95105 576 100897 := join (a:=95105) (n:=192) (m:=384) (z:=37290) (w:=63607) s154_155 s155_157
private theorem s157_158 : Sum (candidate 4) 95681 192 43744 := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 4) 95873 192 35900 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 4) 96065 192 33972 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 4) 95873 384 69872 := join (a:=95873) (n:=192) (m:=192) (z:=35900) (w:=33972) s158_159 s159_160
private theorem s157_160 : Sum (candidate 4) 95681 576 113616 := join (a:=95681) (n:=192) (m:=384) (z:=43744) (w:=69872) s157_158 s158_160
private theorem s154_160 : Sum (candidate 4) 95105 1152 214513 := join (a:=95105) (n:=576) (m:=576) (z:=100897) (w:=113616) s154_157 s157_160
private theorem s149_160 : Sum (candidate 4) 94145 2112 392136 := join (a:=94145) (n:=960) (m:=1152) (z:=177623) (w:=214513) s149_154 s154_160
private theorem s160_161 : Sum (candidate 4) 96257 192 34918 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 4) 96449 192 41314 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 4) 96257 384 76232 := join (a:=96257) (n:=192) (m:=192) (z:=34918) (w:=41314) s160_161 s161_162
private theorem s162_163 : Sum (candidate 4) 96641 192 43361 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 4) 96833 192 41846 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 4) 97025 192 51614 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 4) 96833 384 93460 := join (a:=96833) (n:=192) (m:=192) (z:=41846) (w:=51614) s163_164 s164_165
private theorem s162_165 : Sum (candidate 4) 96641 576 136821 := join (a:=96641) (n:=192) (m:=384) (z:=43361) (w:=93460) s162_163 s163_165
private theorem s160_165 : Sum (candidate 4) 96257 960 213053 := join (a:=96257) (n:=384) (m:=576) (z:=76232) (w:=136821) s160_162 s162_165
private theorem s165_166 : Sum (candidate 4) 97217 192 54108 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 4) 97409 192 54217 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 4) 97601 192 63621 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 4) 97409 384 117838 := join (a:=97409) (n:=192) (m:=192) (z:=54217) (w:=63621) s166_167 s167_168
private theorem s165_168 : Sum (candidate 4) 97217 576 171946 := join (a:=97217) (n:=192) (m:=384) (z:=54108) (w:=117838) s165_166 s166_168
private theorem s168_169 : Sum (candidate 4) 97793 192 64813 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 4) 97985 192 75377 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 4) 98177 128 51281 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 4) 97985 320 126658 := join (a:=97985) (n:=192) (m:=128) (z:=75377) (w:=51281) s169_170 s170_171
private theorem s168_171 : Sum (candidate 4) 97793 512 191471 := join (a:=97793) (n:=192) (m:=320) (z:=64813) (w:=126658) s168_169 s169_171
private theorem s165_171 : Sum (candidate 4) 97217 1088 363417 := join (a:=97217) (n:=576) (m:=512) (z:=171946) (w:=191471) s165_168 s168_171
private theorem s160_171 : Sum (candidate 4) 96257 2048 576470 := join (a:=96257) (n:=960) (m:=1088) (z:=213053) (w:=363417) s160_165 s165_171
private theorem s149_171 : Sum (candidate 4) 94145 4160 968606 := join (a:=94145) (n:=2112) (m:=2048) (z:=392136) (w:=576470) s149_160 s160_171
private theorem s128_171 : Sum (candidate 4) 90113 8192 1215697 := join (a:=90113) (n:=4032) (m:=4160) (z:=247091) (w:=968606) s128_149 s149_171
private theorem s85_171 : Sum (candidate 4) 81857 16448 1559739 := join (a:=81857) (n:=8256) (m:=8192) (z:=344042) (w:=1215697) s85_128 s128_171
private theorem s0_171 : Sum (candidate 4) 65537 32768 (-971353) := join (a:=65537) (n:=16320) (m:=16448) (z:=(-2531092)) (w:=1559739) s0_85 s85_171
public theorem bound : Sum (candidate 4) 65537 32768 (-971353) := s0_171
end ButheNumeric.Rect.RectHead4Part02
