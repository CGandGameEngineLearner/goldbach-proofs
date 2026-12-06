module
public import RectOps
namespace ButheNumeric.Rect.RectHead9Part02
private theorem s0_1 : Sum (candidate 9) 65537 192 39966 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 9) 65729 192 35391 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 9) 65537 384 75357 := join (a:=65537) (n:=192) (m:=192) (z:=39966) (w:=35391) s0_1 s1_2
private theorem s2_3 : Sum (candidate 9) 65921 192 28451 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 9) 66113 192 18946 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 9) 66305 192 25377 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 9) 66113 384 44323 := join (a:=66113) (n:=192) (m:=192) (z:=18946) (w:=25377) s3_4 s4_5
private theorem s2_5 : Sum (candidate 9) 65921 576 72774 := join (a:=65921) (n:=192) (m:=384) (z:=28451) (w:=44323) s2_3 s3_5
private theorem s0_5 : Sum (candidate 9) 65537 960 148131 := join (a:=65537) (n:=384) (m:=576) (z:=75357) (w:=72774) s0_2 s2_5
private theorem s5_6 : Sum (candidate 9) 66497 192 26979 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 9) 66689 192 32425 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 9) 66497 384 59404 := join (a:=66497) (n:=192) (m:=192) (z:=26979) (w:=32425) s5_6 s6_7
private theorem s7_8 : Sum (candidate 9) 66881 192 28838 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 9) 67073 192 41375 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 9) 67265 192 39736 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 9) 67073 384 81111 := join (a:=67073) (n:=192) (m:=192) (z:=41375) (w:=39736) s8_9 s9_10
private theorem s7_10 : Sum (candidate 9) 66881 576 109949 := join (a:=66881) (n:=192) (m:=384) (z:=28838) (w:=81111) s7_8 s8_10
private theorem s5_10 : Sum (candidate 9) 66497 960 169353 := join (a:=66497) (n:=384) (m:=576) (z:=59404) (w:=109949) s5_7 s7_10
private theorem s0_10 : Sum (candidate 9) 65537 1920 317484 := join (a:=65537) (n:=960) (m:=960) (z:=148131) (w:=169353) s0_5 s5_10
private theorem s10_11 : Sum (candidate 9) 67457 192 34407 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 9) 67649 192 24398 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 9) 67457 384 58805 := join (a:=67457) (n:=192) (m:=192) (z:=34407) (w:=24398) s10_11 s11_12
private theorem s12_13 : Sum (candidate 9) 67841 192 11802 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 9) 68033 192 25257 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 9) 68225 192 35044 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 9) 68033 384 60301 := join (a:=68033) (n:=192) (m:=192) (z:=25257) (w:=35044) s13_14 s14_15
private theorem s12_15 : Sum (candidate 9) 67841 576 72103 := join (a:=67841) (n:=192) (m:=384) (z:=11802) (w:=60301) s12_13 s13_15
private theorem s10_15 : Sum (candidate 9) 67457 960 130908 := join (a:=67457) (n:=384) (m:=576) (z:=58805) (w:=72103) s10_12 s12_15
private theorem s15_16 : Sum (candidate 9) 68417 192 37707 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 9) 68609 192 36183 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 9) 68801 192 37420 := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 9) 68609 384 73603 := join (a:=68609) (n:=192) (m:=192) (z:=36183) (w:=37420) s16_17 s17_18
private theorem s15_18 : Sum (candidate 9) 68417 576 111310 := join (a:=68417) (n:=192) (m:=384) (z:=37707) (w:=73603) s15_16 s16_18
private theorem s18_19 : Sum (candidate 9) 68993 192 23518 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 9) 69185 192 30140 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 9) 69377 192 31313 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 9) 69185 384 61453 := join (a:=69185) (n:=192) (m:=192) (z:=30140) (w:=31313) s19_20 s20_21
private theorem s18_21 : Sum (candidate 9) 68993 576 84971 := join (a:=68993) (n:=192) (m:=384) (z:=23518) (w:=61453) s18_19 s19_21
private theorem s15_21 : Sum (candidate 9) 68417 1152 196281 := join (a:=68417) (n:=576) (m:=576) (z:=111310) (w:=84971) s15_18 s18_21
private theorem s10_21 : Sum (candidate 9) 67457 2112 327189 := join (a:=67457) (n:=960) (m:=1152) (z:=130908) (w:=196281) s10_15 s15_21
private theorem s0_21 : Sum (candidate 9) 65537 4032 644673 := join (a:=65537) (n:=1920) (m:=2112) (z:=317484) (w:=327189) s0_10 s10_21
private theorem s21_22 : Sum (candidate 9) 69569 192 33027 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 9) 69761 192 29509 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 9) 69569 384 62536 := join (a:=69569) (n:=192) (m:=192) (z:=33027) (w:=29509) s21_22 s22_23
private theorem s23_24 : Sum (candidate 9) 69953 192 17313 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 9) 70145 192 16074 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 9) 70337 192 5661 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 9) 70145 384 21735 := join (a:=70145) (n:=192) (m:=192) (z:=16074) (w:=5661) s24_25 s25_26
private theorem s23_26 : Sum (candidate 9) 69953 576 39048 := join (a:=69953) (n:=192) (m:=384) (z:=17313) (w:=21735) s23_24 s24_26
private theorem s21_26 : Sum (candidate 9) 69569 960 101584 := join (a:=69569) (n:=384) (m:=576) (z:=62536) (w:=39048) s21_23 s23_26
private theorem s26_27 : Sum (candidate 9) 70529 192 (-1041) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 9) 70721 192 3350 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 9) 70529 384 2309 := join (a:=70529) (n:=192) (m:=192) (z:=(-1041)) (w:=3350) s26_27 s27_28
private theorem s28_29 : Sum (candidate 9) 70913 192 (-888) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 9) 71105 192 (-8845) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 9) 71297 192 (-12182) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 9) 71105 384 (-21027) := join (a:=71105) (n:=192) (m:=192) (z:=(-8845)) (w:=(-12182)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 9) 70913 576 (-21915) := join (a:=70913) (n:=192) (m:=384) (z:=(-888)) (w:=(-21027)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 9) 70529 960 (-19606) := join (a:=70529) (n:=384) (m:=576) (z:=2309) (w:=(-21915)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 9) 69569 1920 81978 := join (a:=69569) (n:=960) (m:=960) (z:=101584) (w:=(-19606)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 9) 71489 192 (-16686) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 9) 71681 192 (-22617) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 9) 71489 384 (-39303) := join (a:=71489) (n:=192) (m:=192) (z:=(-16686)) (w:=(-22617)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 9) 71873 192 (-24274) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 9) 72065 192 (-31317) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 9) 72257 192 (-33546) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 9) 72065 384 (-64863) := join (a:=72065) (n:=192) (m:=192) (z:=(-31317)) (w:=(-33546)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 9) 71873 576 (-89137) := join (a:=71873) (n:=192) (m:=384) (z:=(-24274)) (w:=(-64863)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 9) 71489 960 (-128440) := join (a:=71489) (n:=384) (m:=576) (z:=(-39303)) (w:=(-89137)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 9) 72449 192 (-38040) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 9) 72641 192 (-48226) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 9) 72833 192 (-49401) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 9) 72641 384 (-97627) := join (a:=72641) (n:=192) (m:=192) (z:=(-48226)) (w:=(-49401)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 9) 72449 576 (-135667) := join (a:=72449) (n:=192) (m:=384) (z:=(-38040)) (w:=(-97627)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 9) 73025 192 (-57804) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 9) 73217 192 (-62062) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 9) 73409 192 (-62800) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 9) 73217 384 (-124862) := join (a:=73217) (n:=192) (m:=192) (z:=(-62062)) (w:=(-62800)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 9) 73025 576 (-182666) := join (a:=73025) (n:=192) (m:=384) (z:=(-57804)) (w:=(-124862)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 9) 72449 1152 (-318333) := join (a:=72449) (n:=576) (m:=576) (z:=(-135667)) (w:=(-182666)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 9) 71489 2112 (-446773) := join (a:=71489) (n:=960) (m:=1152) (z:=(-128440)) (w:=(-318333)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 9) 69569 4032 (-364795) := join (a:=69569) (n:=1920) (m:=2112) (z:=81978) (w:=(-446773)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 9) 65537 8064 279878 := join (a:=65537) (n:=4032) (m:=4032) (z:=644673) (w:=(-364795)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 9) 73601 192 (-60023) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 9) 73793 192 (-57607) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 9) 73601 384 (-117630) := join (a:=73601) (n:=192) (m:=192) (z:=(-60023)) (w:=(-57607)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 9) 73985 192 (-62056) := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 9) 74177 192 (-67810) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 9) 74369 192 (-51978) := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 9) 74177 384 (-119788) := join (a:=74177) (n:=192) (m:=192) (z:=(-67810)) (w:=(-51978)) s45_46 s46_47
private theorem s44_47 : Sum (candidate 9) 73985 576 (-181844) := join (a:=73985) (n:=192) (m:=384) (z:=(-62056)) (w:=(-119788)) s44_45 s45_47
private theorem s42_47 : Sum (candidate 9) 73601 960 (-299474) := join (a:=73601) (n:=384) (m:=576) (z:=(-117630)) (w:=(-181844)) s42_44 s44_47
private theorem s47_48 : Sum (candidate 9) 74561 192 (-32394) := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 9) 74753 192 (-23645) := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 9) 74561 384 (-56039) := join (a:=74561) (n:=192) (m:=192) (z:=(-32394)) (w:=(-23645)) s47_48 s48_49
private theorem s49_50 : Sum (candidate 9) 74945 192 (-19375) := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 9) 75137 192 (-9441) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 9) 75329 192 (-7473) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 9) 75137 384 (-16914) := join (a:=75137) (n:=192) (m:=192) (z:=(-9441)) (w:=(-7473)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 9) 74945 576 (-36289) := join (a:=74945) (n:=192) (m:=384) (z:=(-19375)) (w:=(-16914)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 9) 74561 960 (-92328) := join (a:=74561) (n:=384) (m:=576) (z:=(-56039)) (w:=(-36289)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 9) 73601 1920 (-391802) := join (a:=73601) (n:=960) (m:=960) (z:=(-299474)) (w:=(-92328)) s42_47 s47_52
private theorem s52_53 : Sum (candidate 9) 75521 192 (-10971) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 9) 75713 192 (-14738) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 9) 75521 384 (-25709) := join (a:=75521) (n:=192) (m:=192) (z:=(-10971)) (w:=(-14738)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 9) 75905 192 (-14772) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 9) 76097 192 (-18405) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 9) 76289 192 (-10356) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 9) 76097 384 (-28761) := join (a:=76097) (n:=192) (m:=192) (z:=(-18405)) (w:=(-10356)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 9) 75905 576 (-43533) := join (a:=75905) (n:=192) (m:=384) (z:=(-14772)) (w:=(-28761)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 9) 75521 960 (-69242) := join (a:=75521) (n:=384) (m:=576) (z:=(-25709)) (w:=(-43533)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 9) 76481 192 (-2885) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 9) 76673 192 (-8390) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 9) 76865 192 (-12195) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 9) 76673 384 (-20585) := join (a:=76673) (n:=192) (m:=192) (z:=(-8390)) (w:=(-12195)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 9) 76481 576 (-23470) := join (a:=76481) (n:=192) (m:=384) (z:=(-2885)) (w:=(-20585)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 9) 77057 192 (-18094) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 9) 77249 192 (-11980) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 9) 77441 192 (-6371) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 9) 77249 384 (-18351) := join (a:=77249) (n:=192) (m:=192) (z:=(-11980)) (w:=(-6371)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 9) 77057 576 (-36445) := join (a:=77057) (n:=192) (m:=384) (z:=(-18094)) (w:=(-18351)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 9) 76481 1152 (-59915) := join (a:=76481) (n:=576) (m:=576) (z:=(-23470)) (w:=(-36445)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 9) 75521 2112 (-129157) := join (a:=75521) (n:=960) (m:=1152) (z:=(-69242)) (w:=(-59915)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 9) 73601 4032 (-520959) := join (a:=73601) (n:=1920) (m:=2112) (z:=(-391802)) (w:=(-129157)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 9) 77633 192 6198 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 9) 77825 192 10424 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 9) 77633 384 16622 := join (a:=77633) (n:=192) (m:=192) (z:=6198) (w:=10424) s63_64 s64_65
private theorem s65_66 : Sum (candidate 9) 78017 192 7682 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 9) 78209 192 (-4624) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 9) 78401 192 (-7983) := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 9) 78209 384 (-12607) := join (a:=78209) (n:=192) (m:=192) (z:=(-4624)) (w:=(-7983)) s66_67 s67_68
private theorem s65_68 : Sum (candidate 9) 78017 576 (-4925) := join (a:=78017) (n:=192) (m:=384) (z:=7682) (w:=(-12607)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 9) 77633 960 11697 := join (a:=77633) (n:=384) (m:=576) (z:=16622) (w:=(-4925)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 9) 78593 192 (-23014) := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 9) 78785 192 (-31014) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 9) 78977 192 (-34717) := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 9) 78785 384 (-65731) := join (a:=78785) (n:=192) (m:=192) (z:=(-31014)) (w:=(-34717)) s69_70 s70_71
private theorem s68_71 : Sum (candidate 9) 78593 576 (-88745) := join (a:=78593) (n:=192) (m:=384) (z:=(-23014)) (w:=(-65731)) s68_69 s69_71
private theorem s71_72 : Sum (candidate 9) 79169 192 (-40195) := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 9) 79361 192 (-35752) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 9) 79553 192 (-18021) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 9) 79361 384 (-53773) := join (a:=79361) (n:=192) (m:=192) (z:=(-35752)) (w:=(-18021)) s72_73 s73_74
private theorem s71_74 : Sum (candidate 9) 79169 576 (-93968) := join (a:=79169) (n:=192) (m:=384) (z:=(-40195)) (w:=(-53773)) s71_72 s72_74
private theorem s68_74 : Sum (candidate 9) 78593 1152 (-182713) := join (a:=78593) (n:=576) (m:=576) (z:=(-88745)) (w:=(-93968)) s68_71 s71_74
private theorem s63_74 : Sum (candidate 9) 77633 2112 (-171016) := join (a:=77633) (n:=960) (m:=1152) (z:=11697) (w:=(-182713)) s63_68 s68_74
private theorem s74_75 : Sum (candidate 9) 79745 192 (-18524) := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 9) 79937 192 (-22381) := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 9) 79745 384 (-40905) := join (a:=79745) (n:=192) (m:=192) (z:=(-18524)) (w:=(-22381)) s74_75 s75_76
private theorem s76_77 : Sum (candidate 9) 80129 192 (-18002) := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 9) 80321 192 (-22724) := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 9) 80513 192 (-11942) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 9) 80321 384 (-34666) := join (a:=80321) (n:=192) (m:=192) (z:=(-22724)) (w:=(-11942)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 9) 80129 576 (-52668) := join (a:=80129) (n:=192) (m:=384) (z:=(-18002)) (w:=(-34666)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 9) 79745 960 (-93573) := join (a:=79745) (n:=384) (m:=576) (z:=(-40905)) (w:=(-52668)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 9) 80705 192 (-7659) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 9) 80897 192 (-2881) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 9) 81089 192 (-532) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 9) 80897 384 (-3413) := join (a:=80897) (n:=192) (m:=192) (z:=(-2881)) (w:=(-532)) s80_81 s81_82
private theorem s79_82 : Sum (candidate 9) 80705 576 (-11072) := join (a:=80705) (n:=192) (m:=384) (z:=(-7659)) (w:=(-3413)) s79_80 s80_82
private theorem s82_83 : Sum (candidate 9) 81281 192 1976 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 9) 81473 192 497 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 9) 81665 192 222 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 9) 81473 384 719 := join (a:=81473) (n:=192) (m:=192) (z:=497) (w:=222) s83_84 s84_85
private theorem s82_85 : Sum (candidate 9) 81281 576 2695 := join (a:=81281) (n:=192) (m:=384) (z:=1976) (w:=719) s82_83 s83_85
private theorem s79_85 : Sum (candidate 9) 80705 1152 (-8377) := join (a:=80705) (n:=576) (m:=576) (z:=(-11072)) (w:=2695) s79_82 s82_85
private theorem s74_85 : Sum (candidate 9) 79745 2112 (-101950) := join (a:=79745) (n:=960) (m:=1152) (z:=(-93573)) (w:=(-8377)) s74_79 s79_85
private theorem s63_85 : Sum (candidate 9) 77633 4224 (-272966) := join (a:=77633) (n:=2112) (m:=2112) (z:=(-171016)) (w:=(-101950)) s63_74 s74_85
private theorem s42_85 : Sum (candidate 9) 73601 8256 (-793925) := join (a:=73601) (n:=4032) (m:=4224) (z:=(-520959)) (w:=(-272966)) s42_63 s63_85
private theorem s0_85 : Sum (candidate 9) 65537 16320 (-514047) := join (a:=65537) (n:=8064) (m:=8256) (z:=279878) (w:=(-793925)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 9) 81857 192 (-3823) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 9) 82049 192 (-2761) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 9) 81857 384 (-6584) := join (a:=81857) (n:=192) (m:=192) (z:=(-3823)) (w:=(-2761)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 9) 82241 192 (-9824) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 9) 82433 192 (-18184) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 9) 82625 192 (-21033) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 9) 82433 384 (-39217) := join (a:=82433) (n:=192) (m:=192) (z:=(-18184)) (w:=(-21033)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 9) 82241 576 (-49041) := join (a:=82241) (n:=192) (m:=384) (z:=(-9824)) (w:=(-39217)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 9) 81857 960 (-55625) := join (a:=81857) (n:=384) (m:=576) (z:=(-6584)) (w:=(-49041)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 9) 82817 192 (-10993) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 9) 83009 192 (-5437) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 9) 82817 384 (-16430) := join (a:=82817) (n:=192) (m:=192) (z:=(-10993)) (w:=(-5437)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 9) 83201 192 (-4876) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 9) 83393 192 (-2610) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 9) 83585 192 (-18746) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 9) 83393 384 (-21356) := join (a:=83393) (n:=192) (m:=192) (z:=(-2610)) (w:=(-18746)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 9) 83201 576 (-26232) := join (a:=83201) (n:=192) (m:=384) (z:=(-4876)) (w:=(-21356)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 9) 82817 960 (-42662) := join (a:=82817) (n:=384) (m:=576) (z:=(-16430)) (w:=(-26232)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 9) 81857 1920 (-98287) := join (a:=81857) (n:=960) (m:=960) (z:=(-55625)) (w:=(-42662)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 9) 83777 192 (-27468) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 9) 83969 192 (-17971) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 9) 83777 384 (-45439) := join (a:=83777) (n:=192) (m:=192) (z:=(-27468)) (w:=(-17971)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 9) 84161 192 (-24904) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 9) 84353 192 (-22849) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 9) 84545 192 (-15268) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 9) 84353 384 (-38117) := join (a:=84353) (n:=192) (m:=192) (z:=(-22849)) (w:=(-15268)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 9) 84161 576 (-63021) := join (a:=84161) (n:=192) (m:=384) (z:=(-24904)) (w:=(-38117)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 9) 83777 960 (-108460) := join (a:=83777) (n:=384) (m:=576) (z:=(-45439)) (w:=(-63021)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 9) 84737 192 (-16710) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 9) 84929 192 (-18425) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 9) 85121 192 (-22780) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 9) 84929 384 (-41205) := join (a:=84929) (n:=192) (m:=192) (z:=(-18425)) (w:=(-22780)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 9) 84737 576 (-57915) := join (a:=84737) (n:=192) (m:=384) (z:=(-16710)) (w:=(-41205)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 9) 85313 192 (-17731) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 9) 85505 192 (-23501) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 9) 85697 192 (-24629) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 9) 85505 384 (-48130) := join (a:=85505) (n:=192) (m:=192) (z:=(-23501)) (w:=(-24629)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 9) 85313 576 (-65861) := join (a:=85313) (n:=192) (m:=384) (z:=(-17731)) (w:=(-48130)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 9) 84737 1152 (-123776) := join (a:=84737) (n:=576) (m:=576) (z:=(-57915)) (w:=(-65861)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 9) 83777 2112 (-232236) := join (a:=83777) (n:=960) (m:=1152) (z:=(-108460)) (w:=(-123776)) s95_100 s100_106
private theorem s85_106 : Sum (candidate 9) 81857 4032 (-330523) := join (a:=81857) (n:=1920) (m:=2112) (z:=(-98287)) (w:=(-232236)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 9) 85889 192 (-33963) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 9) 86081 192 (-34752) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 9) 85889 384 (-68715) := join (a:=85889) (n:=192) (m:=192) (z:=(-33963)) (w:=(-34752)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 9) 86273 192 (-39862) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 9) 86465 192 (-32321) := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 9) 86657 192 (-30909) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 9) 86465 384 (-63230) := join (a:=86465) (n:=192) (m:=192) (z:=(-32321)) (w:=(-30909)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 9) 86273 576 (-103092) := join (a:=86273) (n:=192) (m:=384) (z:=(-39862)) (w:=(-63230)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 9) 85889 960 (-171807) := join (a:=85889) (n:=384) (m:=576) (z:=(-68715)) (w:=(-103092)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 9) 86849 192 (-24278) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 9) 87041 192 (-24514) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 9) 87233 192 (-32585) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 9) 87041 384 (-57099) := join (a:=87041) (n:=192) (m:=192) (z:=(-24514)) (w:=(-32585)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 9) 86849 576 (-81377) := join (a:=86849) (n:=192) (m:=384) (z:=(-24278)) (w:=(-57099)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 9) 87425 192 (-37897) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 9) 87617 192 (-36882) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 9) 87809 192 (-26368) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 9) 87617 384 (-63250) := join (a:=87617) (n:=192) (m:=192) (z:=(-36882)) (w:=(-26368)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 9) 87425 576 (-101147) := join (a:=87425) (n:=192) (m:=384) (z:=(-37897)) (w:=(-63250)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 9) 86849 1152 (-182524) := join (a:=86849) (n:=576) (m:=576) (z:=(-81377)) (w:=(-101147)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 9) 85889 2112 (-354331) := join (a:=85889) (n:=960) (m:=1152) (z:=(-171807)) (w:=(-182524)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 9) 88001 192 (-26796) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 9) 88193 192 (-17073) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 9) 88001 384 (-43869) := join (a:=88001) (n:=192) (m:=192) (z:=(-26796)) (w:=(-17073)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 9) 88385 192 (-12294) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 9) 88577 192 (-8709) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 9) 88769 192 (-3398) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 9) 88577 384 (-12107) := join (a:=88577) (n:=192) (m:=192) (z:=(-8709)) (w:=(-3398)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 9) 88385 576 (-24401) := join (a:=88385) (n:=192) (m:=384) (z:=(-12294)) (w:=(-12107)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 9) 88001 960 (-68270) := join (a:=88001) (n:=384) (m:=576) (z:=(-43869)) (w:=(-24401)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 9) 88961 192 718 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 9) 89153 192 8735 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 9) 89345 192 10291 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 9) 89153 384 19026 := join (a:=89153) (n:=192) (m:=192) (z:=8735) (w:=10291) s123_124 s124_125
private theorem s122_125 : Sum (candidate 9) 88961 576 19744 := join (a:=88961) (n:=192) (m:=384) (z:=718) (w:=19026) s122_123 s123_125
private theorem s125_126 : Sum (candidate 9) 89537 192 8100 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 9) 89729 192 13513 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 9) 89921 192 390 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 9) 89729 384 13903 := join (a:=89729) (n:=192) (m:=192) (z:=13513) (w:=390) s126_127 s127_128
private theorem s125_128 : Sum (candidate 9) 89537 576 22003 := join (a:=89537) (n:=192) (m:=384) (z:=8100) (w:=13903) s125_126 s126_128
private theorem s122_128 : Sum (candidate 9) 88961 1152 41747 := join (a:=88961) (n:=576) (m:=576) (z:=19744) (w:=22003) s122_125 s125_128
private theorem s117_128 : Sum (candidate 9) 88001 2112 (-26523) := join (a:=88001) (n:=960) (m:=1152) (z:=(-68270)) (w:=41747) s117_122 s122_128
private theorem s106_128 : Sum (candidate 9) 85889 4224 (-380854) := join (a:=85889) (n:=2112) (m:=2112) (z:=(-354331)) (w:=(-26523)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 9) 81857 8256 (-711377) := join (a:=81857) (n:=4032) (m:=4224) (z:=(-330523)) (w:=(-380854)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 9) 90113 192 (-15803) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 9) 90305 192 (-10923) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 9) 90113 384 (-26726) := join (a:=90113) (n:=192) (m:=192) (z:=(-15803)) (w:=(-10923)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 9) 90497 192 (-16176) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 9) 90689 192 (-9488) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 9) 90881 192 (-19626) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 9) 90689 384 (-29114) := join (a:=90689) (n:=192) (m:=192) (z:=(-9488)) (w:=(-19626)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 9) 90497 576 (-45290) := join (a:=90497) (n:=192) (m:=384) (z:=(-16176)) (w:=(-29114)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 9) 90113 960 (-72016) := join (a:=90113) (n:=384) (m:=576) (z:=(-26726)) (w:=(-45290)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 9) 91073 192 (-19536) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 9) 91265 192 (-19311) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 9) 91073 384 (-38847) := join (a:=91073) (n:=192) (m:=192) (z:=(-19536)) (w:=(-19311)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 9) 91457 192 (-11331) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 9) 91649 192 (-6751) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 9) 91841 192 (-3090) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 9) 91649 384 (-9841) := join (a:=91649) (n:=192) (m:=192) (z:=(-6751)) (w:=(-3090)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 9) 91457 576 (-21172) := join (a:=91457) (n:=192) (m:=384) (z:=(-11331)) (w:=(-9841)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 9) 91073 960 (-60019) := join (a:=91073) (n:=384) (m:=576) (z:=(-38847)) (w:=(-21172)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 9) 90113 1920 (-132035) := join (a:=90113) (n:=960) (m:=960) (z:=(-72016)) (w:=(-60019)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 9) 92033 192 (-10538) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 9) 92225 192 (-22569) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 9) 92033 384 (-33107) := join (a:=92033) (n:=192) (m:=192) (z:=(-10538)) (w:=(-22569)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 9) 92417 192 (-23680) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 9) 92609 192 (-28852) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 9) 92801 192 (-27752) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 9) 92609 384 (-56604) := join (a:=92609) (n:=192) (m:=192) (z:=(-28852)) (w:=(-27752)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 9) 92417 576 (-80284) := join (a:=92417) (n:=192) (m:=384) (z:=(-23680)) (w:=(-56604)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 9) 92033 960 (-113391) := join (a:=92033) (n:=384) (m:=576) (z:=(-33107)) (w:=(-80284)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 9) 92993 192 (-31906) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 9) 93185 192 (-29359) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 9) 93377 192 (-32770) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 9) 93185 384 (-62129) := join (a:=93185) (n:=192) (m:=192) (z:=(-29359)) (w:=(-32770)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 9) 92993 576 (-94035) := join (a:=92993) (n:=192) (m:=384) (z:=(-31906)) (w:=(-62129)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 9) 93569 192 (-26312) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 9) 93761 192 (-30991) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 9) 93953 192 (-17180) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 9) 93761 384 (-48171) := join (a:=93761) (n:=192) (m:=192) (z:=(-30991)) (w:=(-17180)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 9) 93569 576 (-74483) := join (a:=93569) (n:=192) (m:=384) (z:=(-26312)) (w:=(-48171)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 9) 92993 1152 (-168518) := join (a:=92993) (n:=576) (m:=576) (z:=(-94035)) (w:=(-74483)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 9) 92033 2112 (-281909) := join (a:=92033) (n:=960) (m:=1152) (z:=(-113391)) (w:=(-168518)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 9) 90113 4032 (-413944) := join (a:=90113) (n:=1920) (m:=2112) (z:=(-132035)) (w:=(-281909)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 9) 94145 192 (-5524) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 9) 94337 192 1718 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 9) 94145 384 (-3806) := join (a:=94145) (n:=192) (m:=192) (z:=(-5524)) (w:=1718) s149_150 s150_151
private theorem s151_152 : Sum (candidate 9) 94529 192 2439 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 9) 94721 192 (-7538) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 9) 94913 192 (-11132) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 9) 94721 384 (-18670) := join (a:=94721) (n:=192) (m:=192) (z:=(-7538)) (w:=(-11132)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 9) 94529 576 (-16231) := join (a:=94529) (n:=192) (m:=384) (z:=2439) (w:=(-18670)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 9) 94145 960 (-20037) := join (a:=94145) (n:=384) (m:=576) (z:=(-3806)) (w:=(-16231)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 9) 95105 192 (-11060) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 9) 95297 192 (-10317) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 9) 95489 192 (-3684) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 9) 95297 384 (-14001) := join (a:=95297) (n:=192) (m:=192) (z:=(-10317)) (w:=(-3684)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 9) 95105 576 (-25061) := join (a:=95105) (n:=192) (m:=384) (z:=(-11060)) (w:=(-14001)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 9) 95681 192 8317 := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 9) 95873 192 11785 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 9) 96065 192 15933 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 9) 95873 384 27718 := join (a:=95873) (n:=192) (m:=192) (z:=11785) (w:=15933) s158_159 s159_160
private theorem s157_160 : Sum (candidate 9) 95681 576 36035 := join (a:=95681) (n:=192) (m:=384) (z:=8317) (w:=27718) s157_158 s158_160
private theorem s154_160 : Sum (candidate 9) 95105 1152 10974 := join (a:=95105) (n:=576) (m:=576) (z:=(-25061)) (w:=36035) s154_157 s157_160
private theorem s149_160 : Sum (candidate 9) 94145 2112 (-9063) := join (a:=94145) (n:=960) (m:=1152) (z:=(-20037)) (w:=10974) s149_154 s154_160
private theorem s160_161 : Sum (candidate 9) 96257 192 14831 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 9) 96449 192 9912 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 9) 96257 384 24743 := join (a:=96257) (n:=192) (m:=192) (z:=14831) (w:=9912) s160_161 s161_162
private theorem s162_163 : Sum (candidate 9) 96641 192 10254 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 9) 96833 192 9566 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 9) 97025 192 684 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 9) 96833 384 10250 := join (a:=96833) (n:=192) (m:=192) (z:=9566) (w:=684) s163_164 s164_165
private theorem s162_165 : Sum (candidate 9) 96641 576 20504 := join (a:=96641) (n:=192) (m:=384) (z:=10254) (w:=10250) s162_163 s163_165
private theorem s160_165 : Sum (candidate 9) 96257 960 45247 := join (a:=96257) (n:=384) (m:=576) (z:=24743) (w:=20504) s160_162 s162_165
private theorem s165_166 : Sum (candidate 9) 97217 192 (-1520) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 9) 97409 192 (-4920) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 9) 97601 192 (-9026) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 9) 97409 384 (-13946) := join (a:=97409) (n:=192) (m:=192) (z:=(-4920)) (w:=(-9026)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 9) 97217 576 (-15466) := join (a:=97217) (n:=192) (m:=384) (z:=(-1520)) (w:=(-13946)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 9) 97793 192 (-6150) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 9) 97985 192 1793 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 9) 98177 128 5916 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 9) 97985 320 7709 := join (a:=97985) (n:=192) (m:=128) (z:=1793) (w:=5916) s169_170 s170_171
private theorem s168_171 : Sum (candidate 9) 97793 512 1559 := join (a:=97793) (n:=192) (m:=320) (z:=(-6150)) (w:=7709) s168_169 s169_171
private theorem s165_171 : Sum (candidate 9) 97217 1088 (-13907) := join (a:=97217) (n:=576) (m:=512) (z:=(-15466)) (w:=1559) s165_168 s168_171
private theorem s160_171 : Sum (candidate 9) 96257 2048 31340 := join (a:=96257) (n:=960) (m:=1088) (z:=45247) (w:=(-13907)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 9) 94145 4160 22277 := join (a:=94145) (n:=2112) (m:=2048) (z:=(-9063)) (w:=31340) s149_160 s160_171
private theorem s128_171 : Sum (candidate 9) 90113 8192 (-391667) := join (a:=90113) (n:=4032) (m:=4160) (z:=(-413944)) (w:=22277) s128_149 s149_171
private theorem s85_171 : Sum (candidate 9) 81857 16448 (-1103044) := join (a:=81857) (n:=8256) (m:=8192) (z:=(-711377)) (w:=(-391667)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 9) 65537 32768 (-1617091) := join (a:=65537) (n:=16320) (m:=16448) (z:=(-514047)) (w:=(-1103044)) s0_85 s85_171
public theorem bound : Sum (candidate 9) 65537 32768 (-1617091) := s0_171
end ButheNumeric.Rect.RectHead9Part02
