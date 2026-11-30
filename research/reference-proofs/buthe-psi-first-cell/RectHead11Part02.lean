module
public import RectOps
namespace ButheNumeric.Rect.RectHead11Part02
private theorem s0_1 : Sum (candidate 11) 65537 192 (-18830) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 11) 65729 192 (-22359) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 11) 65537 384 (-41189) := join (a:=65537) (n:=192) (m:=192) (z:=(-18830)) (w:=(-22359)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 11) 65921 192 (-8016) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 11) 66113 192 (-4842) := checked (by decide +kernel)
private theorem s2_4 : Sum (candidate 11) 65921 384 (-12858) := join (a:=65921) (n:=192) (m:=192) (z:=(-8016)) (w:=(-4842)) s2_3 s3_4
private theorem s0_4 : Sum (candidate 11) 65537 768 (-54047) := join (a:=65537) (n:=384) (m:=384) (z:=(-41189)) (w:=(-12858)) s0_2 s2_4
private theorem s4_5 : Sum (candidate 11) 66305 192 (-1320) := checked (by decide +kernel)
private theorem s5_6 : Sum (candidate 11) 66497 192 1764 := checked (by decide +kernel)
private theorem s4_6 : Sum (candidate 11) 66305 384 444 := join (a:=66305) (n:=192) (m:=192) (z:=(-1320)) (w:=1764) s4_5 s5_6
private theorem s6_7 : Sum (candidate 11) 66689 192 1039 := checked (by decide +kernel)
private theorem s7_8 : Sum (candidate 11) 66881 192 (-3424) := checked (by decide +kernel)
private theorem s6_8 : Sum (candidate 11) 66689 384 (-2385) := join (a:=66689) (n:=192) (m:=192) (z:=1039) (w:=(-3424)) s6_7 s7_8
private theorem s4_8 : Sum (candidate 11) 66305 768 (-1941) := join (a:=66305) (n:=384) (m:=384) (z:=444) (w:=(-2385)) s4_6 s6_8
private theorem s0_8 : Sum (candidate 11) 65537 1536 (-55988) := join (a:=65537) (n:=768) (m:=768) (z:=(-54047)) (w:=(-1941)) s0_4 s4_8
private theorem s8_9 : Sum (candidate 11) 67073 192 (-1538) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 11) 67265 192 (-9936) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 11) 67073 384 (-11474) := join (a:=67073) (n:=192) (m:=192) (z:=(-1538)) (w:=(-9936)) s8_9 s9_10
private theorem s10_11 : Sum (candidate 11) 67457 192 (-19027) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 11) 67649 192 (-18683) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 11) 67457 384 (-37710) := join (a:=67457) (n:=192) (m:=192) (z:=(-19027)) (w:=(-18683)) s10_11 s11_12
private theorem s8_12 : Sum (candidate 11) 67073 768 (-49184) := join (a:=67073) (n:=384) (m:=384) (z:=(-11474)) (w:=(-37710)) s8_10 s10_12
private theorem s12_13 : Sum (candidate 11) 67841 192 (-6477) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 11) 68033 192 (-4404) := checked (by decide +kernel)
private theorem s12_14 : Sum (candidate 11) 67841 384 (-10881) := join (a:=67841) (n:=192) (m:=192) (z:=(-6477)) (w:=(-4404)) s12_13 s13_14
private theorem s14_15 : Sum (candidate 11) 68225 192 (-4312) := checked (by decide +kernel)
private theorem s15_16 : Sum (candidate 11) 68417 192 (-22497) := checked (by decide +kernel)
private theorem s14_16 : Sum (candidate 11) 68225 384 (-26809) := join (a:=68225) (n:=192) (m:=192) (z:=(-4312)) (w:=(-22497)) s14_15 s15_16
private theorem s12_16 : Sum (candidate 11) 67841 768 (-37690) := join (a:=67841) (n:=384) (m:=384) (z:=(-10881)) (w:=(-26809)) s12_14 s14_16
private theorem s8_16 : Sum (candidate 11) 67073 1536 (-86874) := join (a:=67073) (n:=768) (m:=768) (z:=(-49184)) (w:=(-37690)) s8_12 s12_16
private theorem s0_16 : Sum (candidate 11) 65537 3072 (-142862) := join (a:=65537) (n:=1536) (m:=1536) (z:=(-55988)) (w:=(-86874)) s0_8 s8_16
private theorem s16_17 : Sum (candidate 11) 68609 192 (-23191) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 11) 68801 192 (-21666) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 11) 68609 384 (-44857) := join (a:=68609) (n:=192) (m:=192) (z:=(-23191)) (w:=(-21666)) s16_17 s17_18
private theorem s18_19 : Sum (candidate 11) 68993 192 (-22947) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 11) 69185 192 (-16216) := checked (by decide +kernel)
private theorem s18_20 : Sum (candidate 11) 68993 384 (-39163) := join (a:=68993) (n:=192) (m:=192) (z:=(-22947)) (w:=(-16216)) s18_19 s19_20
private theorem s16_20 : Sum (candidate 11) 68609 768 (-84020) := join (a:=68609) (n:=384) (m:=384) (z:=(-44857)) (w:=(-39163)) s16_18 s18_20
private theorem s20_21 : Sum (candidate 11) 69377 192 (-16315) := checked (by decide +kernel)
private theorem s21_22 : Sum (candidate 11) 69569 192 (-22475) := checked (by decide +kernel)
private theorem s20_22 : Sum (candidate 11) 69377 384 (-38790) := join (a:=69377) (n:=192) (m:=192) (z:=(-16315)) (w:=(-22475)) s20_21 s21_22
private theorem s22_23 : Sum (candidate 11) 69761 192 (-17945) := checked (by decide +kernel)
private theorem s23_24 : Sum (candidate 11) 69953 192 (-23009) := checked (by decide +kernel)
private theorem s22_24 : Sum (candidate 11) 69761 384 (-40954) := join (a:=69761) (n:=192) (m:=192) (z:=(-17945)) (w:=(-23009)) s22_23 s23_24
private theorem s20_24 : Sum (candidate 11) 69377 768 (-79744) := join (a:=69377) (n:=384) (m:=384) (z:=(-38790)) (w:=(-40954)) s20_22 s22_24
private theorem s16_24 : Sum (candidate 11) 68609 1536 (-163764) := join (a:=68609) (n:=768) (m:=768) (z:=(-84020)) (w:=(-79744)) s16_20 s20_24
private theorem s24_25 : Sum (candidate 11) 70145 192 (-28218) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 11) 70337 192 (-33519) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 11) 70145 384 (-61737) := join (a:=70145) (n:=192) (m:=192) (z:=(-28218)) (w:=(-33519)) s24_25 s25_26
private theorem s26_27 : Sum (candidate 11) 70529 192 (-39418) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 11) 70721 192 (-33071) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 11) 70529 384 (-72489) := join (a:=70529) (n:=192) (m:=192) (z:=(-39418)) (w:=(-33071)) s26_27 s27_28
private theorem s24_28 : Sum (candidate 11) 70145 768 (-134226) := join (a:=70145) (n:=384) (m:=384) (z:=(-61737)) (w:=(-72489)) s24_26 s26_28
private theorem s28_29 : Sum (candidate 11) 70913 192 (-29926) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 11) 71105 192 (-21617) := checked (by decide +kernel)
private theorem s28_30 : Sum (candidate 11) 70913 384 (-51543) := join (a:=70913) (n:=192) (m:=192) (z:=(-29926)) (w:=(-21617)) s28_29 s29_30
private theorem s30_31 : Sum (candidate 11) 71297 192 (-30612) := checked (by decide +kernel)
private theorem s31_32 : Sum (candidate 11) 71489 192 (-37458) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 11) 71681 192 (-35312) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 11) 71489 384 (-72770) := join (a:=71489) (n:=192) (m:=192) (z:=(-37458)) (w:=(-35312)) s31_32 s32_33
private theorem s30_33 : Sum (candidate 11) 71297 576 (-103382) := join (a:=71297) (n:=192) (m:=384) (z:=(-30612)) (w:=(-72770)) s30_31 s31_33
private theorem s28_33 : Sum (candidate 11) 70913 960 (-154925) := join (a:=70913) (n:=384) (m:=576) (z:=(-51543)) (w:=(-103382)) s28_30 s30_33
private theorem s24_33 : Sum (candidate 11) 70145 1728 (-289151) := join (a:=70145) (n:=768) (m:=960) (z:=(-134226)) (w:=(-154925)) s24_28 s28_33
private theorem s16_33 : Sum (candidate 11) 68609 3264 (-452915) := join (a:=68609) (n:=1536) (m:=1728) (z:=(-163764)) (w:=(-289151)) s16_24 s24_33
private theorem s0_33 : Sum (candidate 11) 65537 6336 (-595777) := join (a:=65537) (n:=3072) (m:=3264) (z:=(-142862)) (w:=(-452915)) s0_16 s16_33
private theorem s33_34 : Sum (candidate 11) 71873 192 (-28049) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 11) 72065 192 (-20664) := checked (by decide +kernel)
private theorem s33_35 : Sum (candidate 11) 71873 384 (-48713) := join (a:=71873) (n:=192) (m:=192) (z:=(-28049)) (w:=(-20664)) s33_34 s34_35
private theorem s35_36 : Sum (candidate 11) 72257 192 (-13753) := checked (by decide +kernel)
private theorem s36_37 : Sum (candidate 11) 72449 192 (-8777) := checked (by decide +kernel)
private theorem s35_37 : Sum (candidate 11) 72257 384 (-22530) := join (a:=72257) (n:=192) (m:=192) (z:=(-13753)) (w:=(-8777)) s35_36 s36_37
private theorem s33_37 : Sum (candidate 11) 71873 768 (-71243) := join (a:=71873) (n:=384) (m:=384) (z:=(-48713)) (w:=(-22530)) s33_35 s35_37
private theorem s37_38 : Sum (candidate 11) 72641 192 (-2163) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 11) 72833 192 4068 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 11) 72641 384 1905 := join (a:=72641) (n:=192) (m:=192) (z:=(-2163)) (w:=4068) s37_38 s38_39
private theorem s39_40 : Sum (candidate 11) 73025 192 9962 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 11) 73217 192 8084 := checked (by decide +kernel)
private theorem s39_41 : Sum (candidate 11) 73025 384 18046 := join (a:=73025) (n:=192) (m:=192) (z:=9962) (w:=8084) s39_40 s40_41
private theorem s37_41 : Sum (candidate 11) 72641 768 19951 := join (a:=72641) (n:=384) (m:=384) (z:=1905) (w:=18046) s37_39 s39_41
private theorem s33_41 : Sum (candidate 11) 71873 1536 (-51292) := join (a:=71873) (n:=768) (m:=768) (z:=(-71243)) (w:=19951) s33_37 s37_41
private theorem s41_42 : Sum (candidate 11) 73409 192 13230 := checked (by decide +kernel)
private theorem s42_43 : Sum (candidate 11) 73601 192 (-7247) := checked (by decide +kernel)
private theorem s41_43 : Sum (candidate 11) 73409 384 5983 := join (a:=73409) (n:=192) (m:=192) (z:=13230) (w:=(-7247)) s41_42 s42_43
private theorem s43_44 : Sum (candidate 11) 73793 192 (-13541) := checked (by decide +kernel)
private theorem s44_45 : Sum (candidate 11) 73985 192 (-14313) := checked (by decide +kernel)
private theorem s43_45 : Sum (candidate 11) 73793 384 (-27854) := join (a:=73793) (n:=192) (m:=192) (z:=(-13541)) (w:=(-14313)) s43_44 s44_45
private theorem s41_45 : Sum (candidate 11) 73409 768 (-21871) := join (a:=73409) (n:=384) (m:=384) (z:=5983) (w:=(-27854)) s41_43 s43_45
private theorem s45_46 : Sum (candidate 11) 74177 192 (-9873) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 11) 74369 192 (-19963) := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 11) 74177 384 (-29836) := join (a:=74177) (n:=192) (m:=192) (z:=(-9873)) (w:=(-19963)) s45_46 s46_47
private theorem s47_48 : Sum (candidate 11) 74561 192 (-19379) := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 11) 74753 192 (-14898) := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 11) 74561 384 (-34277) := join (a:=74561) (n:=192) (m:=192) (z:=(-19379)) (w:=(-14898)) s47_48 s48_49
private theorem s45_49 : Sum (candidate 11) 74177 768 (-64113) := join (a:=74177) (n:=384) (m:=384) (z:=(-29836)) (w:=(-34277)) s45_47 s47_49
private theorem s41_49 : Sum (candidate 11) 73409 1536 (-85984) := join (a:=73409) (n:=768) (m:=768) (z:=(-21871)) (w:=(-64113)) s41_45 s45_49
private theorem s33_49 : Sum (candidate 11) 71873 3072 (-137276) := join (a:=71873) (n:=1536) (m:=1536) (z:=(-51292)) (w:=(-85984)) s33_41 s41_49
private theorem s49_50 : Sum (candidate 11) 74945 192 (-7694) := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 11) 75137 192 (-3771) := checked (by decide +kernel)
private theorem s49_51 : Sum (candidate 11) 74945 384 (-11465) := join (a:=74945) (n:=192) (m:=192) (z:=(-7694)) (w:=(-3771)) s49_50 s50_51
private theorem s51_52 : Sum (candidate 11) 75329 192 (-14510) := checked (by decide +kernel)
private theorem s52_53 : Sum (candidate 11) 75521 192 (-22465) := checked (by decide +kernel)
private theorem s51_53 : Sum (candidate 11) 75329 384 (-36975) := join (a:=75329) (n:=192) (m:=192) (z:=(-14510)) (w:=(-22465)) s51_52 s52_53
private theorem s49_53 : Sum (candidate 11) 74945 768 (-48440) := join (a:=74945) (n:=384) (m:=384) (z:=(-11465)) (w:=(-36975)) s49_51 s51_53
private theorem s53_54 : Sum (candidate 11) 75713 192 (-28540) := checked (by decide +kernel)
private theorem s54_55 : Sum (candidate 11) 75905 192 (-27996) := checked (by decide +kernel)
private theorem s53_55 : Sum (candidate 11) 75713 384 (-56536) := join (a:=75713) (n:=192) (m:=192) (z:=(-28540)) (w:=(-27996)) s53_54 s54_55
private theorem s55_56 : Sum (candidate 11) 76097 192 (-32163) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 11) 76289 192 (-30173) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 11) 76097 384 (-62336) := join (a:=76097) (n:=192) (m:=192) (z:=(-32163)) (w:=(-30173)) s55_56 s56_57
private theorem s53_57 : Sum (candidate 11) 75713 768 (-118872) := join (a:=75713) (n:=384) (m:=384) (z:=(-56536)) (w:=(-62336)) s53_55 s55_57
private theorem s49_57 : Sum (candidate 11) 74945 1536 (-167312) := join (a:=74945) (n:=768) (m:=768) (z:=(-48440)) (w:=(-118872)) s49_53 s53_57
private theorem s57_58 : Sum (candidate 11) 76481 192 (-28753) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 11) 76673 192 (-30093) := checked (by decide +kernel)
private theorem s57_59 : Sum (candidate 11) 76481 384 (-58846) := join (a:=76481) (n:=192) (m:=192) (z:=(-28753)) (w:=(-30093)) s57_58 s58_59
private theorem s59_60 : Sum (candidate 11) 76865 192 (-16643) := checked (by decide +kernel)
private theorem s60_61 : Sum (candidate 11) 77057 192 (-2132) := checked (by decide +kernel)
private theorem s59_61 : Sum (candidate 11) 76865 384 (-18775) := join (a:=76865) (n:=192) (m:=192) (z:=(-16643)) (w:=(-2132)) s59_60 s60_61
private theorem s57_61 : Sum (candidate 11) 76481 768 (-77621) := join (a:=76481) (n:=384) (m:=384) (z:=(-58846)) (w:=(-18775)) s57_59 s59_61
private theorem s61_62 : Sum (candidate 11) 77249 192 2702 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 11) 77441 192 (-4436) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 11) 77249 384 (-1734) := join (a:=77249) (n:=192) (m:=192) (z:=2702) (w:=(-4436)) s61_62 s62_63
private theorem s63_64 : Sum (candidate 11) 77633 192 (-11139) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 11) 77825 192 (-12004) := checked (by decide +kernel)
private theorem s65_66 : Sum (candidate 11) 78017 192 (-7377) := checked (by decide +kernel)
private theorem s64_66 : Sum (candidate 11) 77825 384 (-19381) := join (a:=77825) (n:=192) (m:=192) (z:=(-12004)) (w:=(-7377)) s64_65 s65_66
private theorem s63_66 : Sum (candidate 11) 77633 576 (-30520) := join (a:=77633) (n:=192) (m:=384) (z:=(-11139)) (w:=(-19381)) s63_64 s64_66
private theorem s61_66 : Sum (candidate 11) 77249 960 (-32254) := join (a:=77249) (n:=384) (m:=576) (z:=(-1734)) (w:=(-30520)) s61_63 s63_66
private theorem s57_66 : Sum (candidate 11) 76481 1728 (-109875) := join (a:=76481) (n:=768) (m:=960) (z:=(-77621)) (w:=(-32254)) s57_61 s61_66
private theorem s49_66 : Sum (candidate 11) 74945 3264 (-277187) := join (a:=74945) (n:=1536) (m:=1728) (z:=(-167312)) (w:=(-109875)) s49_57 s57_66
private theorem s33_66 : Sum (candidate 11) 71873 6336 (-414463) := join (a:=71873) (n:=3072) (m:=3264) (z:=(-137276)) (w:=(-277187)) s33_49 s49_66
private theorem s0_66 : Sum (candidate 11) 65537 12672 (-1010240) := join (a:=65537) (n:=6336) (m:=6336) (z:=(-595777)) (w:=(-414463)) s0_33 s33_66
private theorem s66_67 : Sum (candidate 11) 78209 192 4121 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 11) 78401 192 11220 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 11) 78209 384 15341 := join (a:=78209) (n:=192) (m:=192) (z:=4121) (w:=11220) s66_67 s67_68
private theorem s68_69 : Sum (candidate 11) 78593 192 15716 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 11) 78785 192 12934 := checked (by decide +kernel)
private theorem s68_70 : Sum (candidate 11) 78593 384 28650 := join (a:=78593) (n:=192) (m:=192) (z:=15716) (w:=12934) s68_69 s69_70
private theorem s66_70 : Sum (candidate 11) 78209 768 43991 := join (a:=78209) (n:=384) (m:=384) (z:=15341) (w:=28650) s66_68 s68_70
private theorem s70_71 : Sum (candidate 11) 78977 192 11216 := checked (by decide +kernel)
private theorem s71_72 : Sum (candidate 11) 79169 192 9209 := checked (by decide +kernel)
private theorem s70_72 : Sum (candidate 11) 78977 384 20425 := join (a:=78977) (n:=192) (m:=192) (z:=11216) (w:=9209) s70_71 s71_72
private theorem s72_73 : Sum (candidate 11) 79361 192 1369 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 11) 79553 192 (-1812) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 11) 79361 384 (-443) := join (a:=79361) (n:=192) (m:=192) (z:=1369) (w:=(-1812)) s72_73 s73_74
private theorem s70_74 : Sum (candidate 11) 78977 768 19982 := join (a:=78977) (n:=384) (m:=384) (z:=20425) (w:=(-443)) s70_72 s72_74
private theorem s66_74 : Sum (candidate 11) 78209 1536 63973 := join (a:=78209) (n:=768) (m:=768) (z:=43991) (w:=19982) s66_70 s70_74
private theorem s74_75 : Sum (candidate 11) 79745 192 (-7480) := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 11) 79937 192 (-7701) := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 11) 79745 384 (-15181) := join (a:=79745) (n:=192) (m:=192) (z:=(-7480)) (w:=(-7701)) s74_75 s75_76
private theorem s76_77 : Sum (candidate 11) 80129 192 605 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 11) 80321 192 9749 := checked (by decide +kernel)
private theorem s76_78 : Sum (candidate 11) 80129 384 10354 := join (a:=80129) (n:=192) (m:=192) (z:=605) (w:=9749) s76_77 s77_78
private theorem s74_78 : Sum (candidate 11) 79745 768 (-4827) := join (a:=79745) (n:=384) (m:=384) (z:=(-15181)) (w:=10354) s74_76 s76_78
private theorem s78_79 : Sum (candidate 11) 80513 192 12866 := checked (by decide +kernel)
private theorem s79_80 : Sum (candidate 11) 80705 192 9397 := checked (by decide +kernel)
private theorem s78_80 : Sum (candidate 11) 80513 384 22263 := join (a:=80513) (n:=192) (m:=192) (z:=12866) (w:=9397) s78_79 s79_80
private theorem s80_81 : Sum (candidate 11) 80897 192 8616 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 11) 81089 192 6138 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 11) 80897 384 14754 := join (a:=80897) (n:=192) (m:=192) (z:=8616) (w:=6138) s80_81 s81_82
private theorem s78_82 : Sum (candidate 11) 80513 768 37017 := join (a:=80513) (n:=384) (m:=384) (z:=22263) (w:=14754) s78_80 s80_82
private theorem s74_82 : Sum (candidate 11) 79745 1536 32190 := join (a:=79745) (n:=768) (m:=768) (z:=(-4827)) (w:=37017) s74_78 s78_82
private theorem s66_82 : Sum (candidate 11) 78209 3072 96163 := join (a:=78209) (n:=1536) (m:=1536) (z:=63973) (w:=32190) s66_74 s74_82
private theorem s82_83 : Sum (candidate 11) 81281 192 (-3183) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 11) 81473 192 (-737) := checked (by decide +kernel)
private theorem s82_84 : Sum (candidate 11) 81281 384 (-3920) := join (a:=81281) (n:=192) (m:=192) (z:=(-3183)) (w:=(-737)) s82_83 s83_84
private theorem s84_85 : Sum (candidate 11) 81665 192 9351 := checked (by decide +kernel)
private theorem s85_86 : Sum (candidate 11) 81857 192 21226 := checked (by decide +kernel)
private theorem s84_86 : Sum (candidate 11) 81665 384 30577 := join (a:=81665) (n:=192) (m:=192) (z:=9351) (w:=21226) s84_85 s85_86
private theorem s82_86 : Sum (candidate 11) 81281 768 26657 := join (a:=81281) (n:=384) (m:=384) (z:=(-3920)) (w:=30577) s82_84 s84_86
private theorem s86_87 : Sum (candidate 11) 82049 192 28104 := checked (by decide +kernel)
private theorem s87_88 : Sum (candidate 11) 82241 192 33479 := checked (by decide +kernel)
private theorem s86_88 : Sum (candidate 11) 82049 384 61583 := join (a:=82049) (n:=192) (m:=192) (z:=28104) (w:=33479) s86_87 s87_88
private theorem s88_89 : Sum (candidate 11) 82433 192 38583 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 11) 82625 192 39933 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 11) 82433 384 78516 := join (a:=82433) (n:=192) (m:=192) (z:=38583) (w:=39933) s88_89 s89_90
private theorem s86_90 : Sum (candidate 11) 82049 768 140099 := join (a:=82049) (n:=384) (m:=384) (z:=61583) (w:=78516) s86_88 s88_90
private theorem s82_90 : Sum (candidate 11) 81281 1536 166756 := join (a:=81281) (n:=768) (m:=768) (z:=26657) (w:=140099) s82_86 s86_90
private theorem s90_91 : Sum (candidate 11) 82817 192 27865 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 11) 83009 192 33242 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 11) 82817 384 61107 := join (a:=82817) (n:=192) (m:=192) (z:=27865) (w:=33242) s90_91 s91_92
private theorem s92_93 : Sum (candidate 11) 83201 192 47820 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 11) 83393 192 53710 := checked (by decide +kernel)
private theorem s92_94 : Sum (candidate 11) 83201 384 101530 := join (a:=83201) (n:=192) (m:=192) (z:=47820) (w:=53710) s92_93 s93_94
private theorem s90_94 : Sum (candidate 11) 82817 768 162637 := join (a:=82817) (n:=384) (m:=384) (z:=61107) (w:=101530) s90_92 s92_94
private theorem s94_95 : Sum (candidate 11) 83585 192 53624 := checked (by decide +kernel)
private theorem s95_96 : Sum (candidate 11) 83777 192 49362 := checked (by decide +kernel)
private theorem s94_96 : Sum (candidate 11) 83585 384 102986 := join (a:=83585) (n:=192) (m:=192) (z:=53624) (w:=49362) s94_95 s95_96
private theorem s96_97 : Sum (candidate 11) 83969 192 50488 := checked (by decide +kernel)
private theorem s97_98 : Sum (candidate 11) 84161 192 63788 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 11) 84353 192 65545 := checked (by decide +kernel)
private theorem s97_99 : Sum (candidate 11) 84161 384 129333 := join (a:=84161) (n:=192) (m:=192) (z:=63788) (w:=65545) s97_98 s98_99
private theorem s96_99 : Sum (candidate 11) 83969 576 179821 := join (a:=83969) (n:=192) (m:=384) (z:=50488) (w:=129333) s96_97 s97_99
private theorem s94_99 : Sum (candidate 11) 83585 960 282807 := join (a:=83585) (n:=384) (m:=576) (z:=102986) (w:=179821) s94_96 s96_99
private theorem s90_99 : Sum (candidate 11) 82817 1728 445444 := join (a:=82817) (n:=768) (m:=960) (z:=162637) (w:=282807) s90_94 s94_99
private theorem s82_99 : Sum (candidate 11) 81281 3264 612200 := join (a:=81281) (n:=1536) (m:=1728) (z:=166756) (w:=445444) s82_90 s90_99
private theorem s66_99 : Sum (candidate 11) 78209 6336 708363 := join (a:=78209) (n:=3072) (m:=3264) (z:=96163) (w:=612200) s66_82 s82_99
private theorem s99_100 : Sum (candidate 11) 84545 192 69651 := checked (by decide +kernel)
private theorem s100_101 : Sum (candidate 11) 84737 192 64384 := checked (by decide +kernel)
private theorem s99_101 : Sum (candidate 11) 84545 384 134035 := join (a:=84545) (n:=192) (m:=192) (z:=69651) (w:=64384) s99_100 s100_101
private theorem s101_102 : Sum (candidate 11) 84929 192 71778 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 11) 85121 192 78924 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 11) 84929 384 150702 := join (a:=84929) (n:=192) (m:=192) (z:=71778) (w:=78924) s101_102 s102_103
private theorem s99_103 : Sum (candidate 11) 84545 768 284737 := join (a:=84545) (n:=384) (m:=384) (z:=134035) (w:=150702) s99_101 s101_103
private theorem s103_104 : Sum (candidate 11) 85313 192 74391 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 11) 85505 192 73569 := checked (by decide +kernel)
private theorem s103_105 : Sum (candidate 11) 85313 384 147960 := join (a:=85313) (n:=192) (m:=192) (z:=74391) (w:=73569) s103_104 s104_105
private theorem s105_106 : Sum (candidate 11) 85697 192 66006 := checked (by decide +kernel)
private theorem s106_107 : Sum (candidate 11) 85889 192 67434 := checked (by decide +kernel)
private theorem s105_107 : Sum (candidate 11) 85697 384 133440 := join (a:=85697) (n:=192) (m:=192) (z:=66006) (w:=67434) s105_106 s106_107
private theorem s103_107 : Sum (candidate 11) 85313 768 281400 := join (a:=85313) (n:=384) (m:=384) (z:=147960) (w:=133440) s103_105 s105_107
private theorem s99_107 : Sum (candidate 11) 84545 1536 566137 := join (a:=84545) (n:=768) (m:=768) (z:=284737) (w:=281400) s99_103 s103_107
private theorem s107_108 : Sum (candidate 11) 86081 192 71194 := checked (by decide +kernel)
private theorem s108_109 : Sum (candidate 11) 86273 192 66076 := checked (by decide +kernel)
private theorem s107_109 : Sum (candidate 11) 86081 384 137270 := join (a:=86081) (n:=192) (m:=192) (z:=71194) (w:=66076) s107_108 s108_109
private theorem s109_110 : Sum (candidate 11) 86465 192 55076 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 11) 86657 192 51247 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 11) 86465 384 106323 := join (a:=86465) (n:=192) (m:=192) (z:=55076) (w:=51247) s109_110 s110_111
private theorem s107_111 : Sum (candidate 11) 86081 768 243593 := join (a:=86081) (n:=384) (m:=384) (z:=137270) (w:=106323) s107_109 s109_111
private theorem s111_112 : Sum (candidate 11) 86849 192 49488 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 11) 87041 192 45885 := checked (by decide +kernel)
private theorem s111_113 : Sum (candidate 11) 86849 384 95373 := join (a:=86849) (n:=192) (m:=192) (z:=49488) (w:=45885) s111_112 s112_113
private theorem s113_114 : Sum (candidate 11) 87233 192 46890 := checked (by decide +kernel)
private theorem s114_115 : Sum (candidate 11) 87425 192 42410 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 11) 87617 192 34010 := checked (by decide +kernel)
private theorem s114_116 : Sum (candidate 11) 87425 384 76420 := join (a:=87425) (n:=192) (m:=192) (z:=42410) (w:=34010) s114_115 s115_116
private theorem s113_116 : Sum (candidate 11) 87233 576 123310 := join (a:=87233) (n:=192) (m:=384) (z:=46890) (w:=76420) s113_114 s114_116
private theorem s111_116 : Sum (candidate 11) 86849 960 218683 := join (a:=86849) (n:=384) (m:=576) (z:=95373) (w:=123310) s111_113 s113_116
private theorem s107_116 : Sum (candidate 11) 86081 1728 462276 := join (a:=86081) (n:=768) (m:=960) (z:=243593) (w:=218683) s107_111 s111_116
private theorem s99_116 : Sum (candidate 11) 84545 3264 1028413 := join (a:=84545) (n:=1536) (m:=1728) (z:=566137) (w:=462276) s99_107 s107_116
private theorem s116_117 : Sum (candidate 11) 87809 192 28406 := checked (by decide +kernel)
private theorem s117_118 : Sum (candidate 11) 88001 192 16776 := checked (by decide +kernel)
private theorem s116_118 : Sum (candidate 11) 87809 384 45182 := join (a:=87809) (n:=192) (m:=192) (z:=28406) (w:=16776) s116_117 s117_118
private theorem s118_119 : Sum (candidate 11) 88193 192 11516 := checked (by decide +kernel)
private theorem s119_120 : Sum (candidate 11) 88385 192 16628 := checked (by decide +kernel)
private theorem s118_120 : Sum (candidate 11) 88193 384 28144 := join (a:=88193) (n:=192) (m:=192) (z:=11516) (w:=16628) s118_119 s119_120
private theorem s116_120 : Sum (candidate 11) 87809 768 73326 := join (a:=87809) (n:=384) (m:=384) (z:=45182) (w:=28144) s116_118 s118_120
private theorem s120_121 : Sum (candidate 11) 88577 192 12170 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 11) 88769 192 11296 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 11) 88577 384 23466 := join (a:=88577) (n:=192) (m:=192) (z:=12170) (w:=11296) s120_121 s121_122
private theorem s122_123 : Sum (candidate 11) 88961 192 15881 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 11) 89153 192 24788 := checked (by decide +kernel)
private theorem s122_124 : Sum (candidate 11) 88961 384 40669 := join (a:=88961) (n:=192) (m:=192) (z:=15881) (w:=24788) s122_123 s123_124
private theorem s120_124 : Sum (candidate 11) 88577 768 64135 := join (a:=88577) (n:=384) (m:=384) (z:=23466) (w:=40669) s120_122 s122_124
private theorem s116_124 : Sum (candidate 11) 87809 1536 137461 := join (a:=87809) (n:=768) (m:=768) (z:=73326) (w:=64135) s116_120 s120_124
private theorem s124_125 : Sum (candidate 11) 89345 192 29735 := checked (by decide +kernel)
private theorem s125_126 : Sum (candidate 11) 89537 192 34355 := checked (by decide +kernel)
private theorem s124_126 : Sum (candidate 11) 89345 384 64090 := join (a:=89345) (n:=192) (m:=192) (z:=29735) (w:=34355) s124_125 s125_126
private theorem s126_127 : Sum (candidate 11) 89729 192 34060 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 11) 89921 192 29120 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 11) 89729 384 63180 := join (a:=89729) (n:=192) (m:=192) (z:=34060) (w:=29120) s126_127 s127_128
private theorem s124_128 : Sum (candidate 11) 89345 768 127270 := join (a:=89345) (n:=384) (m:=384) (z:=64090) (w:=63180) s124_126 s126_128
private theorem s128_129 : Sum (candidate 11) 90113 192 26801 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 11) 90305 192 32064 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 11) 90113 384 58865 := join (a:=90113) (n:=192) (m:=192) (z:=26801) (w:=32064) s128_129 s129_130
private theorem s130_131 : Sum (candidate 11) 90497 192 37936 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 11) 90689 192 41658 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 11) 90881 81 17959 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 11) 90689 273 59617 := join (a:=90689) (n:=192) (m:=81) (z:=41658) (w:=17959) s131_132 s132_133
private theorem s130_133 : Sum (candidate 11) 90497 465 97553 := join (a:=90497) (n:=192) (m:=273) (z:=37936) (w:=59617) s130_131 s131_133
private theorem s128_133 : Sum (candidate 11) 90113 849 156418 := join (a:=90113) (n:=384) (m:=465) (z:=58865) (w:=97553) s128_130 s130_133
private theorem s124_133 : Sum (candidate 11) 89345 1617 283688 := join (a:=89345) (n:=768) (m:=849) (z:=127270) (w:=156418) s124_128 s128_133
private theorem s116_133 : Sum (candidate 11) 87809 3153 421149 := join (a:=87809) (n:=1536) (m:=1617) (z:=137461) (w:=283688) s116_124 s124_133
private theorem s99_133 : Sum (candidate 11) 84545 6417 1449562 := join (a:=84545) (n:=3264) (m:=3153) (z:=1028413) (w:=421149) s99_116 s116_133
private theorem s66_133 : Sum (candidate 11) 78209 12753 2157925 := join (a:=78209) (n:=6336) (m:=6417) (z:=708363) (w:=1449562) s66_99 s99_133
private theorem s0_133 : Sum (candidate 11) 65537 25425 1147685 := join (a:=65537) (n:=12672) (m:=12753) (z:=(-1010240)) (w:=2157925) s0_66 s66_133
public theorem bound : Sum (candidate 11) 65537 25425 1147685 := s0_133
end ButheNumeric.Rect.RectHead11Part02
