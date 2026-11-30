module
public import RectOps
namespace ButheNumeric.Rect.RectHead4Part00
private theorem s0_1 : Sum (candidate 4) 1 192 13883 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 4) 193 192 (-86654) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 4) 1 384 (-72771) := join (a:=1) (n:=192) (m:=192) (z:=13883) (w:=(-86654)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 4) 385 192 22580 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 4) 577 192 213971 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 4) 769 192 (-270876) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 4) 577 384 (-56905) := join (a:=577) (n:=192) (m:=192) (z:=213971) (w:=(-270876)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 4) 385 576 (-34325) := join (a:=385) (n:=192) (m:=384) (z:=22580) (w:=(-56905)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 4) 1 960 (-107096) := join (a:=1) (n:=384) (m:=576) (z:=(-72771)) (w:=(-34325)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 4) 961 192 231032 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 4) 1153 192 (-42361) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 4) 961 384 188671 := join (a:=961) (n:=192) (m:=192) (z:=231032) (w:=(-42361)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 4) 1345 192 (-316396) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 4) 1537 192 254593 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 4) 1729 192 130407 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 4) 1537 384 385000 := join (a:=1537) (n:=192) (m:=192) (z:=254593) (w:=130407) s8_9 s9_10
private theorem s7_10 : Sum (candidate 4) 1345 576 68604 := join (a:=1345) (n:=192) (m:=384) (z:=(-316396)) (w:=385000) s7_8 s8_10
private theorem s5_10 : Sum (candidate 4) 961 960 257275 := join (a:=961) (n:=384) (m:=576) (z:=188671) (w:=68604) s5_7 s7_10
private theorem s0_10 : Sum (candidate 4) 1 1920 150179 := join (a:=1) (n:=960) (m:=960) (z:=(-107096)) (w:=257275) s0_5 s5_10
private theorem s10_11 : Sum (candidate 4) 1921 192 32895 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 4) 2113 192 (-437842) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 4) 1921 384 (-404947) := join (a:=1921) (n:=192) (m:=192) (z:=32895) (w:=(-437842)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 4) 2305 192 (-51210) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 4) 2497 192 285686 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 4) 2689 192 277109 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 4) 2497 384 562795 := join (a:=2497) (n:=192) (m:=192) (z:=285686) (w:=277109) s13_14 s14_15
private theorem s12_15 : Sum (candidate 4) 2305 576 511585 := join (a:=2305) (n:=192) (m:=384) (z:=(-51210)) (w:=562795) s12_13 s13_15
private theorem s10_15 : Sum (candidate 4) 1921 960 106638 := join (a:=1921) (n:=384) (m:=576) (z:=(-404947)) (w:=511585) s10_12 s12_15
private theorem s15_16 : Sum (candidate 4) 2881 192 45759 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 4) 3073 192 (-37047) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 4) 3265 192 (-461209) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 4) 3073 384 (-498256) := join (a:=3073) (n:=192) (m:=192) (z:=(-37047)) (w:=(-461209)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 4) 2881 576 (-452497) := join (a:=2881) (n:=192) (m:=384) (z:=45759) (w:=(-498256)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 4) 3457 192 (-327436) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 4) 3649 192 143794 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 4) 3841 192 285151 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 4) 3649 384 428945 := join (a:=3649) (n:=192) (m:=192) (z:=143794) (w:=285151) s19_20 s20_21
private theorem s18_21 : Sum (candidate 4) 3457 576 101509 := join (a:=3457) (n:=192) (m:=384) (z:=(-327436)) (w:=428945) s18_19 s19_21
private theorem s15_21 : Sum (candidate 4) 2881 1152 (-350988) := join (a:=2881) (n:=576) (m:=576) (z:=(-452497)) (w:=101509) s15_18 s18_21
private theorem s10_21 : Sum (candidate 4) 1921 2112 (-244350) := join (a:=1921) (n:=960) (m:=1152) (z:=106638) (w:=(-350988)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 4) 1 4032 (-94171) := join (a:=1) (n:=1920) (m:=2112) (z:=150179) (w:=(-244350)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 4) 4033 192 278222 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 4) 4225 192 36218 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 4) 4033 384 314440 := join (a:=4033) (n:=192) (m:=192) (z:=278222) (w:=36218) s21_22 s22_23
private theorem s23_24 : Sum (candidate 4) 4417 192 147610 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 4) 4609 192 (-71959) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 4) 4801 192 (-176132) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 4) 4609 384 (-248091) := join (a:=4609) (n:=192) (m:=192) (z:=(-71959)) (w:=(-176132)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 4) 4417 576 (-100481) := join (a:=4417) (n:=192) (m:=384) (z:=147610) (w:=(-248091)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 4) 4033 960 213959 := join (a:=4033) (n:=384) (m:=576) (z:=314440) (w:=(-100481)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 4) 4993 192 (-34743) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 4) 5185 192 (-192337) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 4) 4993 384 (-227080) := join (a:=4993) (n:=192) (m:=192) (z:=(-34743)) (w:=(-192337)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 4) 5377 192 (-208205) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 4) 5569 192 88265 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 4) 5761 192 (-69285) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 4) 5569 384 18980 := join (a:=5569) (n:=192) (m:=192) (z:=88265) (w:=(-69285)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 4) 5377 576 (-189225) := join (a:=5377) (n:=192) (m:=384) (z:=(-208205)) (w:=18980) s28_29 s29_31
private theorem s26_31 : Sum (candidate 4) 4993 960 (-416305) := join (a:=4993) (n:=384) (m:=576) (z:=(-227080)) (w:=(-189225)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 4) 4033 1920 (-202346) := join (a:=4033) (n:=960) (m:=960) (z:=213959) (w:=(-416305)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 4) 5953 192 (-127880) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 4) 6145 192 (-122707) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 4) 5953 384 (-250587) := join (a:=5953) (n:=192) (m:=192) (z:=(-127880)) (w:=(-122707)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 4) 6337 192 152693 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 4) 6529 192 355276 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 4) 6721 192 361775 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 4) 6529 384 717051 := join (a:=6529) (n:=192) (m:=192) (z:=355276) (w:=361775) s34_35 s35_36
private theorem s33_36 : Sum (candidate 4) 6337 576 869744 := join (a:=6337) (n:=192) (m:=384) (z:=152693) (w:=717051) s33_34 s34_36
private theorem s31_36 : Sum (candidate 4) 5953 960 619157 := join (a:=5953) (n:=384) (m:=576) (z:=(-250587)) (w:=869744) s31_33 s33_36
private theorem s36_37 : Sum (candidate 4) 6913 192 394558 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 4) 7105 192 219248 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 4) 7297 192 (-167046) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 4) 7105 384 52202 := join (a:=7105) (n:=192) (m:=192) (z:=219248) (w:=(-167046)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 4) 6913 576 446760 := join (a:=6913) (n:=192) (m:=384) (z:=394558) (w:=52202) s36_37 s37_39
private theorem s39_40 : Sum (candidate 4) 7489 192 (-271321) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 4) 7681 192 (-249249) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 4) 7873 192 (-245182) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 4) 7681 384 (-494431) := join (a:=7681) (n:=192) (m:=192) (z:=(-249249)) (w:=(-245182)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 4) 7489 576 (-765752) := join (a:=7489) (n:=192) (m:=384) (z:=(-271321)) (w:=(-494431)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 4) 6913 1152 (-318992) := join (a:=6913) (n:=576) (m:=576) (z:=446760) (w:=(-765752)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 4) 5953 2112 300165 := join (a:=5953) (n:=960) (m:=1152) (z:=619157) (w:=(-318992)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 4) 4033 4032 97819 := join (a:=4033) (n:=1920) (m:=2112) (z:=(-202346)) (w:=300165) s21_31 s31_42
private theorem s0_42 : Sum (candidate 4) 1 8064 3648 := join (a:=1) (n:=4032) (m:=4032) (z:=(-94171)) (w:=97819) s0_21 s21_42
private theorem s42_43 : Sum (candidate 4) 8065 192 (-394023) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 4) 8257 192 (-148954) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 4) 8065 384 (-542977) := join (a:=8065) (n:=192) (m:=192) (z:=(-394023)) (w:=(-148954)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 4) 8449 192 (-19591) := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 4) 8641 192 (-67955) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 4) 8833 192 2107 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 4) 8641 384 (-65848) := join (a:=8641) (n:=192) (m:=192) (z:=(-67955)) (w:=2107) s45_46 s46_47
private theorem s44_47 : Sum (candidate 4) 8449 576 (-85439) := join (a:=8449) (n:=192) (m:=384) (z:=(-19591)) (w:=(-65848)) s44_45 s45_47
private theorem s42_47 : Sum (candidate 4) 8065 960 (-628416) := join (a:=8065) (n:=384) (m:=576) (z:=(-542977)) (w:=(-85439)) s42_44 s44_47
private theorem s47_48 : Sum (candidate 4) 9025 192 23762 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 4) 9217 192 62589 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 4) 9025 384 86351 := join (a:=9025) (n:=192) (m:=192) (z:=23762) (w:=62589) s47_48 s48_49
private theorem s49_50 : Sum (candidate 4) 9409 192 192047 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 4) 9601 192 211177 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 4) 9793 192 161777 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 4) 9601 384 372954 := join (a:=9601) (n:=192) (m:=192) (z:=211177) (w:=161777) s50_51 s51_52
private theorem s49_52 : Sum (candidate 4) 9409 576 565001 := join (a:=9409) (n:=192) (m:=384) (z:=192047) (w:=372954) s49_50 s50_52
private theorem s47_52 : Sum (candidate 4) 9025 960 651352 := join (a:=9025) (n:=384) (m:=576) (z:=86351) (w:=565001) s47_49 s49_52
private theorem s42_52 : Sum (candidate 4) 8065 1920 22936 := join (a:=8065) (n:=960) (m:=960) (z:=(-628416)) (w:=651352) s42_47 s47_52
private theorem s52_53 : Sum (candidate 4) 9985 192 84434 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 4) 10177 192 54848 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 4) 9985 384 139282 := join (a:=9985) (n:=192) (m:=192) (z:=84434) (w:=54848) s52_53 s53_54
private theorem s54_55 : Sum (candidate 4) 10369 192 126145 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 4) 10561 192 51162 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 4) 10753 192 39602 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 4) 10561 384 90764 := join (a:=10561) (n:=192) (m:=192) (z:=51162) (w:=39602) s55_56 s56_57
private theorem s54_57 : Sum (candidate 4) 10369 576 216909 := join (a:=10369) (n:=192) (m:=384) (z:=126145) (w:=90764) s54_55 s55_57
private theorem s52_57 : Sum (candidate 4) 9985 960 356191 := join (a:=9985) (n:=384) (m:=576) (z:=139282) (w:=216909) s52_54 s54_57
private theorem s57_58 : Sum (candidate 4) 10945 192 70733 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 4) 11137 192 72208 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 4) 11329 192 (-40697) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 4) 11137 384 31511 := join (a:=11137) (n:=192) (m:=192) (z:=72208) (w:=(-40697)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 4) 10945 576 102244 := join (a:=10945) (n:=192) (m:=384) (z:=70733) (w:=31511) s57_58 s58_60
private theorem s60_61 : Sum (candidate 4) 11521 192 31856 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 4) 11713 192 13970 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 4) 11905 192 (-103965) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 4) 11713 384 (-89995) := join (a:=11713) (n:=192) (m:=192) (z:=13970) (w:=(-103965)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 4) 11521 576 (-58139) := join (a:=11521) (n:=192) (m:=384) (z:=31856) (w:=(-89995)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 4) 10945 1152 44105 := join (a:=10945) (n:=576) (m:=576) (z:=102244) (w:=(-58139)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 4) 9985 2112 400296 := join (a:=9985) (n:=960) (m:=1152) (z:=356191) (w:=44105) s52_57 s57_63
private theorem s42_63 : Sum (candidate 4) 8065 4032 423232 := join (a:=8065) (n:=1920) (m:=2112) (z:=22936) (w:=400296) s42_52 s52_63
private theorem s63_64 : Sum (candidate 4) 12097 192 (-137846) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 4) 12289 192 (-167700) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 4) 12097 384 (-305546) := join (a:=12097) (n:=192) (m:=192) (z:=(-137846)) (w:=(-167700)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 4) 12481 192 (-125755) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 4) 12673 192 (-120685) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 4) 12865 192 (-99940) := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 4) 12673 384 (-220625) := join (a:=12673) (n:=192) (m:=192) (z:=(-120685)) (w:=(-99940)) s66_67 s67_68
private theorem s65_68 : Sum (candidate 4) 12481 576 (-346380) := join (a:=12481) (n:=192) (m:=384) (z:=(-125755)) (w:=(-220625)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 4) 12097 960 (-651926) := join (a:=12097) (n:=384) (m:=576) (z:=(-305546)) (w:=(-346380)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 4) 13057 192 (-64124) := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 4) 13249 192 (-47823) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 4) 13441 192 (-59515) := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 4) 13249 384 (-107338) := join (a:=13249) (n:=192) (m:=192) (z:=(-47823)) (w:=(-59515)) s69_70 s70_71
private theorem s68_71 : Sum (candidate 4) 13057 576 (-171462) := join (a:=13057) (n:=192) (m:=384) (z:=(-64124)) (w:=(-107338)) s68_69 s69_71
private theorem s71_72 : Sum (candidate 4) 13633 192 (-90759) := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 4) 13825 192 (-93407) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 4) 14017 192 (-105120) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 4) 13825 384 (-198527) := join (a:=13825) (n:=192) (m:=192) (z:=(-93407)) (w:=(-105120)) s72_73 s73_74
private theorem s71_74 : Sum (candidate 4) 13633 576 (-289286) := join (a:=13633) (n:=192) (m:=384) (z:=(-90759)) (w:=(-198527)) s71_72 s72_74
private theorem s68_74 : Sum (candidate 4) 13057 1152 (-460748) := join (a:=13057) (n:=576) (m:=576) (z:=(-171462)) (w:=(-289286)) s68_71 s71_74
private theorem s63_74 : Sum (candidate 4) 12097 2112 (-1112674) := join (a:=12097) (n:=960) (m:=1152) (z:=(-651926)) (w:=(-460748)) s63_68 s68_74
private theorem s74_75 : Sum (candidate 4) 14209 192 (-73340) := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 4) 14401 192 9405 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 4) 14209 384 (-63935) := join (a:=14209) (n:=192) (m:=192) (z:=(-73340)) (w:=9405) s74_75 s75_76
private theorem s76_77 : Sum (candidate 4) 14593 192 (-62719) := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 4) 14785 192 38472 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 4) 14977 192 126848 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 4) 14785 384 165320 := join (a:=14785) (n:=192) (m:=192) (z:=38472) (w:=126848) s77_78 s78_79
private theorem s76_79 : Sum (candidate 4) 14593 576 102601 := join (a:=14593) (n:=192) (m:=384) (z:=(-62719)) (w:=165320) s76_77 s77_79
private theorem s74_79 : Sum (candidate 4) 14209 960 38666 := join (a:=14209) (n:=384) (m:=576) (z:=(-63935)) (w:=102601) s74_76 s76_79
private theorem s79_80 : Sum (candidate 4) 15169 192 141401 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 4) 15361 192 148125 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 4) 15553 192 140856 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 4) 15361 384 288981 := join (a:=15361) (n:=192) (m:=192) (z:=148125) (w:=140856) s80_81 s81_82
private theorem s79_82 : Sum (candidate 4) 15169 576 430382 := join (a:=15169) (n:=192) (m:=384) (z:=141401) (w:=288981) s79_80 s80_82
private theorem s82_83 : Sum (candidate 4) 15745 192 137545 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 4) 15937 192 74750 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 4) 16129 192 143813 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 4) 15937 384 218563 := join (a:=15937) (n:=192) (m:=192) (z:=74750) (w:=143813) s83_84 s84_85
private theorem s82_85 : Sum (candidate 4) 15745 576 356108 := join (a:=15745) (n:=192) (m:=384) (z:=137545) (w:=218563) s82_83 s83_85
private theorem s79_85 : Sum (candidate 4) 15169 1152 786490 := join (a:=15169) (n:=576) (m:=576) (z:=430382) (w:=356108) s79_82 s82_85
private theorem s74_85 : Sum (candidate 4) 14209 2112 825156 := join (a:=14209) (n:=960) (m:=1152) (z:=38666) (w:=786490) s74_79 s79_85
private theorem s63_85 : Sum (candidate 4) 12097 4224 (-287518) := join (a:=12097) (n:=2112) (m:=2112) (z:=(-1112674)) (w:=825156) s63_74 s74_85
private theorem s42_85 : Sum (candidate 4) 8065 8256 135714 := join (a:=8065) (n:=4032) (m:=4224) (z:=423232) (w:=(-287518)) s42_63 s63_85
private theorem s0_85 : Sum (candidate 4) 1 16320 139362 := join (a:=1) (n:=8064) (m:=8256) (z:=3648) (w:=135714) s0_42 s42_85
private theorem s85_86 : Sum (candidate 4) 16321 192 108963 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 4) 16513 192 113459 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 4) 16321 384 222422 := join (a:=16321) (n:=192) (m:=192) (z:=108963) (w:=113459) s85_86 s86_87
private theorem s87_88 : Sum (candidate 4) 16705 192 100049 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 4) 16897 192 106791 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 4) 17089 192 68725 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 4) 16897 384 175516 := join (a:=16897) (n:=192) (m:=192) (z:=106791) (w:=68725) s88_89 s89_90
private theorem s87_90 : Sum (candidate 4) 16705 576 275565 := join (a:=16705) (n:=192) (m:=384) (z:=100049) (w:=175516) s87_88 s88_90
private theorem s85_90 : Sum (candidate 4) 16321 960 497987 := join (a:=16321) (n:=384) (m:=576) (z:=222422) (w:=275565) s85_87 s87_90
private theorem s90_91 : Sum (candidate 4) 17281 192 60430 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 4) 17473 192 151672 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 4) 17281 384 212102 := join (a:=17281) (n:=192) (m:=192) (z:=60430) (w:=151672) s90_91 s91_92
private theorem s92_93 : Sum (candidate 4) 17665 192 90148 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 4) 17857 192 218 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 4) 18049 192 (-798) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 4) 17857 384 (-580) := join (a:=17857) (n:=192) (m:=192) (z:=218) (w:=(-798)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 4) 17665 576 89568 := join (a:=17665) (n:=192) (m:=384) (z:=90148) (w:=(-580)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 4) 17281 960 301670 := join (a:=17281) (n:=384) (m:=576) (z:=212102) (w:=89568) s90_92 s92_95
private theorem s85_95 : Sum (candidate 4) 16321 1920 799657 := join (a:=16321) (n:=960) (m:=960) (z:=497987) (w:=301670) s85_90 s90_95
private theorem s95_96 : Sum (candidate 4) 18241 192 (-16432) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 4) 18433 192 20044 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 4) 18241 384 3612 := join (a:=18241) (n:=192) (m:=192) (z:=(-16432)) (w:=20044) s95_96 s96_97
private theorem s97_98 : Sum (candidate 4) 18625 192 (-56201) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 4) 18817 192 (-98695) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 4) 19009 192 (-149982) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 4) 18817 384 (-248677) := join (a:=18817) (n:=192) (m:=192) (z:=(-98695)) (w:=(-149982)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 4) 18625 576 (-304878) := join (a:=18625) (n:=192) (m:=384) (z:=(-56201)) (w:=(-248677)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 4) 18241 960 (-301266) := join (a:=18241) (n:=384) (m:=576) (z:=3612) (w:=(-304878)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 4) 19201 192 (-216725) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 4) 19393 192 (-226739) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 4) 19585 192 (-160811) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 4) 19393 384 (-387550) := join (a:=19393) (n:=192) (m:=192) (z:=(-226739)) (w:=(-160811)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 4) 19201 576 (-604275) := join (a:=19201) (n:=192) (m:=384) (z:=(-216725)) (w:=(-387550)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 4) 19777 192 (-147410) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 4) 19969 192 (-197150) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 4) 20161 192 (-136520) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 4) 19969 384 (-333670) := join (a:=19969) (n:=192) (m:=192) (z:=(-197150)) (w:=(-136520)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 4) 19777 576 (-481080) := join (a:=19777) (n:=192) (m:=384) (z:=(-147410)) (w:=(-333670)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 4) 19201 1152 (-1085355) := join (a:=19201) (n:=576) (m:=576) (z:=(-604275)) (w:=(-481080)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 4) 18241 2112 (-1386621) := join (a:=18241) (n:=960) (m:=1152) (z:=(-301266)) (w:=(-1085355)) s95_100 s100_106
private theorem s85_106 : Sum (candidate 4) 16321 4032 (-586964) := join (a:=16321) (n:=1920) (m:=2112) (z:=799657) (w:=(-1386621)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 4) 20353 192 (-113958) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 4) 20545 192 (-110218) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 4) 20353 384 (-224176) := join (a:=20353) (n:=192) (m:=192) (z:=(-113958)) (w:=(-110218)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 4) 20737 192 (-107490) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 4) 20929 192 (-70602) := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 4) 21121 192 (-113497) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 4) 20929 384 (-184099) := join (a:=20929) (n:=192) (m:=192) (z:=(-70602)) (w:=(-113497)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 4) 20737 576 (-291589) := join (a:=20737) (n:=192) (m:=384) (z:=(-107490)) (w:=(-184099)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 4) 20353 960 (-515765) := join (a:=20353) (n:=384) (m:=576) (z:=(-224176)) (w:=(-291589)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 4) 21313 192 (-120519) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 4) 21505 192 (-72778) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 4) 21697 192 (-404) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 4) 21505 384 (-73182) := join (a:=21505) (n:=192) (m:=192) (z:=(-72778)) (w:=(-404)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 4) 21313 576 (-193701) := join (a:=21313) (n:=192) (m:=384) (z:=(-120519)) (w:=(-73182)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 4) 21889 192 (-23019) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 4) 22081 192 (-15039) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 4) 22273 192 (-17557) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 4) 22081 384 (-32596) := join (a:=22081) (n:=192) (m:=192) (z:=(-15039)) (w:=(-17557)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 4) 21889 576 (-55615) := join (a:=21889) (n:=192) (m:=384) (z:=(-23019)) (w:=(-32596)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 4) 21313 1152 (-249316) := join (a:=21313) (n:=576) (m:=576) (z:=(-193701)) (w:=(-55615)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 4) 20353 2112 (-765081) := join (a:=20353) (n:=960) (m:=1152) (z:=(-515765)) (w:=(-249316)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 4) 22465 192 7791 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 4) 22657 192 37610 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 4) 22465 384 45401 := join (a:=22465) (n:=192) (m:=192) (z:=7791) (w:=37610) s117_118 s118_119
private theorem s119_120 : Sum (candidate 4) 22849 192 80121 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 4) 23041 192 89689 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 4) 23233 192 71807 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 4) 23041 384 161496 := join (a:=23041) (n:=192) (m:=192) (z:=89689) (w:=71807) s120_121 s121_122
private theorem s119_122 : Sum (candidate 4) 22849 576 241617 := join (a:=22849) (n:=192) (m:=384) (z:=80121) (w:=161496) s119_120 s120_122
private theorem s117_122 : Sum (candidate 4) 22465 960 287018 := join (a:=22465) (n:=384) (m:=576) (z:=45401) (w:=241617) s117_119 s119_122
private theorem s122_123 : Sum (candidate 4) 23425 192 123289 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 4) 23617 192 148801 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 4) 23809 192 179656 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 4) 23617 384 328457 := join (a:=23617) (n:=192) (m:=192) (z:=148801) (w:=179656) s123_124 s124_125
private theorem s122_125 : Sum (candidate 4) 23425 576 451746 := join (a:=23425) (n:=192) (m:=384) (z:=123289) (w:=328457) s122_123 s123_125
private theorem s125_126 : Sum (candidate 4) 24001 192 204837 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 4) 24193 192 204730 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 4) 24385 192 209831 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 4) 24193 384 414561 := join (a:=24193) (n:=192) (m:=192) (z:=204730) (w:=209831) s126_127 s127_128
private theorem s125_128 : Sum (candidate 4) 24001 576 619398 := join (a:=24001) (n:=192) (m:=384) (z:=204837) (w:=414561) s125_126 s126_128
private theorem s122_128 : Sum (candidate 4) 23425 1152 1071144 := join (a:=23425) (n:=576) (m:=576) (z:=451746) (w:=619398) s122_125 s125_128
private theorem s117_128 : Sum (candidate 4) 22465 2112 1358162 := join (a:=22465) (n:=960) (m:=1152) (z:=287018) (w:=1071144) s117_122 s122_128
private theorem s106_128 : Sum (candidate 4) 20353 4224 593081 := join (a:=20353) (n:=2112) (m:=2112) (z:=(-765081)) (w:=1358162) s106_117 s117_128
private theorem s85_128 : Sum (candidate 4) 16321 8256 6117 := join (a:=16321) (n:=4032) (m:=4224) (z:=(-586964)) (w:=593081) s85_106 s106_128
private theorem s128_129 : Sum (candidate 4) 24577 192 171057 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 4) 24769 192 185827 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 4) 24577 384 356884 := join (a:=24577) (n:=192) (m:=192) (z:=171057) (w:=185827) s128_129 s129_130
private theorem s130_131 : Sum (candidate 4) 24961 192 178948 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 4) 25153 192 145524 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 4) 25345 192 118011 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 4) 25153 384 263535 := join (a:=25153) (n:=192) (m:=192) (z:=145524) (w:=118011) s131_132 s132_133
private theorem s130_133 : Sum (candidate 4) 24961 576 442483 := join (a:=24961) (n:=192) (m:=384) (z:=178948) (w:=263535) s130_131 s131_133
private theorem s128_133 : Sum (candidate 4) 24577 960 799367 := join (a:=24577) (n:=384) (m:=576) (z:=356884) (w:=442483) s128_130 s130_133
private theorem s133_134 : Sum (candidate 4) 25537 192 64677 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 4) 25729 192 45325 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 4) 25537 384 110002 := join (a:=25537) (n:=192) (m:=192) (z:=64677) (w:=45325) s133_134 s134_135
private theorem s135_136 : Sum (candidate 4) 25921 192 19562 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 4) 26113 192 7350 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 4) 26305 192 303 := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 4) 26113 384 7653 := join (a:=26113) (n:=192) (m:=192) (z:=7350) (w:=303) s136_137 s137_138
private theorem s135_138 : Sum (candidate 4) 25921 576 27215 := join (a:=25921) (n:=192) (m:=384) (z:=19562) (w:=7653) s135_136 s136_138
private theorem s133_138 : Sum (candidate 4) 25537 960 137217 := join (a:=25537) (n:=384) (m:=576) (z:=110002) (w:=27215) s133_135 s135_138
private theorem s128_138 : Sum (candidate 4) 24577 1920 936584 := join (a:=24577) (n:=960) (m:=960) (z:=799367) (w:=137217) s128_133 s133_138
private theorem s138_139 : Sum (candidate 4) 26497 192 (-32307) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 4) 26689 192 (-78102) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 4) 26497 384 (-110409) := join (a:=26497) (n:=192) (m:=192) (z:=(-32307)) (w:=(-78102)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 4) 26881 192 (-64028) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 4) 27073 192 (-67088) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 4) 27265 192 (-66547) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 4) 27073 384 (-133635) := join (a:=27073) (n:=192) (m:=192) (z:=(-67088)) (w:=(-66547)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 4) 26881 576 (-197663) := join (a:=26881) (n:=192) (m:=384) (z:=(-64028)) (w:=(-133635)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 4) 26497 960 (-308072) := join (a:=26497) (n:=384) (m:=576) (z:=(-110409)) (w:=(-197663)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 4) 27457 192 (-59486) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 4) 27649 192 (-60627) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 4) 27841 192 (-93159) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 4) 27649 384 (-153786) := join (a:=27649) (n:=192) (m:=192) (z:=(-60627)) (w:=(-93159)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 4) 27457 576 (-213272) := join (a:=27457) (n:=192) (m:=384) (z:=(-59486)) (w:=(-153786)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 4) 28033 192 (-87255) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 4) 28225 192 (-144076) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 4) 28417 192 (-136131) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 4) 28225 384 (-280207) := join (a:=28225) (n:=192) (m:=192) (z:=(-144076)) (w:=(-136131)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 4) 28033 576 (-367462) := join (a:=28033) (n:=192) (m:=384) (z:=(-87255)) (w:=(-280207)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 4) 27457 1152 (-580734) := join (a:=27457) (n:=576) (m:=576) (z:=(-213272)) (w:=(-367462)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 4) 26497 2112 (-888806) := join (a:=26497) (n:=960) (m:=1152) (z:=(-308072)) (w:=(-580734)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 4) 24577 4032 47778 := join (a:=24577) (n:=1920) (m:=2112) (z:=936584) (w:=(-888806)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 4) 28609 192 (-132684) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 4) 28801 192 (-78409) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 4) 28609 384 (-211093) := join (a:=28609) (n:=192) (m:=192) (z:=(-132684)) (w:=(-78409)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 4) 28993 192 (-21361) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 4) 29185 192 36562 := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 4) 29377 192 33581 := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 4) 29185 384 70143 := join (a:=29185) (n:=192) (m:=192) (z:=36562) (w:=33581) s152_153 s153_154
private theorem s151_154 : Sum (candidate 4) 28993 576 48782 := join (a:=28993) (n:=192) (m:=384) (z:=(-21361)) (w:=70143) s151_152 s152_154
private theorem s149_154 : Sum (candidate 4) 28609 960 (-162311) := join (a:=28609) (n:=384) (m:=576) (z:=(-211093)) (w:=48782) s149_151 s151_154
private theorem s154_155 : Sum (candidate 4) 29569 192 18331 := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 4) 29761 192 (-7548) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 4) 29953 192 (-3176) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 4) 29761 384 (-10724) := join (a:=29761) (n:=192) (m:=192) (z:=(-7548)) (w:=(-3176)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 4) 29569 576 7607 := join (a:=29569) (n:=192) (m:=384) (z:=18331) (w:=(-10724)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 4) 30145 192 (-22324) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 4) 30337 192 10037 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 4) 30529 192 52687 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 4) 30337 384 62724 := join (a:=30337) (n:=192) (m:=192) (z:=10037) (w:=52687) s158_159 s159_160
private theorem s157_160 : Sum (candidate 4) 30145 576 40400 := join (a:=30145) (n:=192) (m:=384) (z:=(-22324)) (w:=62724) s157_158 s158_160
private theorem s154_160 : Sum (candidate 4) 29569 1152 48007 := join (a:=29569) (n:=576) (m:=576) (z:=7607) (w:=40400) s154_157 s157_160
private theorem s149_160 : Sum (candidate 4) 28609 2112 (-114304) := join (a:=28609) (n:=960) (m:=1152) (z:=(-162311)) (w:=48007) s149_154 s154_160
private theorem s160_161 : Sum (candidate 4) 30721 192 21593 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 4) 30913 192 (-23711) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 4) 30721 384 (-2118) := join (a:=30721) (n:=192) (m:=192) (z:=21593) (w:=(-23711)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 4) 31105 192 (-33964) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 4) 31297 192 (-35111) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 4) 31489 192 (-36400) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 4) 31297 384 (-71511) := join (a:=31297) (n:=192) (m:=192) (z:=(-35111)) (w:=(-36400)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 4) 31105 576 (-105475) := join (a:=31105) (n:=192) (m:=384) (z:=(-33964)) (w:=(-71511)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 4) 30721 960 (-107593) := join (a:=30721) (n:=384) (m:=576) (z:=(-2118)) (w:=(-105475)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 4) 31681 192 (-28447) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 4) 31873 192 (-1973) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 4) 32065 192 (-3981) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 4) 31873 384 (-5954) := join (a:=31873) (n:=192) (m:=192) (z:=(-1973)) (w:=(-3981)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 4) 31681 576 (-34401) := join (a:=31681) (n:=192) (m:=384) (z:=(-28447)) (w:=(-5954)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 4) 32257 192 (-45052) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 4) 32449 192 (-46277) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 4) 32641 128 (-33721) := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 4) 32449 320 (-79998) := join (a:=32449) (n:=192) (m:=128) (z:=(-46277)) (w:=(-33721)) s169_170 s170_171
private theorem s168_171 : Sum (candidate 4) 32257 512 (-125050) := join (a:=32257) (n:=192) (m:=320) (z:=(-45052)) (w:=(-79998)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 4) 31681 1088 (-159451) := join (a:=31681) (n:=576) (m:=512) (z:=(-34401)) (w:=(-125050)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 4) 30721 2048 (-267044) := join (a:=30721) (n:=960) (m:=1088) (z:=(-107593)) (w:=(-159451)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 4) 28609 4160 (-381348) := join (a:=28609) (n:=2112) (m:=2048) (z:=(-114304)) (w:=(-267044)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 4) 24577 8192 (-333570) := join (a:=24577) (n:=4032) (m:=4160) (z:=47778) (w:=(-381348)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 4) 16321 16448 (-327453) := join (a:=16321) (n:=8256) (m:=8192) (z:=6117) (w:=(-333570)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 4) 1 32768 (-188091) := join (a:=1) (n:=16320) (m:=16448) (z:=139362) (w:=(-327453)) s0_85 s85_171
public theorem bound : Sum (candidate 4) 1 32768 (-188091) := s0_171
end ButheNumeric.Rect.RectHead4Part00
