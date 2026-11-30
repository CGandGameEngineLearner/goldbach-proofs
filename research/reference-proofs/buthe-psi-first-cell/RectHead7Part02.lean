module
public import RectOps
namespace ButheNumeric.Rect.RectHead7Part02
private theorem s0_1 : Sum (candidate 7) 65537 192 (-63515) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 7) 65729 192 (-66875) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 7) 65537 384 (-130390) := join (a:=65537) (n:=192) (m:=192) (z:=(-63515)) (w:=(-66875)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 7) 65921 192 (-75875) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 7) 66113 192 (-90822) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 7) 66305 192 (-76702) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 7) 66113 384 (-167524) := join (a:=66113) (n:=192) (m:=192) (z:=(-90822)) (w:=(-76702)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 7) 65921 576 (-243399) := join (a:=65921) (n:=192) (m:=384) (z:=(-75875)) (w:=(-167524)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 7) 65537 960 (-373789) := join (a:=65537) (n:=384) (m:=576) (z:=(-130390)) (w:=(-243399)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 7) 66497 192 (-79096) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 7) 66689 192 (-72401) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 7) 66497 384 (-151497) := join (a:=66497) (n:=192) (m:=192) (z:=(-79096)) (w:=(-72401)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 7) 66881 192 (-84435) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 7) 67073 192 (-80957) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 7) 67265 192 (-76297) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 7) 67073 384 (-157254) := join (a:=67073) (n:=192) (m:=192) (z:=(-80957)) (w:=(-76297)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 7) 66881 576 (-241689) := join (a:=66881) (n:=192) (m:=384) (z:=(-84435)) (w:=(-157254)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 7) 66497 960 (-393186) := join (a:=66497) (n:=384) (m:=576) (z:=(-151497)) (w:=(-241689)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 7) 65537 1920 (-766975) := join (a:=65537) (n:=960) (m:=960) (z:=(-373789)) (w:=(-393186)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 7) 67457 192 (-81817) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 7) 67649 192 (-89252) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 7) 67457 384 (-171069) := join (a:=67457) (n:=192) (m:=192) (z:=(-81817)) (w:=(-89252)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 7) 67841 192 (-78247) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 7) 68033 192 (-69172) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 7) 68225 192 (-65731) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 7) 68033 384 (-134903) := join (a:=68033) (n:=192) (m:=192) (z:=(-69172)) (w:=(-65731)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 7) 67841 576 (-213150) := join (a:=67841) (n:=192) (m:=384) (z:=(-78247)) (w:=(-134903)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 7) 67457 960 (-384219) := join (a:=67457) (n:=384) (m:=576) (z:=(-171069)) (w:=(-213150)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 7) 68417 192 (-64661) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 7) 68609 192 (-59256) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 7) 68801 192 (-60905) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 7) 68609 384 (-120161) := join (a:=68609) (n:=192) (m:=192) (z:=(-59256)) (w:=(-60905)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 7) 68417 576 (-184822) := join (a:=68417) (n:=192) (m:=384) (z:=(-64661)) (w:=(-120161)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 7) 68993 192 (-61958) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 7) 69185 192 (-49784) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 7) 69377 192 (-55365) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 7) 69185 384 (-105149) := join (a:=69185) (n:=192) (m:=192) (z:=(-49784)) (w:=(-55365)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 7) 68993 576 (-167107) := join (a:=68993) (n:=192) (m:=384) (z:=(-61958)) (w:=(-105149)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 7) 68417 1152 (-351929) := join (a:=68417) (n:=576) (m:=576) (z:=(-184822)) (w:=(-167107)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 7) 67457 2112 (-736148) := join (a:=67457) (n:=960) (m:=1152) (z:=(-384219)) (w:=(-351929)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 7) 65537 4032 (-1503123) := join (a:=65537) (n:=1920) (m:=2112) (z:=(-766975)) (w:=(-736148)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 7) 69569 192 (-52070) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 7) 69761 192 (-54923) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 7) 69569 384 (-106993) := join (a:=69569) (n:=192) (m:=192) (z:=(-52070)) (w:=(-54923)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 7) 69953 192 (-66114) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 7) 70145 192 (-77292) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 7) 70337 192 (-61891) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 7) 70145 384 (-139183) := join (a:=70145) (n:=192) (m:=192) (z:=(-77292)) (w:=(-61891)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 7) 69953 576 (-205297) := join (a:=69953) (n:=192) (m:=384) (z:=(-66114)) (w:=(-139183)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 7) 69569 960 (-312290) := join (a:=69569) (n:=384) (m:=576) (z:=(-106993)) (w:=(-205297)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 7) 70529 192 (-66386) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 7) 70721 192 (-66003) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 7) 70529 384 (-132389) := join (a:=70529) (n:=192) (m:=192) (z:=(-66386)) (w:=(-66003)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 7) 70913 192 (-62292) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 7) 71105 192 (-55348) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 7) 71297 192 (-48362) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 7) 71105 384 (-103710) := join (a:=71105) (n:=192) (m:=192) (z:=(-55348)) (w:=(-48362)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 7) 70913 576 (-166002) := join (a:=70913) (n:=192) (m:=384) (z:=(-62292)) (w:=(-103710)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 7) 70529 960 (-298391) := join (a:=70529) (n:=384) (m:=576) (z:=(-132389)) (w:=(-166002)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 7) 69569 1920 (-610681) := join (a:=69569) (n:=960) (m:=960) (z:=(-312290)) (w:=(-298391)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 7) 71489 192 (-44043) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 7) 71681 192 (-51807) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 7) 71489 384 (-95850) := join (a:=71489) (n:=192) (m:=192) (z:=(-44043)) (w:=(-51807)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 7) 71873 192 (-49357) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 7) 72065 192 (-35585) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 7) 72257 192 (-36073) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 7) 72065 384 (-71658) := join (a:=72065) (n:=192) (m:=192) (z:=(-35585)) (w:=(-36073)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 7) 71873 576 (-121015) := join (a:=71873) (n:=192) (m:=384) (z:=(-49357)) (w:=(-71658)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 7) 71489 960 (-216865) := join (a:=71489) (n:=384) (m:=576) (z:=(-95850)) (w:=(-121015)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 7) 72449 192 (-48862) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 7) 72641 192 (-55611) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 7) 72833 192 (-55029) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 7) 72641 384 (-110640) := join (a:=72641) (n:=192) (m:=192) (z:=(-55611)) (w:=(-55029)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 7) 72449 576 (-159502) := join (a:=72449) (n:=192) (m:=384) (z:=(-48862)) (w:=(-110640)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 7) 73025 192 (-48842) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 7) 73217 192 (-45632) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 7) 73409 192 (-35753) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 7) 73217 384 (-81385) := join (a:=73217) (n:=192) (m:=192) (z:=(-45632)) (w:=(-35753)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 7) 73025 576 (-130227) := join (a:=73025) (n:=192) (m:=384) (z:=(-48842)) (w:=(-81385)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 7) 72449 1152 (-289729) := join (a:=72449) (n:=576) (m:=576) (z:=(-159502)) (w:=(-130227)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 7) 71489 2112 (-506594) := join (a:=71489) (n:=960) (m:=1152) (z:=(-216865)) (w:=(-289729)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 7) 69569 4032 (-1117275) := join (a:=69569) (n:=1920) (m:=2112) (z:=(-610681)) (w:=(-506594)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 7) 65537 8064 (-2620398) := join (a:=65537) (n:=4032) (m:=4032) (z:=(-1503123)) (w:=(-1117275)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 7) 73601 192 (-44640) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 7) 73793 192 (-44093) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 7) 73601 384 (-88733) := join (a:=73601) (n:=192) (m:=192) (z:=(-44640)) (w:=(-44093)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 7) 73985 192 (-38628) := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 7) 74177 192 (-29680) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 7) 74369 192 (-29824) := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 7) 74177 384 (-59504) := join (a:=74177) (n:=192) (m:=192) (z:=(-29680)) (w:=(-29824)) s45_46 s46_47
private theorem s44_47 : Sum (candidate 7) 73985 576 (-98132) := join (a:=73985) (n:=192) (m:=384) (z:=(-38628)) (w:=(-59504)) s44_45 s45_47
private theorem s42_47 : Sum (candidate 7) 73601 960 (-186865) := join (a:=73601) (n:=384) (m:=576) (z:=(-88733)) (w:=(-98132)) s42_44 s44_47
private theorem s47_48 : Sum (candidate 7) 74561 192 (-10937) := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 7) 74753 192 6195 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 7) 74561 384 (-4742) := join (a:=74561) (n:=192) (m:=192) (z:=(-10937)) (w:=6195) s47_48 s48_49
private theorem s49_50 : Sum (candidate 7) 74945 192 4405 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 7) 75137 192 3434 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 7) 75329 192 8873 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 7) 75137 384 12307 := join (a:=75137) (n:=192) (m:=192) (z:=3434) (w:=8873) s50_51 s51_52
private theorem s49_52 : Sum (candidate 7) 74945 576 16712 := join (a:=74945) (n:=192) (m:=384) (z:=4405) (w:=12307) s49_50 s50_52
private theorem s47_52 : Sum (candidate 7) 74561 960 11970 := join (a:=74561) (n:=384) (m:=576) (z:=(-4742)) (w:=16712) s47_49 s49_52
private theorem s42_52 : Sum (candidate 7) 73601 1920 (-174895) := join (a:=73601) (n:=960) (m:=960) (z:=(-186865)) (w:=11970) s42_47 s47_52
private theorem s52_53 : Sum (candidate 7) 75521 192 15017 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 7) 75713 192 17171 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 7) 75521 384 32188 := join (a:=75521) (n:=192) (m:=192) (z:=15017) (w:=17171) s52_53 s53_54
private theorem s54_55 : Sum (candidate 7) 75905 192 22103 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 7) 76097 192 31825 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 7) 76289 192 24786 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 7) 76097 384 56611 := join (a:=76097) (n:=192) (m:=192) (z:=31825) (w:=24786) s55_56 s56_57
private theorem s54_57 : Sum (candidate 7) 75905 576 78714 := join (a:=75905) (n:=192) (m:=384) (z:=22103) (w:=56611) s54_55 s55_57
private theorem s52_57 : Sum (candidate 7) 75521 960 110902 := join (a:=75521) (n:=384) (m:=576) (z:=32188) (w:=78714) s52_54 s54_57
private theorem s57_58 : Sum (candidate 7) 76481 192 31205 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 7) 76673 192 34794 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 7) 76865 192 51351 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 7) 76673 384 86145 := join (a:=76673) (n:=192) (m:=192) (z:=34794) (w:=51351) s58_59 s59_60
private theorem s57_60 : Sum (candidate 7) 76481 576 117350 := join (a:=76481) (n:=192) (m:=384) (z:=31205) (w:=86145) s57_58 s58_60
private theorem s60_61 : Sum (candidate 7) 77057 192 69122 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 7) 77249 192 64896 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 7) 77441 192 66406 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 7) 77249 384 131302 := join (a:=77249) (n:=192) (m:=192) (z:=64896) (w:=66406) s61_62 s62_63
private theorem s60_63 : Sum (candidate 7) 77057 576 200424 := join (a:=77057) (n:=192) (m:=384) (z:=69122) (w:=131302) s60_61 s61_63
private theorem s57_63 : Sum (candidate 7) 76481 1152 317774 := join (a:=76481) (n:=576) (m:=576) (z:=117350) (w:=200424) s57_60 s60_63
private theorem s52_63 : Sum (candidate 7) 75521 2112 428676 := join (a:=75521) (n:=960) (m:=1152) (z:=110902) (w:=317774) s52_57 s57_63
private theorem s42_63 : Sum (candidate 7) 73601 4032 253781 := join (a:=73601) (n:=1920) (m:=2112) (z:=(-174895)) (w:=428676) s42_52 s52_63
private theorem s63_64 : Sum (candidate 7) 77633 192 59045 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 7) 77825 192 50085 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 7) 77633 384 109130 := join (a:=77633) (n:=192) (m:=192) (z:=59045) (w:=50085) s63_64 s64_65
private theorem s65_66 : Sum (candidate 7) 78017 192 56524 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 7) 78209 192 67632 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 7) 78401 192 76222 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 7) 78209 384 143854 := join (a:=78209) (n:=192) (m:=192) (z:=67632) (w:=76222) s66_67 s67_68
private theorem s65_68 : Sum (candidate 7) 78017 576 200378 := join (a:=78017) (n:=192) (m:=384) (z:=56524) (w:=143854) s65_66 s66_68
private theorem s63_68 : Sum (candidate 7) 77633 960 309508 := join (a:=77633) (n:=384) (m:=576) (z:=109130) (w:=200378) s63_65 s65_68
private theorem s68_69 : Sum (candidate 7) 78593 192 69483 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 7) 78785 192 72104 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 7) 78977 192 73674 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 7) 78785 384 145778 := join (a:=78785) (n:=192) (m:=192) (z:=72104) (w:=73674) s69_70 s70_71
private theorem s68_71 : Sum (candidate 7) 78593 576 215261 := join (a:=78593) (n:=192) (m:=384) (z:=69483) (w:=145778) s68_69 s69_71
private theorem s71_72 : Sum (candidate 7) 79169 192 80945 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 7) 79361 192 92571 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 7) 79553 192 100651 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 7) 79361 384 193222 := join (a:=79361) (n:=192) (m:=192) (z:=92571) (w:=100651) s72_73 s73_74
private theorem s71_74 : Sum (candidate 7) 79169 576 274167 := join (a:=79169) (n:=192) (m:=384) (z:=80945) (w:=193222) s71_72 s72_74
private theorem s68_74 : Sum (candidate 7) 78593 1152 489428 := join (a:=78593) (n:=576) (m:=576) (z:=215261) (w:=274167) s68_71 s71_74
private theorem s63_74 : Sum (candidate 7) 77633 2112 798936 := join (a:=77633) (n:=960) (m:=1152) (z:=309508) (w:=489428) s63_68 s68_74
private theorem s74_75 : Sum (candidate 7) 79745 192 96051 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 7) 79937 192 88500 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 7) 79745 384 184551 := join (a:=79745) (n:=192) (m:=192) (z:=96051) (w:=88500) s74_75 s75_76
private theorem s76_77 : Sum (candidate 7) 80129 192 85096 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 7) 80321 192 87097 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 7) 80513 192 88316 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 7) 80321 384 175413 := join (a:=80321) (n:=192) (m:=192) (z:=87097) (w:=88316) s77_78 s78_79
private theorem s76_79 : Sum (candidate 7) 80129 576 260509 := join (a:=80129) (n:=192) (m:=384) (z:=85096) (w:=175413) s76_77 s77_79
private theorem s74_79 : Sum (candidate 7) 79745 960 445060 := join (a:=79745) (n:=384) (m:=576) (z:=184551) (w:=260509) s74_76 s76_79
private theorem s79_80 : Sum (candidate 7) 80705 192 83284 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 7) 80897 192 86596 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 7) 81089 192 69074 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 7) 80897 384 155670 := join (a:=80897) (n:=192) (m:=192) (z:=86596) (w:=69074) s80_81 s81_82
private theorem s79_82 : Sum (candidate 7) 80705 576 238954 := join (a:=80705) (n:=192) (m:=384) (z:=83284) (w:=155670) s79_80 s80_82
private theorem s82_83 : Sum (candidate 7) 81281 192 53573 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 7) 81473 192 54232 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 7) 81665 192 60927 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 7) 81473 384 115159 := join (a:=81473) (n:=192) (m:=192) (z:=54232) (w:=60927) s83_84 s84_85
private theorem s82_85 : Sum (candidate 7) 81281 576 168732 := join (a:=81281) (n:=192) (m:=384) (z:=53573) (w:=115159) s82_83 s83_85
private theorem s79_85 : Sum (candidate 7) 80705 1152 407686 := join (a:=80705) (n:=576) (m:=576) (z:=238954) (w:=168732) s79_82 s82_85
private theorem s74_85 : Sum (candidate 7) 79745 2112 852746 := join (a:=79745) (n:=960) (m:=1152) (z:=445060) (w:=407686) s74_79 s79_85
private theorem s63_85 : Sum (candidate 7) 77633 4224 1651682 := join (a:=77633) (n:=2112) (m:=2112) (z:=798936) (w:=852746) s63_74 s74_85
private theorem s42_85 : Sum (candidate 7) 73601 8256 1905463 := join (a:=73601) (n:=4032) (m:=4224) (z:=253781) (w:=1651682) s42_63 s63_85
private theorem s0_85 : Sum (candidate 7) 65537 16320 (-714935) := join (a:=65537) (n:=8064) (m:=8256) (z:=(-2620398)) (w:=1905463) s0_42 s42_85
private theorem s85_86 : Sum (candidate 7) 81857 192 64150 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 7) 82049 192 66410 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 7) 81857 384 130560 := join (a:=81857) (n:=192) (m:=192) (z:=64150) (w:=66410) s85_86 s86_87
private theorem s87_88 : Sum (candidate 7) 82241 192 60807 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 7) 82433 192 51183 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 7) 82625 192 41426 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 7) 82433 384 92609 := join (a:=82433) (n:=192) (m:=192) (z:=51183) (w:=41426) s88_89 s89_90
private theorem s87_90 : Sum (candidate 7) 82241 576 153416 := join (a:=82241) (n:=192) (m:=384) (z:=60807) (w:=92609) s87_88 s88_90
private theorem s85_90 : Sum (candidate 7) 81857 960 283976 := join (a:=81857) (n:=384) (m:=576) (z:=130560) (w:=153416) s85_87 s87_90
private theorem s90_91 : Sum (candidate 7) 82817 192 30699 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 7) 83009 192 24410 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 7) 82817 384 55109 := join (a:=82817) (n:=192) (m:=192) (z:=30699) (w:=24410) s90_91 s91_92
private theorem s92_93 : Sum (candidate 7) 83201 192 22508 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 7) 83393 192 11666 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 7) 83585 192 12301 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 7) 83393 384 23967 := join (a:=83393) (n:=192) (m:=192) (z:=11666) (w:=12301) s93_94 s94_95
private theorem s92_95 : Sum (candidate 7) 83201 576 46475 := join (a:=83201) (n:=192) (m:=384) (z:=22508) (w:=23967) s92_93 s93_95
private theorem s90_95 : Sum (candidate 7) 82817 960 101584 := join (a:=82817) (n:=384) (m:=576) (z:=55109) (w:=46475) s90_92 s92_95
private theorem s85_95 : Sum (candidate 7) 81857 1920 385560 := join (a:=81857) (n:=960) (m:=960) (z:=283976) (w:=101584) s85_90 s90_95
private theorem s95_96 : Sum (candidate 7) 83777 192 14448 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 7) 83969 192 25036 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 7) 83777 384 39484 := join (a:=83777) (n:=192) (m:=192) (z:=14448) (w:=25036) s95_96 s96_97
private theorem s97_98 : Sum (candidate 7) 84161 192 36845 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 7) 84353 192 41693 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 7) 84545 192 34747 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 7) 84353 384 76440 := join (a:=84353) (n:=192) (m:=192) (z:=41693) (w:=34747) s98_99 s99_100
private theorem s97_100 : Sum (candidate 7) 84161 576 113285 := join (a:=84161) (n:=192) (m:=384) (z:=36845) (w:=76440) s97_98 s98_100
private theorem s95_100 : Sum (candidate 7) 83777 960 152769 := join (a:=83777) (n:=384) (m:=576) (z:=39484) (w:=113285) s95_97 s97_100
private theorem s100_101 : Sum (candidate 7) 84737 192 29977 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 7) 84929 192 20455 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 7) 85121 192 20071 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 7) 84929 384 40526 := join (a:=84929) (n:=192) (m:=192) (z:=20455) (w:=20071) s101_102 s102_103
private theorem s100_103 : Sum (candidate 7) 84737 576 70503 := join (a:=84737) (n:=192) (m:=384) (z:=29977) (w:=40526) s100_101 s101_103
private theorem s103_104 : Sum (candidate 7) 85313 192 26742 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 7) 85505 192 25257 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 7) 85697 192 33245 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 7) 85505 384 58502 := join (a:=85505) (n:=192) (m:=192) (z:=25257) (w:=33245) s104_105 s105_106
private theorem s103_106 : Sum (candidate 7) 85313 576 85244 := join (a:=85313) (n:=192) (m:=384) (z:=26742) (w:=58502) s103_104 s104_106
private theorem s100_106 : Sum (candidate 7) 84737 1152 155747 := join (a:=84737) (n:=576) (m:=576) (z:=70503) (w:=85244) s100_103 s103_106
private theorem s95_106 : Sum (candidate 7) 83777 2112 308516 := join (a:=83777) (n:=960) (m:=1152) (z:=152769) (w:=155747) s95_100 s100_106
private theorem s85_106 : Sum (candidate 7) 81857 4032 694076 := join (a:=81857) (n:=1920) (m:=2112) (z:=385560) (w:=308516) s85_95 s95_106
private theorem s106_107 : Sum (candidate 7) 85889 192 30844 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 7) 86081 192 29347 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 7) 85889 384 60191 := join (a:=85889) (n:=192) (m:=192) (z:=30844) (w:=29347) s106_107 s107_108
private theorem s108_109 : Sum (candidate 7) 86273 192 42902 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 7) 86465 192 39577 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 7) 86657 192 37767 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 7) 86465 384 77344 := join (a:=86465) (n:=192) (m:=192) (z:=39577) (w:=37767) s109_110 s110_111
private theorem s108_111 : Sum (candidate 7) 86273 576 120246 := join (a:=86273) (n:=192) (m:=384) (z:=42902) (w:=77344) s108_109 s109_111
private theorem s106_111 : Sum (candidate 7) 85889 960 180437 := join (a:=85889) (n:=384) (m:=576) (z:=60191) (w:=120246) s106_108 s108_111
private theorem s111_112 : Sum (candidate 7) 86849 192 32270 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 7) 87041 192 21446 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 7) 87233 192 10747 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 7) 87041 384 32193 := join (a:=87041) (n:=192) (m:=192) (z:=21446) (w:=10747) s112_113 s113_114
private theorem s111_114 : Sum (candidate 7) 86849 576 64463 := join (a:=86849) (n:=192) (m:=384) (z:=32270) (w:=32193) s111_112 s112_114
private theorem s114_115 : Sum (candidate 7) 87425 192 22521 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 7) 87617 192 27351 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 7) 87809 192 39258 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 7) 87617 384 66609 := join (a:=87617) (n:=192) (m:=192) (z:=27351) (w:=39258) s115_116 s116_117
private theorem s114_117 : Sum (candidate 7) 87425 576 89130 := join (a:=87425) (n:=192) (m:=384) (z:=22521) (w:=66609) s114_115 s115_117
private theorem s111_117 : Sum (candidate 7) 86849 1152 153593 := join (a:=86849) (n:=576) (m:=576) (z:=64463) (w:=89130) s111_114 s114_117
private theorem s106_117 : Sum (candidate 7) 85889 2112 334030 := join (a:=85889) (n:=960) (m:=1152) (z:=180437) (w:=153593) s106_111 s111_117
private theorem s117_118 : Sum (candidate 7) 88001 192 37273 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 7) 88193 192 35014 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 7) 88001 384 72287 := join (a:=88001) (n:=192) (m:=192) (z:=37273) (w:=35014) s117_118 s118_119
private theorem s119_120 : Sum (candidate 7) 88385 192 38163 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 7) 88577 192 35165 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 7) 88769 192 21185 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 7) 88577 384 56350 := join (a:=88577) (n:=192) (m:=192) (z:=35165) (w:=21185) s120_121 s121_122
private theorem s119_122 : Sum (candidate 7) 88385 576 94513 := join (a:=88385) (n:=192) (m:=384) (z:=38163) (w:=56350) s119_120 s120_122
private theorem s117_122 : Sum (candidate 7) 88001 960 166800 := join (a:=88001) (n:=384) (m:=576) (z:=72287) (w:=94513) s117_119 s119_122
private theorem s122_123 : Sum (candidate 7) 88961 192 29519 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 7) 89153 192 32660 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 7) 89345 192 29956 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 7) 89153 384 62616 := join (a:=89153) (n:=192) (m:=192) (z:=32660) (w:=29956) s123_124 s124_125
private theorem s122_125 : Sum (candidate 7) 88961 576 92135 := join (a:=88961) (n:=192) (m:=384) (z:=29519) (w:=62616) s122_123 s123_125
private theorem s125_126 : Sum (candidate 7) 89537 192 34227 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 7) 89729 192 29099 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 7) 89921 192 19950 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 7) 89729 384 49049 := join (a:=89729) (n:=192) (m:=192) (z:=29099) (w:=19950) s126_127 s127_128
private theorem s125_128 : Sum (candidate 7) 89537 576 83276 := join (a:=89537) (n:=192) (m:=384) (z:=34227) (w:=49049) s125_126 s126_128
private theorem s122_128 : Sum (candidate 7) 88961 1152 175411 := join (a:=88961) (n:=576) (m:=576) (z:=92135) (w:=83276) s122_125 s125_128
private theorem s117_128 : Sum (candidate 7) 88001 2112 342211 := join (a:=88001) (n:=960) (m:=1152) (z:=166800) (w:=175411) s117_122 s122_128
private theorem s106_128 : Sum (candidate 7) 85889 4224 676241 := join (a:=85889) (n:=2112) (m:=2112) (z:=334030) (w:=342211) s106_117 s117_128
private theorem s85_128 : Sum (candidate 7) 81857 8256 1370317 := join (a:=81857) (n:=4032) (m:=4224) (z:=694076) (w:=676241) s85_106 s106_128
private theorem s128_129 : Sum (candidate 7) 90113 192 15812 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 7) 90305 192 14453 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 7) 90113 384 30265 := join (a:=90113) (n:=192) (m:=192) (z:=15812) (w:=14453) s128_129 s129_130
private theorem s130_131 : Sum (candidate 7) 90497 192 2632 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 7) 90689 192 (-2094) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 7) 90881 192 5985 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 7) 90689 384 3891 := join (a:=90689) (n:=192) (m:=192) (z:=(-2094)) (w:=5985) s131_132 s132_133
private theorem s130_133 : Sum (candidate 7) 90497 576 6523 := join (a:=90497) (n:=192) (m:=384) (z:=2632) (w:=3891) s130_131 s131_133
private theorem s128_133 : Sum (candidate 7) 90113 960 36788 := join (a:=90113) (n:=384) (m:=576) (z:=30265) (w:=6523) s128_130 s130_133
private theorem s133_134 : Sum (candidate 7) 91073 192 (-2763) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 7) 91265 192 262 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 7) 91073 384 (-2501) := join (a:=91073) (n:=192) (m:=192) (z:=(-2763)) (w:=262) s133_134 s134_135
private theorem s135_136 : Sum (candidate 7) 91457 192 (-10331) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 7) 91649 192 (-11837) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 7) 91841 192 (-14252) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 7) 91649 384 (-26089) := join (a:=91649) (n:=192) (m:=192) (z:=(-11837)) (w:=(-14252)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 7) 91457 576 (-36420) := join (a:=91457) (n:=192) (m:=384) (z:=(-10331)) (w:=(-26089)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 7) 91073 960 (-38921) := join (a:=91073) (n:=384) (m:=576) (z:=(-2501)) (w:=(-36420)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 7) 90113 1920 (-2133) := join (a:=90113) (n:=960) (m:=960) (z:=36788) (w:=(-38921)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 7) 92033 192 (-18994) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 7) 92225 192 (-22686) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 7) 92033 384 (-41680) := join (a:=92033) (n:=192) (m:=192) (z:=(-18994)) (w:=(-22686)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 7) 92417 192 (-23843) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 7) 92609 192 (-29088) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 7) 92801 192 (-35170) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 7) 92609 384 (-64258) := join (a:=92609) (n:=192) (m:=192) (z:=(-29088)) (w:=(-35170)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 7) 92417 576 (-88101) := join (a:=92417) (n:=192) (m:=384) (z:=(-23843)) (w:=(-64258)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 7) 92033 960 (-129781) := join (a:=92033) (n:=384) (m:=576) (z:=(-41680)) (w:=(-88101)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 7) 92993 192 (-31519) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 7) 93185 192 (-38594) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 7) 93377 192 (-46036) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 7) 93185 384 (-84630) := join (a:=93185) (n:=192) (m:=192) (z:=(-38594)) (w:=(-46036)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 7) 92993 576 (-116149) := join (a:=92993) (n:=192) (m:=384) (z:=(-31519)) (w:=(-84630)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 7) 93569 192 (-51919) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 7) 93761 192 (-49545) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 7) 93953 192 (-59496) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 7) 93761 384 (-109041) := join (a:=93761) (n:=192) (m:=192) (z:=(-49545)) (w:=(-59496)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 7) 93569 576 (-160960) := join (a:=93569) (n:=192) (m:=384) (z:=(-51919)) (w:=(-109041)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 7) 92993 1152 (-277109) := join (a:=92993) (n:=576) (m:=576) (z:=(-116149)) (w:=(-160960)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 7) 92033 2112 (-406890) := join (a:=92033) (n:=960) (m:=1152) (z:=(-129781)) (w:=(-277109)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 7) 90113 4032 (-409023) := join (a:=90113) (n:=1920) (m:=2112) (z:=(-2133)) (w:=(-406890)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 7) 94145 192 (-61663) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 7) 94337 192 (-61301) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 7) 94145 384 (-122964) := join (a:=94145) (n:=192) (m:=192) (z:=(-61663)) (w:=(-61301)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 7) 94529 192 (-64097) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 7) 94721 192 (-58616) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 7) 94913 192 (-56767) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 7) 94721 384 (-115383) := join (a:=94721) (n:=192) (m:=192) (z:=(-58616)) (w:=(-56767)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 7) 94529 576 (-179480) := join (a:=94529) (n:=192) (m:=384) (z:=(-64097)) (w:=(-115383)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 7) 94145 960 (-302444) := join (a:=94145) (n:=384) (m:=576) (z:=(-122964)) (w:=(-179480)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 7) 95105 192 (-62448) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 7) 95297 192 (-67641) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 7) 95489 192 (-60971) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 7) 95297 384 (-128612) := join (a:=95297) (n:=192) (m:=192) (z:=(-67641)) (w:=(-60971)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 7) 95105 576 (-191060) := join (a:=95105) (n:=192) (m:=384) (z:=(-62448)) (w:=(-128612)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 7) 95681 192 (-51250) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 7) 95873 192 (-34235) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 7) 96065 192 (-23593) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 7) 95873 384 (-57828) := join (a:=95873) (n:=192) (m:=192) (z:=(-34235)) (w:=(-23593)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 7) 95681 576 (-109078) := join (a:=95681) (n:=192) (m:=384) (z:=(-51250)) (w:=(-57828)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 7) 95105 1152 (-300138) := join (a:=95105) (n:=576) (m:=576) (z:=(-191060)) (w:=(-109078)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 7) 94145 2112 (-602582) := join (a:=94145) (n:=960) (m:=1152) (z:=(-302444)) (w:=(-300138)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 7) 96257 192 (-23426) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 7) 96449 192 (-16152) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 7) 96257 384 (-39578) := join (a:=96257) (n:=192) (m:=192) (z:=(-23426)) (w:=(-16152)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 7) 96641 192 (-8668) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 7) 96833 192 (-10688) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 7) 97025 192 (-4507) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 7) 96833 384 (-15195) := join (a:=96833) (n:=192) (m:=192) (z:=(-10688)) (w:=(-4507)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 7) 96641 576 (-23863) := join (a:=96641) (n:=192) (m:=384) (z:=(-8668)) (w:=(-15195)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 7) 96257 960 (-63441) := join (a:=96257) (n:=384) (m:=576) (z:=(-39578)) (w:=(-23863)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 7) 97217 192 (-15322) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 7) 97409 192 (-13725) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 7) 97601 192 (-15922) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 7) 97409 384 (-29647) := join (a:=97409) (n:=192) (m:=192) (z:=(-13725)) (w:=(-15922)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 7) 97217 576 (-44969) := join (a:=97217) (n:=192) (m:=384) (z:=(-15322)) (w:=(-29647)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 7) 97793 192 (-14222) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 7) 97985 192 (-20617) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 7) 98177 128 (-4003) := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 7) 97985 320 (-24620) := join (a:=97985) (n:=192) (m:=128) (z:=(-20617)) (w:=(-4003)) s169_170 s170_171
private theorem s168_171 : Sum (candidate 7) 97793 512 (-38842) := join (a:=97793) (n:=192) (m:=320) (z:=(-14222)) (w:=(-24620)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 7) 97217 1088 (-83811) := join (a:=97217) (n:=576) (m:=512) (z:=(-44969)) (w:=(-38842)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 7) 96257 2048 (-147252) := join (a:=96257) (n:=960) (m:=1088) (z:=(-63441)) (w:=(-83811)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 7) 94145 4160 (-749834) := join (a:=94145) (n:=2112) (m:=2048) (z:=(-602582)) (w:=(-147252)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 7) 90113 8192 (-1158857) := join (a:=90113) (n:=4032) (m:=4160) (z:=(-409023)) (w:=(-749834)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 7) 81857 16448 211460 := join (a:=81857) (n:=8256) (m:=8192) (z:=1370317) (w:=(-1158857)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 7) 65537 32768 (-503475) := join (a:=65537) (n:=16320) (m:=16448) (z:=(-714935)) (w:=211460) s0_85 s85_171
public theorem bound : Sum (candidate 7) 65537 32768 (-503475) := s0_171
end ButheNumeric.Rect.RectHead7Part02
