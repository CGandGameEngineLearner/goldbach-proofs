module
public import RectOps
namespace ButheNumeric.Rect.RectHead3Part02
private theorem s0_1 : Sum (candidate 3) 65537 192 (-117065) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 3) 65729 192 (-115297) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 3) 65537 384 (-232362) := join (a:=65537) (n:=192) (m:=192) (z:=(-117065)) (w:=(-115297)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 3) 65921 192 (-105235) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 3) 66113 192 (-120645) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 3) 66305 192 (-118499) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 3) 66113 384 (-239144) := join (a:=66113) (n:=192) (m:=192) (z:=(-120645)) (w:=(-118499)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 3) 65921 576 (-344379) := join (a:=65921) (n:=192) (m:=384) (z:=(-105235)) (w:=(-239144)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 3) 65537 960 (-576741) := join (a:=65537) (n:=384) (m:=576) (z:=(-232362)) (w:=(-344379)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 3) 66497 192 (-127520) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 3) 66689 192 (-133843) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 3) 66497 384 (-261363) := join (a:=66497) (n:=192) (m:=192) (z:=(-127520)) (w:=(-133843)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 3) 66881 192 (-128902) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 3) 67073 192 (-135154) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 3) 67265 192 (-114988) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 3) 67073 384 (-250142) := join (a:=67073) (n:=192) (m:=192) (z:=(-135154)) (w:=(-114988)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 3) 66881 576 (-379044) := join (a:=66881) (n:=192) (m:=384) (z:=(-128902)) (w:=(-250142)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 3) 66497 960 (-640407) := join (a:=66497) (n:=384) (m:=576) (z:=(-261363)) (w:=(-379044)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 3) 65537 1920 (-1217148) := join (a:=65537) (n:=960) (m:=960) (z:=(-576741)) (w:=(-640407)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 3) 67457 192 (-101764) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 3) 67649 192 (-91326) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 3) 67457 384 (-193090) := join (a:=67457) (n:=192) (m:=192) (z:=(-101764)) (w:=(-91326)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 3) 67841 192 (-79009) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 3) 68033 192 (-63877) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 3) 68225 192 (-49723) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 3) 68033 384 (-113600) := join (a:=68033) (n:=192) (m:=192) (z:=(-63877)) (w:=(-49723)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 3) 67841 576 (-192609) := join (a:=67841) (n:=192) (m:=384) (z:=(-79009)) (w:=(-113600)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 3) 67457 960 (-385699) := join (a:=67457) (n:=384) (m:=576) (z:=(-193090)) (w:=(-192609)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 3) 68417 192 (-39051) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 3) 68609 192 (-35991) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 3) 68801 192 (-40760) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 3) 68609 384 (-76751) := join (a:=68609) (n:=192) (m:=192) (z:=(-35991)) (w:=(-40760)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 3) 68417 576 (-115802) := join (a:=68417) (n:=192) (m:=384) (z:=(-39051)) (w:=(-76751)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 3) 68993 192 (-27544) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 3) 69185 192 (-18315) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 3) 69377 192 (-12099) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 3) 69185 384 (-30414) := join (a:=69185) (n:=192) (m:=192) (z:=(-18315)) (w:=(-12099)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 3) 68993 576 (-57958) := join (a:=68993) (n:=192) (m:=384) (z:=(-27544)) (w:=(-30414)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 3) 68417 1152 (-173760) := join (a:=68417) (n:=576) (m:=576) (z:=(-115802)) (w:=(-57958)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 3) 67457 2112 (-559459) := join (a:=67457) (n:=960) (m:=1152) (z:=(-385699)) (w:=(-173760)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 3) 65537 4032 (-1776607) := join (a:=65537) (n:=1920) (m:=2112) (z:=(-1217148)) (w:=(-559459)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 3) 69569 192 (-18499) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 3) 69761 192 (-14661) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 3) 69569 384 (-33160) := join (a:=69569) (n:=192) (m:=192) (z:=(-18499)) (w:=(-14661)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 3) 69953 192 (-15846) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 3) 70145 192 (-27476) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 3) 70337 192 (-5159) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 3) 70145 384 (-32635) := join (a:=70145) (n:=192) (m:=192) (z:=(-27476)) (w:=(-5159)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 3) 69953 576 (-48481) := join (a:=69953) (n:=192) (m:=384) (z:=(-15846)) (w:=(-32635)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 3) 69569 960 (-81641) := join (a:=69569) (n:=384) (m:=576) (z:=(-33160)) (w:=(-48481)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 3) 70529 192 (-6066) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 3) 70721 192 (-15201) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 3) 70529 384 (-21267) := join (a:=70529) (n:=192) (m:=192) (z:=(-6066)) (w:=(-15201)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 3) 70913 192 (-9381) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 3) 71105 192 17768 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 3) 71297 192 43688 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 3) 71105 384 61456 := join (a:=71105) (n:=192) (m:=192) (z:=17768) (w:=43688) s29_30 s30_31
private theorem s28_31 : Sum (candidate 3) 70913 576 52075 := join (a:=70913) (n:=192) (m:=384) (z:=(-9381)) (w:=61456) s28_29 s29_31
private theorem s26_31 : Sum (candidate 3) 70529 960 30808 := join (a:=70529) (n:=384) (m:=576) (z:=(-21267)) (w:=52075) s26_28 s28_31
private theorem s21_31 : Sum (candidate 3) 69569 1920 (-50833) := join (a:=69569) (n:=960) (m:=960) (z:=(-81641)) (w:=30808) s21_26 s26_31
private theorem s31_32 : Sum (candidate 3) 71489 192 36607 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 3) 71681 192 31408 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 3) 71489 384 68015 := join (a:=71489) (n:=192) (m:=192) (z:=36607) (w:=31408) s31_32 s32_33
private theorem s33_34 : Sum (candidate 3) 71873 192 44992 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 3) 72065 192 50938 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 3) 72257 192 53162 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 3) 72065 384 104100 := join (a:=72065) (n:=192) (m:=192) (z:=50938) (w:=53162) s34_35 s35_36
private theorem s33_36 : Sum (candidate 3) 71873 576 149092 := join (a:=71873) (n:=192) (m:=384) (z:=44992) (w:=104100) s33_34 s34_36
private theorem s31_36 : Sum (candidate 3) 71489 960 217107 := join (a:=71489) (n:=384) (m:=576) (z:=68015) (w:=149092) s31_33 s33_36
private theorem s36_37 : Sum (candidate 3) 72449 192 48154 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 3) 72641 192 67136 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 3) 72833 192 67519 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 3) 72641 384 134655 := join (a:=72641) (n:=192) (m:=192) (z:=67136) (w:=67519) s37_38 s38_39
private theorem s36_39 : Sum (candidate 3) 72449 576 182809 := join (a:=72449) (n:=192) (m:=384) (z:=48154) (w:=134655) s36_37 s37_39
private theorem s39_40 : Sum (candidate 3) 73025 192 95953 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 3) 73217 192 101937 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 3) 73409 192 81293 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 3) 73217 384 183230 := join (a:=73217) (n:=192) (m:=192) (z:=101937) (w:=81293) s40_41 s41_42
private theorem s39_42 : Sum (candidate 3) 73025 576 279183 := join (a:=73025) (n:=192) (m:=384) (z:=95953) (w:=183230) s39_40 s40_42
private theorem s36_42 : Sum (candidate 3) 72449 1152 461992 := join (a:=72449) (n:=576) (m:=576) (z:=182809) (w:=279183) s36_39 s39_42
private theorem s31_42 : Sum (candidate 3) 71489 2112 679099 := join (a:=71489) (n:=960) (m:=1152) (z:=217107) (w:=461992) s31_36 s36_42
private theorem s21_42 : Sum (candidate 3) 69569 4032 628266 := join (a:=69569) (n:=1920) (m:=2112) (z:=(-50833)) (w:=679099) s21_31 s31_42
private theorem s0_42 : Sum (candidate 3) 65537 8064 (-1148341) := join (a:=65537) (n:=4032) (m:=4032) (z:=(-1776607)) (w:=628266) s0_21 s21_42
private theorem s42_43 : Sum (candidate 3) 73601 192 55696 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 3) 73793 192 46378 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 3) 73601 384 102074 := join (a:=73601) (n:=192) (m:=192) (z:=55696) (w:=46378) s42_43 s43_44
private theorem s44_45 : Sum (candidate 3) 73985 192 41265 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 3) 74177 192 55762 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 3) 74369 192 53377 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 3) 74177 384 109139 := join (a:=74177) (n:=192) (m:=192) (z:=55762) (w:=53377) s45_46 s46_47
private theorem s44_47 : Sum (candidate 3) 73985 576 150404 := join (a:=73985) (n:=192) (m:=384) (z:=41265) (w:=109139) s44_45 s45_47
private theorem s42_47 : Sum (candidate 3) 73601 960 252478 := join (a:=73601) (n:=384) (m:=576) (z:=102074) (w:=150404) s42_44 s44_47
private theorem s47_48 : Sum (candidate 3) 74561 192 47045 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 3) 74753 192 39502 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 3) 74561 384 86547 := join (a:=74561) (n:=192) (m:=192) (z:=47045) (w:=39502) s47_48 s48_49
private theorem s49_50 : Sum (candidate 3) 74945 192 40510 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 3) 75137 192 61574 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 3) 75329 192 81011 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 3) 75137 384 142585 := join (a:=75137) (n:=192) (m:=192) (z:=61574) (w:=81011) s50_51 s51_52
private theorem s49_52 : Sum (candidate 3) 74945 576 183095 := join (a:=74945) (n:=192) (m:=384) (z:=40510) (w:=142585) s49_50 s50_52
private theorem s47_52 : Sum (candidate 3) 74561 960 269642 := join (a:=74561) (n:=384) (m:=576) (z:=86547) (w:=183095) s47_49 s49_52
private theorem s42_52 : Sum (candidate 3) 73601 1920 522120 := join (a:=73601) (n:=960) (m:=960) (z:=252478) (w:=269642) s42_47 s47_52
private theorem s52_53 : Sum (candidate 3) 75521 192 95728 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 3) 75713 192 105728 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 3) 75521 384 201456 := join (a:=75521) (n:=192) (m:=192) (z:=95728) (w:=105728) s52_53 s53_54
private theorem s54_55 : Sum (candidate 3) 75905 192 107666 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 3) 76097 192 103686 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 3) 76289 192 107496 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 3) 76097 384 211182 := join (a:=76097) (n:=192) (m:=192) (z:=103686) (w:=107496) s55_56 s56_57
private theorem s54_57 : Sum (candidate 3) 75905 576 318848 := join (a:=75905) (n:=192) (m:=384) (z:=107666) (w:=211182) s54_55 s55_57
private theorem s52_57 : Sum (candidate 3) 75521 960 520304 := join (a:=75521) (n:=384) (m:=576) (z:=201456) (w:=318848) s52_54 s54_57
private theorem s57_58 : Sum (candidate 3) 76481 192 102702 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 3) 76673 192 96674 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 3) 76865 192 98902 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 3) 76673 384 195576 := join (a:=76673) (n:=192) (m:=192) (z:=96674) (w:=98902) s58_59 s59_60
private theorem s57_60 : Sum (candidate 3) 76481 576 298278 := join (a:=76481) (n:=192) (m:=384) (z:=102702) (w:=195576) s57_58 s58_60
private theorem s60_61 : Sum (candidate 3) 77057 192 103627 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 3) 77249 192 81378 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 3) 77441 192 72698 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 3) 77249 384 154076 := join (a:=77249) (n:=192) (m:=192) (z:=81378) (w:=72698) s61_62 s62_63
private theorem s60_63 : Sum (candidate 3) 77057 576 257703 := join (a:=77057) (n:=192) (m:=384) (z:=103627) (w:=154076) s60_61 s61_63
private theorem s57_63 : Sum (candidate 3) 76481 1152 555981 := join (a:=76481) (n:=576) (m:=576) (z:=298278) (w:=257703) s57_60 s60_63
private theorem s52_63 : Sum (candidate 3) 75521 2112 1076285 := join (a:=75521) (n:=960) (m:=1152) (z:=520304) (w:=555981) s52_57 s57_63
private theorem s42_63 : Sum (candidate 3) 73601 4032 1598405 := join (a:=73601) (n:=1920) (m:=2112) (z:=522120) (w:=1076285) s42_52 s52_63
private theorem s63_64 : Sum (candidate 3) 77633 192 56270 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 3) 77825 192 32898 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 3) 77633 384 89168 := join (a:=77633) (n:=192) (m:=192) (z:=56270) (w:=32898) s63_64 s64_65
private theorem s65_66 : Sum (candidate 3) 78017 192 31577 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 3) 78209 192 31686 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 3) 78401 192 43427 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 3) 78209 384 75113 := join (a:=78209) (n:=192) (m:=192) (z:=31686) (w:=43427) s66_67 s67_68
private theorem s65_68 : Sum (candidate 3) 78017 576 106690 := join (a:=78017) (n:=192) (m:=384) (z:=31577) (w:=75113) s65_66 s66_68
private theorem s63_68 : Sum (candidate 3) 77633 960 195858 := join (a:=77633) (n:=384) (m:=576) (z:=89168) (w:=106690) s63_65 s65_68
private theorem s68_69 : Sum (candidate 3) 78593 192 56775 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 3) 78785 192 64990 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 3) 78977 192 51714 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 3) 78785 384 116704 := join (a:=78785) (n:=192) (m:=192) (z:=64990) (w:=51714) s69_70 s70_71
private theorem s68_71 : Sum (candidate 3) 78593 576 173479 := join (a:=78593) (n:=192) (m:=384) (z:=56775) (w:=116704) s68_69 s69_71
private theorem s71_72 : Sum (candidate 3) 79169 192 46400 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 3) 79361 192 45447 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 3) 79553 192 41289 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 3) 79361 384 86736 := join (a:=79361) (n:=192) (m:=192) (z:=45447) (w:=41289) s72_73 s73_74
private theorem s71_74 : Sum (candidate 3) 79169 576 133136 := join (a:=79169) (n:=192) (m:=384) (z:=46400) (w:=86736) s71_72 s72_74
private theorem s68_74 : Sum (candidate 3) 78593 1152 306615 := join (a:=78593) (n:=576) (m:=576) (z:=173479) (w:=133136) s68_71 s71_74
private theorem s63_74 : Sum (candidate 3) 77633 2112 502473 := join (a:=77633) (n:=960) (m:=1152) (z:=195858) (w:=306615) s63_68 s68_74
private theorem s74_75 : Sum (candidate 3) 79745 192 41921 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 3) 79937 192 45679 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 3) 79745 384 87600 := join (a:=79745) (n:=192) (m:=192) (z:=41921) (w:=45679) s74_75 s75_76
private theorem s76_77 : Sum (candidate 3) 80129 192 38617 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 3) 80321 192 63594 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 3) 80513 192 64421 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 3) 80321 384 128015 := join (a:=80321) (n:=192) (m:=192) (z:=63594) (w:=64421) s77_78 s78_79
private theorem s76_79 : Sum (candidate 3) 80129 576 166632 := join (a:=80129) (n:=192) (m:=384) (z:=38617) (w:=128015) s76_77 s77_79
private theorem s74_79 : Sum (candidate 3) 79745 960 254232 := join (a:=79745) (n:=384) (m:=576) (z:=87600) (w:=166632) s74_76 s76_79
private theorem s79_80 : Sum (candidate 3) 80705 192 42474 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 3) 80897 192 26678 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 3) 81089 192 15615 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 3) 80897 384 42293 := join (a:=80897) (n:=192) (m:=192) (z:=26678) (w:=15615) s80_81 s81_82
private theorem s79_82 : Sum (candidate 3) 80705 576 84767 := join (a:=80705) (n:=192) (m:=384) (z:=42474) (w:=42293) s79_80 s80_82
private theorem s82_83 : Sum (candidate 3) 81281 192 6089 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 3) 81473 192 22173 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 3) 81665 192 24203 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 3) 81473 384 46376 := join (a:=81473) (n:=192) (m:=192) (z:=22173) (w:=24203) s83_84 s84_85
private theorem s82_85 : Sum (candidate 3) 81281 576 52465 := join (a:=81281) (n:=192) (m:=384) (z:=6089) (w:=46376) s82_83 s83_85
private theorem s79_85 : Sum (candidate 3) 80705 1152 137232 := join (a:=80705) (n:=576) (m:=576) (z:=84767) (w:=52465) s79_82 s82_85
private theorem s74_85 : Sum (candidate 3) 79745 2112 391464 := join (a:=79745) (n:=960) (m:=1152) (z:=254232) (w:=137232) s74_79 s79_85
private theorem s63_85 : Sum (candidate 3) 77633 4224 893937 := join (a:=77633) (n:=2112) (m:=2112) (z:=502473) (w:=391464) s63_74 s74_85
private theorem s42_85 : Sum (candidate 3) 73601 8256 2492342 := join (a:=73601) (n:=4032) (m:=4224) (z:=1598405) (w:=893937) s42_63 s63_85
private theorem s0_85 : Sum (candidate 3) 65537 16320 1344001 := join (a:=65537) (n:=8064) (m:=8256) (z:=(-1148341)) (w:=2492342) s0_42 s42_85
private theorem s85_86 : Sum (candidate 3) 81857 192 37275 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 3) 82049 192 26016 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 3) 81857 384 63291 := join (a:=81857) (n:=192) (m:=192) (z:=37275) (w:=26016) s85_86 s86_87
private theorem s87_88 : Sum (candidate 3) 82241 192 23054 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 3) 82433 192 38344 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 3) 82625 192 61470 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 3) 82433 384 99814 := join (a:=82433) (n:=192) (m:=192) (z:=38344) (w:=61470) s88_89 s89_90
private theorem s87_90 : Sum (candidate 3) 82241 576 122868 := join (a:=82241) (n:=192) (m:=384) (z:=23054) (w:=99814) s87_88 s88_90
private theorem s85_90 : Sum (candidate 3) 81857 960 186159 := join (a:=81857) (n:=384) (m:=576) (z:=63291) (w:=122868) s85_87 s87_90
private theorem s90_91 : Sum (candidate 3) 82817 192 49441 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 3) 83009 192 42236 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 3) 82817 384 91677 := join (a:=82817) (n:=192) (m:=192) (z:=49441) (w:=42236) s90_91 s91_92
private theorem s92_93 : Sum (candidate 3) 83201 192 37202 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 3) 83393 192 25944 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 3) 83585 192 17330 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 3) 83393 384 43274 := join (a:=83393) (n:=192) (m:=192) (z:=25944) (w:=17330) s93_94 s94_95
private theorem s92_95 : Sum (candidate 3) 83201 576 80476 := join (a:=83201) (n:=192) (m:=384) (z:=37202) (w:=43274) s92_93 s93_95
private theorem s90_95 : Sum (candidate 3) 82817 960 172153 := join (a:=82817) (n:=384) (m:=576) (z:=91677) (w:=80476) s90_92 s92_95
private theorem s85_95 : Sum (candidate 3) 81857 1920 358312 := join (a:=81857) (n:=960) (m:=960) (z:=186159) (w:=172153) s85_90 s90_95
private theorem s95_96 : Sum (candidate 3) 83777 192 20042 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 3) 83969 192 1878 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 3) 83777 384 21920 := join (a:=83777) (n:=192) (m:=192) (z:=20042) (w:=1878) s95_96 s96_97
private theorem s97_98 : Sum (candidate 3) 84161 192 (-4496) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 3) 84353 192 (-3105) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 3) 84545 192 9994 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 3) 84353 384 6889 := join (a:=84353) (n:=192) (m:=192) (z:=(-3105)) (w:=9994) s98_99 s99_100
private theorem s97_100 : Sum (candidate 3) 84161 576 2393 := join (a:=84161) (n:=192) (m:=384) (z:=(-4496)) (w:=6889) s97_98 s98_100
private theorem s95_100 : Sum (candidate 3) 83777 960 24313 := join (a:=83777) (n:=384) (m:=576) (z:=21920) (w:=2393) s95_97 s97_100
private theorem s100_101 : Sum (candidate 3) 84737 192 25734 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 3) 84929 192 36966 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 3) 85121 192 35880 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 3) 84929 384 72846 := join (a:=84929) (n:=192) (m:=192) (z:=36966) (w:=35880) s101_102 s102_103
private theorem s100_103 : Sum (candidate 3) 84737 576 98580 := join (a:=84737) (n:=192) (m:=384) (z:=25734) (w:=72846) s100_101 s101_103
private theorem s103_104 : Sum (candidate 3) 85313 192 30072 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 3) 85505 192 24734 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 3) 85697 192 25819 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 3) 85505 384 50553 := join (a:=85505) (n:=192) (m:=192) (z:=24734) (w:=25819) s104_105 s105_106
private theorem s103_106 : Sum (candidate 3) 85313 576 80625 := join (a:=85313) (n:=192) (m:=384) (z:=30072) (w:=50553) s103_104 s104_106
private theorem s100_106 : Sum (candidate 3) 84737 1152 179205 := join (a:=84737) (n:=576) (m:=576) (z:=98580) (w:=80625) s100_103 s103_106
private theorem s95_106 : Sum (candidate 3) 83777 2112 203518 := join (a:=83777) (n:=960) (m:=1152) (z:=24313) (w:=179205) s95_100 s100_106
private theorem s85_106 : Sum (candidate 3) 81857 4032 561830 := join (a:=81857) (n:=1920) (m:=2112) (z:=358312) (w:=203518) s85_95 s95_106
private theorem s106_107 : Sum (candidate 3) 85889 192 37941 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 3) 86081 192 36948 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 3) 85889 384 74889 := join (a:=85889) (n:=192) (m:=192) (z:=37941) (w:=36948) s106_107 s107_108
private theorem s108_109 : Sum (candidate 3) 86273 192 41284 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 3) 86465 192 18707 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 3) 86657 192 17338 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 3) 86465 384 36045 := join (a:=86465) (n:=192) (m:=192) (z:=18707) (w:=17338) s109_110 s110_111
private theorem s108_111 : Sum (candidate 3) 86273 576 77329 := join (a:=86273) (n:=192) (m:=384) (z:=41284) (w:=36045) s108_109 s109_111
private theorem s106_111 : Sum (candidate 3) 85889 960 152218 := join (a:=85889) (n:=384) (m:=576) (z:=74889) (w:=77329) s106_108 s108_111
private theorem s111_112 : Sum (candidate 3) 86849 192 20164 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 3) 87041 192 13432 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 3) 87233 192 18995 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 3) 87041 384 32427 := join (a:=87041) (n:=192) (m:=192) (z:=13432) (w:=18995) s112_113 s113_114
private theorem s111_114 : Sum (candidate 3) 86849 576 52591 := join (a:=86849) (n:=192) (m:=384) (z:=20164) (w:=32427) s111_112 s112_114
private theorem s114_115 : Sum (candidate 3) 87425 192 33558 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 3) 87617 192 33926 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 3) 87809 192 32177 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 3) 87617 384 66103 := join (a:=87617) (n:=192) (m:=192) (z:=33926) (w:=32177) s115_116 s116_117
private theorem s114_117 : Sum (candidate 3) 87425 576 99661 := join (a:=87425) (n:=192) (m:=384) (z:=33558) (w:=66103) s114_115 s115_117
private theorem s111_117 : Sum (candidate 3) 86849 1152 152252 := join (a:=86849) (n:=576) (m:=576) (z:=52591) (w:=99661) s111_114 s114_117
private theorem s106_117 : Sum (candidate 3) 85889 2112 304470 := join (a:=85889) (n:=960) (m:=1152) (z:=152218) (w:=152252) s106_111 s111_117
private theorem s117_118 : Sum (candidate 3) 88001 192 33777 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 3) 88193 192 24905 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 3) 88001 384 58682 := join (a:=88001) (n:=192) (m:=192) (z:=33777) (w:=24905) s117_118 s118_119
private theorem s119_120 : Sum (candidate 3) 88385 192 12463 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 3) 88577 192 (-11858) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 3) 88769 192 (-25044) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 3) 88577 384 (-36902) := join (a:=88577) (n:=192) (m:=192) (z:=(-11858)) (w:=(-25044)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 3) 88385 576 (-24439) := join (a:=88385) (n:=192) (m:=384) (z:=12463) (w:=(-36902)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 3) 88001 960 34243 := join (a:=88001) (n:=384) (m:=576) (z:=58682) (w:=(-24439)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 3) 88961 192 (-21105) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 3) 89153 192 (-32324) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 3) 89345 192 (-21733) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 3) 89153 384 (-54057) := join (a:=89153) (n:=192) (m:=192) (z:=(-32324)) (w:=(-21733)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 3) 88961 576 (-75162) := join (a:=88961) (n:=192) (m:=384) (z:=(-21105)) (w:=(-54057)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 3) 89537 192 (-4367) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 3) 89729 192 (-3667) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 3) 89921 192 (-7731) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 3) 89729 384 (-11398) := join (a:=89729) (n:=192) (m:=192) (z:=(-3667)) (w:=(-7731)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 3) 89537 576 (-15765) := join (a:=89537) (n:=192) (m:=384) (z:=(-4367)) (w:=(-11398)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 3) 88961 1152 (-90927) := join (a:=88961) (n:=576) (m:=576) (z:=(-75162)) (w:=(-15765)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 3) 88001 2112 (-56684) := join (a:=88001) (n:=960) (m:=1152) (z:=34243) (w:=(-90927)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 3) 85889 4224 247786 := join (a:=85889) (n:=2112) (m:=2112) (z:=304470) (w:=(-56684)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 3) 81857 8256 809616 := join (a:=81857) (n:=4032) (m:=4224) (z:=561830) (w:=247786) s85_106 s106_128
private theorem s128_129 : Sum (candidate 3) 90113 192 8250 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 3) 90305 192 5352 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 3) 90113 384 13602 := join (a:=90113) (n:=192) (m:=192) (z:=8250) (w:=5352) s128_129 s129_130
private theorem s130_131 : Sum (candidate 3) 90497 192 14841 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 3) 90689 192 28471 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 3) 90881 192 39351 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 3) 90689 384 67822 := join (a:=90689) (n:=192) (m:=192) (z:=28471) (w:=39351) s131_132 s132_133
private theorem s130_133 : Sum (candidate 3) 90497 576 82663 := join (a:=90497) (n:=192) (m:=384) (z:=14841) (w:=67822) s130_131 s131_133
private theorem s128_133 : Sum (candidate 3) 90113 960 96265 := join (a:=90113) (n:=384) (m:=576) (z:=13602) (w:=82663) s128_130 s130_133
private theorem s133_134 : Sum (candidate 3) 91073 192 36973 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 3) 91265 192 18973 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 3) 91073 384 55946 := join (a:=91073) (n:=192) (m:=192) (z:=36973) (w:=18973) s133_134 s134_135
private theorem s135_136 : Sum (candidate 3) 91457 192 2252 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 3) 91649 192 (-3333) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 3) 91841 192 (-2922) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 3) 91649 384 (-6255) := join (a:=91649) (n:=192) (m:=192) (z:=(-3333)) (w:=(-2922)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 3) 91457 576 (-4003) := join (a:=91457) (n:=192) (m:=384) (z:=2252) (w:=(-6255)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 3) 91073 960 51943 := join (a:=91073) (n:=384) (m:=576) (z:=55946) (w:=(-4003)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 3) 90113 1920 148208 := join (a:=90113) (n:=960) (m:=960) (z:=96265) (w:=51943) s128_133 s133_138
private theorem s138_139 : Sum (candidate 3) 92033 192 4781 := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 3) 92225 192 20975 := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 3) 92033 384 25756 := join (a:=92033) (n:=192) (m:=192) (z:=4781) (w:=20975) s138_139 s139_140
private theorem s140_141 : Sum (candidate 3) 92417 192 31882 := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 3) 92609 192 34461 := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 3) 92801 192 32227 := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 3) 92609 384 66688 := join (a:=92609) (n:=192) (m:=192) (z:=34461) (w:=32227) s141_142 s142_143
private theorem s140_143 : Sum (candidate 3) 92417 576 98570 := join (a:=92417) (n:=192) (m:=384) (z:=31882) (w:=66688) s140_141 s141_143
private theorem s138_143 : Sum (candidate 3) 92033 960 124326 := join (a:=92033) (n:=384) (m:=576) (z:=25756) (w:=98570) s138_140 s140_143
private theorem s143_144 : Sum (candidate 3) 92993 192 37540 := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 3) 93185 192 35309 := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 3) 93377 192 47181 := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 3) 93185 384 82490 := join (a:=93185) (n:=192) (m:=192) (z:=35309) (w:=47181) s144_145 s145_146
private theorem s143_146 : Sum (candidate 3) 92993 576 120030 := join (a:=92993) (n:=192) (m:=384) (z:=37540) (w:=82490) s143_144 s144_146
private theorem s146_147 : Sum (candidate 3) 93569 192 37539 := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 3) 93761 192 44874 := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 3) 93953 192 22684 := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 3) 93761 384 67558 := join (a:=93761) (n:=192) (m:=192) (z:=44874) (w:=22684) s147_148 s148_149
private theorem s146_149 : Sum (candidate 3) 93569 576 105097 := join (a:=93569) (n:=192) (m:=384) (z:=37539) (w:=67558) s146_147 s147_149
private theorem s143_149 : Sum (candidate 3) 92993 1152 225127 := join (a:=92993) (n:=576) (m:=576) (z:=120030) (w:=105097) s143_146 s146_149
private theorem s138_149 : Sum (candidate 3) 92033 2112 349453 := join (a:=92033) (n:=960) (m:=1152) (z:=124326) (w:=225127) s138_143 s143_149
private theorem s128_149 : Sum (candidate 3) 90113 4032 497661 := join (a:=90113) (n:=1920) (m:=2112) (z:=148208) (w:=349453) s128_138 s138_149
private theorem s149_150 : Sum (candidate 3) 94145 192 4512 := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 3) 94337 192 (-7101) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 3) 94145 384 (-2589) := join (a:=94145) (n:=192) (m:=192) (z:=4512) (w:=(-7101)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 3) 94529 192 (-24887) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 3) 94721 192 (-13871) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 3) 94913 192 (-9000) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 3) 94721 384 (-22871) := join (a:=94721) (n:=192) (m:=192) (z:=(-13871)) (w:=(-9000)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 3) 94529 576 (-47758) := join (a:=94529) (n:=192) (m:=384) (z:=(-24887)) (w:=(-22871)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 3) 94145 960 (-50347) := join (a:=94145) (n:=384) (m:=576) (z:=(-2589)) (w:=(-47758)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 3) 95105 192 (-19988) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 3) 95297 192 (-40229) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 3) 95489 192 (-50212) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 3) 95297 384 (-90441) := join (a:=95297) (n:=192) (m:=192) (z:=(-40229)) (w:=(-50212)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 3) 95105 576 (-110429) := join (a:=95105) (n:=192) (m:=384) (z:=(-19988)) (w:=(-90441)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 3) 95681 192 (-72047) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 3) 95873 192 (-91721) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 3) 96065 192 (-96321) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 3) 95873 384 (-188042) := join (a:=95873) (n:=192) (m:=192) (z:=(-91721)) (w:=(-96321)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 3) 95681 576 (-260089) := join (a:=95681) (n:=192) (m:=384) (z:=(-72047)) (w:=(-188042)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 3) 95105 1152 (-370518) := join (a:=95105) (n:=576) (m:=576) (z:=(-110429)) (w:=(-260089)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 3) 94145 2112 (-420865) := join (a:=94145) (n:=960) (m:=1152) (z:=(-50347)) (w:=(-370518)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 3) 96257 192 (-96236) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 3) 96449 192 (-99418) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 3) 96257 384 (-195654) := join (a:=96257) (n:=192) (m:=192) (z:=(-96236)) (w:=(-99418)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 3) 96641 192 (-101455) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 3) 96833 192 (-90649) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 3) 97025 192 (-74851) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 3) 96833 384 (-165500) := join (a:=96833) (n:=192) (m:=192) (z:=(-90649)) (w:=(-74851)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 3) 96641 576 (-266955) := join (a:=96641) (n:=192) (m:=384) (z:=(-101455)) (w:=(-165500)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 3) 96257 960 (-462609) := join (a:=96257) (n:=384) (m:=576) (z:=(-195654)) (w:=(-266955)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 3) 97217 192 (-74704) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 3) 97409 192 (-66999) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 3) 97601 192 (-58719) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 3) 97409 384 (-125718) := join (a:=97409) (n:=192) (m:=192) (z:=(-66999)) (w:=(-58719)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 3) 97217 576 (-200422) := join (a:=97217) (n:=192) (m:=384) (z:=(-74704)) (w:=(-125718)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 3) 97793 192 (-52019) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 3) 97985 192 (-63834) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 3) 98177 128 (-47757) := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 3) 97985 320 (-111591) := join (a:=97985) (n:=192) (m:=128) (z:=(-63834)) (w:=(-47757)) s169_170 s170_171
private theorem s168_171 : Sum (candidate 3) 97793 512 (-163610) := join (a:=97793) (n:=192) (m:=320) (z:=(-52019)) (w:=(-111591)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 3) 97217 1088 (-364032) := join (a:=97217) (n:=576) (m:=512) (z:=(-200422)) (w:=(-163610)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 3) 96257 2048 (-826641) := join (a:=96257) (n:=960) (m:=1088) (z:=(-462609)) (w:=(-364032)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 3) 94145 4160 (-1247506) := join (a:=94145) (n:=2112) (m:=2048) (z:=(-420865)) (w:=(-826641)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 3) 90113 8192 (-749845) := join (a:=90113) (n:=4032) (m:=4160) (z:=497661) (w:=(-1247506)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 3) 81857 16448 59771 := join (a:=81857) (n:=8256) (m:=8192) (z:=809616) (w:=(-749845)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 3) 65537 32768 1403772 := join (a:=65537) (n:=16320) (m:=16448) (z:=1344001) (w:=59771) s0_85 s85_171
public theorem bound : Sum (candidate 3) 65537 32768 1403772 := s0_171
end ButheNumeric.Rect.RectHead3Part02
