module
public import RectOps
namespace ButheNumeric.Rect.RectHead13Part01
private theorem s0_1 : Sum (candidate 13) 32769 192 14675 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 13) 32961 192 (-1921) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 13) 32769 384 12754 := join (a:=32769) (n:=192) (m:=192) (z:=14675) (w:=(-1921)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 13) 33153 192 (-34539) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 13) 33345 192 (-38115) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 13) 33537 192 (-40847) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 13) 33345 384 (-78962) := join (a:=33345) (n:=192) (m:=192) (z:=(-38115)) (w:=(-40847)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 13) 33153 576 (-113501) := join (a:=33153) (n:=192) (m:=384) (z:=(-34539)) (w:=(-78962)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 13) 32769 960 (-100747) := join (a:=32769) (n:=384) (m:=576) (z:=12754) (w:=(-113501)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 13) 33729 192 (-47200) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 13) 33921 192 (-32730) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 13) 33729 384 (-79930) := join (a:=33729) (n:=192) (m:=192) (z:=(-47200)) (w:=(-32730)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 13) 34113 192 (-40046) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 13) 34305 192 (-26651) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 13) 34497 192 (-9719) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 13) 34305 384 (-36370) := join (a:=34305) (n:=192) (m:=192) (z:=(-26651)) (w:=(-9719)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 13) 34113 576 (-76416) := join (a:=34113) (n:=192) (m:=384) (z:=(-40046)) (w:=(-36370)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 13) 33729 960 (-156346) := join (a:=33729) (n:=384) (m:=576) (z:=(-79930)) (w:=(-76416)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 13) 32769 1920 (-257093) := join (a:=32769) (n:=960) (m:=960) (z:=(-100747)) (w:=(-156346)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 13) 34689 192 (-41282) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 13) 34881 192 (-52531) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 13) 34689 384 (-93813) := join (a:=34689) (n:=192) (m:=192) (z:=(-41282)) (w:=(-52531)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 13) 35073 192 (-55480) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 13) 35265 192 (-64445) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 13) 35457 192 (-79173) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 13) 35265 384 (-143618) := join (a:=35265) (n:=192) (m:=192) (z:=(-64445)) (w:=(-79173)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 13) 35073 576 (-199098) := join (a:=35073) (n:=192) (m:=384) (z:=(-55480)) (w:=(-143618)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 13) 34689 960 (-292911) := join (a:=34689) (n:=384) (m:=576) (z:=(-93813)) (w:=(-199098)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 13) 35649 192 (-80242) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 13) 35841 192 (-75207) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 13) 36033 192 (-83022) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 13) 35841 384 (-158229) := join (a:=35841) (n:=192) (m:=192) (z:=(-75207)) (w:=(-83022)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 13) 35649 576 (-238471) := join (a:=35649) (n:=192) (m:=384) (z:=(-80242)) (w:=(-158229)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 13) 36225 192 (-78475) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 13) 36417 192 (-85634) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 13) 36609 192 (-68245) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 13) 36417 384 (-153879) := join (a:=36417) (n:=192) (m:=192) (z:=(-85634)) (w:=(-68245)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 13) 36225 576 (-232354) := join (a:=36225) (n:=192) (m:=384) (z:=(-78475)) (w:=(-153879)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 13) 35649 1152 (-470825) := join (a:=35649) (n:=576) (m:=576) (z:=(-238471)) (w:=(-232354)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 13) 34689 2112 (-763736) := join (a:=34689) (n:=960) (m:=1152) (z:=(-292911)) (w:=(-470825)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 13) 32769 4032 (-1020829) := join (a:=32769) (n:=1920) (m:=2112) (z:=(-257093)) (w:=(-763736)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 13) 36801 192 (-65138) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 13) 36993 192 (-59229) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 13) 36801 384 (-124367) := join (a:=36801) (n:=192) (m:=192) (z:=(-65138)) (w:=(-59229)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 13) 37185 192 (-54117) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 13) 37377 192 (-53866) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 13) 37569 192 (-60090) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 13) 37377 384 (-113956) := join (a:=37377) (n:=192) (m:=192) (z:=(-53866)) (w:=(-60090)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 13) 37185 576 (-168073) := join (a:=37185) (n:=192) (m:=384) (z:=(-54117)) (w:=(-113956)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 13) 36801 960 (-292440) := join (a:=36801) (n:=384) (m:=576) (z:=(-124367)) (w:=(-168073)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 13) 37761 192 (-71301) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 13) 37953 192 (-64025) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 13) 37761 384 (-135326) := join (a:=37761) (n:=192) (m:=192) (z:=(-71301)) (w:=(-64025)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 13) 38145 192 (-62719) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 13) 38337 192 (-49797) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 13) 38529 192 (-48612) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 13) 38337 384 (-98409) := join (a:=38337) (n:=192) (m:=192) (z:=(-49797)) (w:=(-48612)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 13) 38145 576 (-161128) := join (a:=38145) (n:=192) (m:=384) (z:=(-62719)) (w:=(-98409)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 13) 37761 960 (-296454) := join (a:=37761) (n:=384) (m:=576) (z:=(-135326)) (w:=(-161128)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 13) 36801 1920 (-588894) := join (a:=36801) (n:=960) (m:=960) (z:=(-292440)) (w:=(-296454)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 13) 38721 192 (-41073) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 13) 38913 192 (-42194) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 13) 38721 384 (-83267) := join (a:=38721) (n:=192) (m:=192) (z:=(-41073)) (w:=(-42194)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 13) 39105 192 (-55163) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 13) 39297 192 (-49420) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 13) 39489 192 (-38802) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 13) 39297 384 (-88222) := join (a:=39297) (n:=192) (m:=192) (z:=(-49420)) (w:=(-38802)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 13) 39105 576 (-143385) := join (a:=39105) (n:=192) (m:=384) (z:=(-55163)) (w:=(-88222)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 13) 38721 960 (-226652) := join (a:=38721) (n:=384) (m:=576) (z:=(-83267)) (w:=(-143385)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 13) 39681 192 (-44393) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 13) 39873 192 (-32063) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 13) 40065 192 (-18977) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 13) 39873 384 (-51040) := join (a:=39873) (n:=192) (m:=192) (z:=(-32063)) (w:=(-18977)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 13) 39681 576 (-95433) := join (a:=39681) (n:=192) (m:=384) (z:=(-44393)) (w:=(-51040)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 13) 40257 192 5668 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 13) 40449 192 5296 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 13) 40641 192 14902 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 13) 40449 384 20198 := join (a:=40449) (n:=192) (m:=192) (z:=5296) (w:=14902) s40_41 s41_42
private theorem s39_42 : Sum (candidate 13) 40257 576 25866 := join (a:=40257) (n:=192) (m:=384) (z:=5668) (w:=20198) s39_40 s40_42
private theorem s36_42 : Sum (candidate 13) 39681 1152 (-69567) := join (a:=39681) (n:=576) (m:=576) (z:=(-95433)) (w:=25866) s36_39 s39_42
private theorem s31_42 : Sum (candidate 13) 38721 2112 (-296219) := join (a:=38721) (n:=960) (m:=1152) (z:=(-226652)) (w:=(-69567)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 13) 36801 4032 (-885113) := join (a:=36801) (n:=1920) (m:=2112) (z:=(-588894)) (w:=(-296219)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 13) 32769 8064 (-1905942) := join (a:=32769) (n:=4032) (m:=4032) (z:=(-1020829)) (w:=(-885113)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 13) 40833 192 23907 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 13) 41025 192 26884 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 13) 40833 384 50791 := join (a:=40833) (n:=192) (m:=192) (z:=23907) (w:=26884) s42_43 s43_44
private theorem s44_45 : Sum (candidate 13) 41217 192 35081 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 13) 41409 192 62446 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 13) 41601 192 65776 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 13) 41409 384 128222 := join (a:=41409) (n:=192) (m:=192) (z:=62446) (w:=65776) s45_46 s46_47
private theorem s44_47 : Sum (candidate 13) 41217 576 163303 := join (a:=41217) (n:=192) (m:=384) (z:=35081) (w:=128222) s44_45 s45_47
private theorem s42_47 : Sum (candidate 13) 40833 960 214094 := join (a:=40833) (n:=384) (m:=576) (z:=50791) (w:=163303) s42_44 s44_47
private theorem s47_48 : Sum (candidate 13) 41793 192 55252 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 13) 41985 192 58261 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 13) 41793 384 113513 := join (a:=41793) (n:=192) (m:=192) (z:=55252) (w:=58261) s47_48 s48_49
private theorem s49_50 : Sum (candidate 13) 42177 192 73515 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 13) 42369 192 71934 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 13) 42561 192 78622 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 13) 42369 384 150556 := join (a:=42369) (n:=192) (m:=192) (z:=71934) (w:=78622) s50_51 s51_52
private theorem s49_52 : Sum (candidate 13) 42177 576 224071 := join (a:=42177) (n:=192) (m:=384) (z:=73515) (w:=150556) s49_50 s50_52
private theorem s47_52 : Sum (candidate 13) 41793 960 337584 := join (a:=41793) (n:=384) (m:=576) (z:=113513) (w:=224071) s47_49 s49_52
private theorem s42_52 : Sum (candidate 13) 40833 1920 551678 := join (a:=40833) (n:=960) (m:=960) (z:=214094) (w:=337584) s42_47 s47_52
private theorem s52_53 : Sum (candidate 13) 42753 192 98358 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 13) 42945 192 92633 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 13) 42753 384 190991 := join (a:=42753) (n:=192) (m:=192) (z:=98358) (w:=92633) s52_53 s53_54
private theorem s54_55 : Sum (candidate 13) 43137 192 86002 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 13) 43329 192 86592 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 13) 43521 192 82827 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 13) 43329 384 169419 := join (a:=43329) (n:=192) (m:=192) (z:=86592) (w:=82827) s55_56 s56_57
private theorem s54_57 : Sum (candidate 13) 43137 576 255421 := join (a:=43137) (n:=192) (m:=384) (z:=86002) (w:=169419) s54_55 s55_57
private theorem s52_57 : Sum (candidate 13) 42753 960 446412 := join (a:=42753) (n:=384) (m:=576) (z:=190991) (w:=255421) s52_54 s54_57
private theorem s57_58 : Sum (candidate 13) 43713 192 56487 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 13) 43905 192 59306 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 13) 44097 192 64779 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 13) 43905 384 124085 := join (a:=43905) (n:=192) (m:=192) (z:=59306) (w:=64779) s58_59 s59_60
private theorem s57_60 : Sum (candidate 13) 43713 576 180572 := join (a:=43713) (n:=192) (m:=384) (z:=56487) (w:=124085) s57_58 s58_60
private theorem s60_61 : Sum (candidate 13) 44289 192 56148 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 13) 44481 192 37668 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 13) 44673 192 23324 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 13) 44481 384 60992 := join (a:=44481) (n:=192) (m:=192) (z:=37668) (w:=23324) s61_62 s62_63
private theorem s60_63 : Sum (candidate 13) 44289 576 117140 := join (a:=44289) (n:=192) (m:=384) (z:=56148) (w:=60992) s60_61 s61_63
private theorem s57_63 : Sum (candidate 13) 43713 1152 297712 := join (a:=43713) (n:=576) (m:=576) (z:=180572) (w:=117140) s57_60 s60_63
private theorem s52_63 : Sum (candidate 13) 42753 2112 744124 := join (a:=42753) (n:=960) (m:=1152) (z:=446412) (w:=297712) s52_57 s57_63
private theorem s42_63 : Sum (candidate 13) 40833 4032 1295802 := join (a:=40833) (n:=1920) (m:=2112) (z:=551678) (w:=744124) s42_52 s52_63
private theorem s63_64 : Sum (candidate 13) 44865 192 14032 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 13) 45057 192 15697 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 13) 44865 384 29729 := join (a:=44865) (n:=192) (m:=192) (z:=14032) (w:=15697) s63_64 s64_65
private theorem s65_66 : Sum (candidate 13) 45249 192 33856 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 13) 45441 192 37667 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 13) 45633 192 25474 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 13) 45441 384 63141 := join (a:=45441) (n:=192) (m:=192) (z:=37667) (w:=25474) s66_67 s67_68
private theorem s65_68 : Sum (candidate 13) 45249 576 96997 := join (a:=45249) (n:=192) (m:=384) (z:=33856) (w:=63141) s65_66 s66_68
private theorem s63_68 : Sum (candidate 13) 44865 960 126726 := join (a:=44865) (n:=384) (m:=576) (z:=29729) (w:=96997) s63_65 s65_68
private theorem s68_69 : Sum (candidate 13) 45825 192 22974 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 13) 46017 192 28889 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 13) 46209 192 29655 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 13) 46017 384 58544 := join (a:=46017) (n:=192) (m:=192) (z:=28889) (w:=29655) s69_70 s70_71
private theorem s68_71 : Sum (candidate 13) 45825 576 81518 := join (a:=45825) (n:=192) (m:=384) (z:=22974) (w:=58544) s68_69 s69_71
private theorem s71_72 : Sum (candidate 13) 46401 192 39019 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 13) 46593 192 37754 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 13) 46785 192 25720 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 13) 46593 384 63474 := join (a:=46593) (n:=192) (m:=192) (z:=37754) (w:=25720) s72_73 s73_74
private theorem s71_74 : Sum (candidate 13) 46401 576 102493 := join (a:=46401) (n:=192) (m:=384) (z:=39019) (w:=63474) s71_72 s72_74
private theorem s68_74 : Sum (candidate 13) 45825 1152 184011 := join (a:=45825) (n:=576) (m:=576) (z:=81518) (w:=102493) s68_71 s71_74
private theorem s63_74 : Sum (candidate 13) 44865 2112 310737 := join (a:=44865) (n:=960) (m:=1152) (z:=126726) (w:=184011) s63_68 s68_74
private theorem s74_75 : Sum (candidate 13) 46977 192 16242 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 13) 47169 192 32063 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 13) 46977 384 48305 := join (a:=46977) (n:=192) (m:=192) (z:=16242) (w:=32063) s74_75 s75_76
private theorem s76_77 : Sum (candidate 13) 47361 192 36434 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 13) 47553 192 37937 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 13) 47745 192 25037 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 13) 47553 384 62974 := join (a:=47553) (n:=192) (m:=192) (z:=37937) (w:=25037) s77_78 s78_79
private theorem s76_79 : Sum (candidate 13) 47361 576 99408 := join (a:=47361) (n:=192) (m:=384) (z:=36434) (w:=62974) s76_77 s77_79
private theorem s74_79 : Sum (candidate 13) 46977 960 147713 := join (a:=46977) (n:=384) (m:=576) (z:=48305) (w:=99408) s74_76 s76_79
private theorem s79_80 : Sum (candidate 13) 47937 192 31975 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 13) 48129 192 32506 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 13) 48321 192 24688 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 13) 48129 384 57194 := join (a:=48129) (n:=192) (m:=192) (z:=32506) (w:=24688) s80_81 s81_82
private theorem s79_82 : Sum (candidate 13) 47937 576 89169 := join (a:=47937) (n:=192) (m:=384) (z:=31975) (w:=57194) s79_80 s80_82
private theorem s82_83 : Sum (candidate 13) 48513 192 15461 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 13) 48705 192 1951 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 13) 48897 192 2874 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 13) 48705 384 4825 := join (a:=48705) (n:=192) (m:=192) (z:=1951) (w:=2874) s83_84 s84_85
private theorem s82_85 : Sum (candidate 13) 48513 576 20286 := join (a:=48513) (n:=192) (m:=384) (z:=15461) (w:=4825) s82_83 s83_85
private theorem s79_85 : Sum (candidate 13) 47937 1152 109455 := join (a:=47937) (n:=576) (m:=576) (z:=89169) (w:=20286) s79_82 s82_85
private theorem s74_85 : Sum (candidate 13) 46977 2112 257168 := join (a:=46977) (n:=960) (m:=1152) (z:=147713) (w:=109455) s74_79 s79_85
private theorem s63_85 : Sum (candidate 13) 44865 4224 567905 := join (a:=44865) (n:=2112) (m:=2112) (z:=310737) (w:=257168) s63_74 s74_85
private theorem s42_85 : Sum (candidate 13) 40833 8256 1863707 := join (a:=40833) (n:=4032) (m:=4224) (z:=1295802) (w:=567905) s42_63 s63_85
private theorem s0_85 : Sum (candidate 13) 32769 16320 (-42235) := join (a:=32769) (n:=8064) (m:=8256) (z:=(-1905942)) (w:=1863707) s0_42 s42_85
private theorem s85_86 : Sum (candidate 13) 49089 192 (-2576) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 13) 49281 192 (-11374) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 13) 49089 384 (-13950) := join (a:=49089) (n:=192) (m:=192) (z:=(-2576)) (w:=(-11374)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 13) 49473 192 (-17569) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 13) 49665 192 (-23285) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 13) 49857 192 (-30883) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 13) 49665 384 (-54168) := join (a:=49665) (n:=192) (m:=192) (z:=(-23285)) (w:=(-30883)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 13) 49473 576 (-71737) := join (a:=49473) (n:=192) (m:=384) (z:=(-17569)) (w:=(-54168)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 13) 49089 960 (-85687) := join (a:=49089) (n:=384) (m:=576) (z:=(-13950)) (w:=(-71737)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 13) 50049 192 (-34142) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 13) 50241 192 (-46901) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 13) 50049 384 (-81043) := join (a:=50049) (n:=192) (m:=192) (z:=(-34142)) (w:=(-46901)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 13) 50433 192 (-50959) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 13) 50625 192 (-61880) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 13) 50817 192 (-62536) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 13) 50625 384 (-124416) := join (a:=50625) (n:=192) (m:=192) (z:=(-61880)) (w:=(-62536)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 13) 50433 576 (-175375) := join (a:=50433) (n:=192) (m:=384) (z:=(-50959)) (w:=(-124416)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 13) 50049 960 (-256418) := join (a:=50049) (n:=384) (m:=576) (z:=(-81043)) (w:=(-175375)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 13) 49089 1920 (-342105) := join (a:=49089) (n:=960) (m:=960) (z:=(-85687)) (w:=(-256418)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 13) 51009 192 (-57218) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 13) 51201 192 (-64400) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 13) 51009 384 (-121618) := join (a:=51009) (n:=192) (m:=192) (z:=(-57218)) (w:=(-64400)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 13) 51393 192 (-59302) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 13) 51585 192 (-34454) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 13) 51777 192 (-23077) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 13) 51585 384 (-57531) := join (a:=51585) (n:=192) (m:=192) (z:=(-34454)) (w:=(-23077)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 13) 51393 576 (-116833) := join (a:=51393) (n:=192) (m:=384) (z:=(-59302)) (w:=(-57531)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 13) 51009 960 (-238451) := join (a:=51009) (n:=384) (m:=576) (z:=(-121618)) (w:=(-116833)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 13) 51969 192 (-10856) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 13) 52161 192 (-7394) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 13) 52353 192 (-14547) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 13) 52161 384 (-21941) := join (a:=52161) (n:=192) (m:=192) (z:=(-7394)) (w:=(-14547)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 13) 51969 576 (-32797) := join (a:=51969) (n:=192) (m:=384) (z:=(-10856)) (w:=(-21941)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 13) 52545 192 (-14530) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 13) 52737 192 (-15558) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 13) 52929 192 (-3306) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 13) 52737 384 (-18864) := join (a:=52737) (n:=192) (m:=192) (z:=(-15558)) (w:=(-3306)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 13) 52545 576 (-33394) := join (a:=52545) (n:=192) (m:=384) (z:=(-14530)) (w:=(-18864)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 13) 51969 1152 (-66191) := join (a:=51969) (n:=576) (m:=576) (z:=(-32797)) (w:=(-33394)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 13) 51009 2112 (-304642) := join (a:=51009) (n:=960) (m:=1152) (z:=(-238451)) (w:=(-66191)) s95_100 s100_106
private theorem s85_106 : Sum (candidate 13) 49089 4032 (-646747) := join (a:=49089) (n:=1920) (m:=2112) (z:=(-342105)) (w:=(-304642)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 13) 53121 192 (-11237) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 13) 53313 192 (-16279) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 13) 53121 384 (-27516) := join (a:=53121) (n:=192) (m:=192) (z:=(-11237)) (w:=(-16279)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 13) 53505 192 (-10215) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 13) 53697 192 3949 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 13) 53889 192 10860 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 13) 53697 384 14809 := join (a:=53697) (n:=192) (m:=192) (z:=3949) (w:=10860) s109_110 s110_111
private theorem s108_111 : Sum (candidate 13) 53505 576 4594 := join (a:=53505) (n:=192) (m:=384) (z:=(-10215)) (w:=14809) s108_109 s109_111
private theorem s106_111 : Sum (candidate 13) 53121 960 (-22922) := join (a:=53121) (n:=384) (m:=576) (z:=(-27516)) (w:=4594) s106_108 s108_111
private theorem s111_112 : Sum (candidate 13) 54081 192 (-1816) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 13) 54273 192 (-12046) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 13) 54465 192 (-27900) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 13) 54273 384 (-39946) := join (a:=54273) (n:=192) (m:=192) (z:=(-12046)) (w:=(-27900)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 13) 54081 576 (-41762) := join (a:=54081) (n:=192) (m:=384) (z:=(-1816)) (w:=(-39946)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 13) 54657 192 (-34530) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 13) 54849 192 (-40354) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 13) 55041 192 (-19498) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 13) 54849 384 (-59852) := join (a:=54849) (n:=192) (m:=192) (z:=(-40354)) (w:=(-19498)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 13) 54657 576 (-94382) := join (a:=54657) (n:=192) (m:=384) (z:=(-34530)) (w:=(-59852)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 13) 54081 1152 (-136144) := join (a:=54081) (n:=576) (m:=576) (z:=(-41762)) (w:=(-94382)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 13) 53121 2112 (-159066) := join (a:=53121) (n:=960) (m:=1152) (z:=(-22922)) (w:=(-136144)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 13) 55233 192 (-20223) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 13) 55425 192 (-19269) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 13) 55233 384 (-39492) := join (a:=55233) (n:=192) (m:=192) (z:=(-20223)) (w:=(-19269)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 13) 55617 192 (-21042) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 13) 55809 192 (-7238) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 13) 56001 192 (-3278) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 13) 55809 384 (-10516) := join (a:=55809) (n:=192) (m:=192) (z:=(-7238)) (w:=(-3278)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 13) 55617 576 (-31558) := join (a:=55617) (n:=192) (m:=384) (z:=(-21042)) (w:=(-10516)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 13) 55233 960 (-71050) := join (a:=55233) (n:=384) (m:=576) (z:=(-39492)) (w:=(-31558)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 13) 56193 192 2141 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 13) 56385 192 881 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 13) 56577 192 (-2733) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 13) 56385 384 (-1852) := join (a:=56385) (n:=192) (m:=192) (z:=881) (w:=(-2733)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 13) 56193 576 289 := join (a:=56193) (n:=192) (m:=384) (z:=2141) (w:=(-1852)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 13) 56769 192 (-2802) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 13) 56961 192 (-13598) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 13) 57153 192 (-20533) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 13) 56961 384 (-34131) := join (a:=56961) (n:=192) (m:=192) (z:=(-13598)) (w:=(-20533)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 13) 56769 576 (-36933) := join (a:=56769) (n:=192) (m:=384) (z:=(-2802)) (w:=(-34131)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 13) 56193 1152 (-36644) := join (a:=56193) (n:=576) (m:=576) (z:=289) (w:=(-36933)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 13) 55233 2112 (-107694) := join (a:=55233) (n:=960) (m:=1152) (z:=(-71050)) (w:=(-36644)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 13) 53121 4224 (-266760) := join (a:=53121) (n:=2112) (m:=2112) (z:=(-159066)) (w:=(-107694)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 13) 49089 8256 (-913507) := join (a:=49089) (n:=4032) (m:=4224) (z:=(-646747)) (w:=(-266760)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 13) 57345 192 (-9425) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 13) 57537 192 (-4543) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 13) 57345 384 (-13968) := join (a:=57345) (n:=192) (m:=192) (z:=(-9425)) (w:=(-4543)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 13) 57729 192 (-5795) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 13) 57921 192 (-25062) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 13) 58113 192 (-19570) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 13) 57921 384 (-44632) := join (a:=57921) (n:=192) (m:=192) (z:=(-25062)) (w:=(-19570)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 13) 57729 576 (-50427) := join (a:=57729) (n:=192) (m:=384) (z:=(-5795)) (w:=(-44632)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 13) 57345 960 (-64395) := join (a:=57345) (n:=384) (m:=576) (z:=(-13968)) (w:=(-50427)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 13) 58305 192 (-25040) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 13) 58497 192 (-16893) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 13) 58305 384 (-41933) := join (a:=58305) (n:=192) (m:=192) (z:=(-25040)) (w:=(-16893)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 13) 58689 192 (-16924) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 13) 58881 192 (-21699) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 13) 59073 192 (-19646) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 13) 58881 384 (-41345) := join (a:=58881) (n:=192) (m:=192) (z:=(-21699)) (w:=(-19646)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 13) 58689 576 (-58269) := join (a:=58689) (n:=192) (m:=384) (z:=(-16924)) (w:=(-41345)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 13) 58305 960 (-100202) := join (a:=58305) (n:=384) (m:=576) (z:=(-41933)) (w:=(-58269)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 13) 57345 1920 (-164597) := join (a:=57345) (n:=960) (m:=960) (z:=(-64395)) (w:=(-100202)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 13) 59265 192 (-24147) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 13) 59457 192 (-33270) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 13) 59265 384 (-57417) := join (a:=59265) (n:=192) (m:=192) (z:=(-24147)) (w:=(-33270)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 13) 59649 192 (-38825) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 13) 59841 192 (-32675) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 13) 60033 192 (-28006) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 13) 59841 384 (-60681) := join (a:=59841) (n:=192) (m:=192) (z:=(-32675)) (w:=(-28006)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 13) 59649 576 (-99506) := join (a:=59649) (n:=192) (m:=384) (z:=(-38825)) (w:=(-60681)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 13) 59265 960 (-156923) := join (a:=59265) (n:=384) (m:=576) (z:=(-57417)) (w:=(-99506)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 13) 60225 192 (-24737) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 13) 60417 192 (-34439) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 13) 60609 192 (-37301) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 13) 60417 384 (-71740) := join (a:=60417) (n:=192) (m:=192) (z:=(-34439)) (w:=(-37301)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 13) 60225 576 (-96477) := join (a:=60225) (n:=192) (m:=384) (z:=(-24737)) (w:=(-71740)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 13) 60801 192 (-27597) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 13) 60993 192 (-19277) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 13) 61185 192 (-11444) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 13) 60993 384 (-30721) := join (a:=60993) (n:=192) (m:=192) (z:=(-19277)) (w:=(-11444)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 13) 60801 576 (-58318) := join (a:=60801) (n:=192) (m:=384) (z:=(-27597)) (w:=(-30721)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 13) 60225 1152 (-154795) := join (a:=60225) (n:=576) (m:=576) (z:=(-96477)) (w:=(-58318)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 13) 59265 2112 (-311718) := join (a:=59265) (n:=960) (m:=1152) (z:=(-156923)) (w:=(-154795)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 13) 57345 4032 (-476315) := join (a:=57345) (n:=1920) (m:=2112) (z:=(-164597)) (w:=(-311718)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 13) 61377 192 (-5830) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 13) 61569 192 2449 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 13) 61377 384 (-3381) := join (a:=61377) (n:=192) (m:=192) (z:=(-5830)) (w:=2449) s149_150 s150_151
private theorem s151_152 : Sum (candidate 13) 61761 192 9682 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 13) 61953 192 8885 := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 13) 62145 192 10108 := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 13) 61953 384 18993 := join (a:=61953) (n:=192) (m:=192) (z:=8885) (w:=10108) s152_153 s153_154
private theorem s151_154 : Sum (candidate 13) 61761 576 28675 := join (a:=61761) (n:=192) (m:=384) (z:=9682) (w:=18993) s151_152 s152_154
private theorem s149_154 : Sum (candidate 13) 61377 960 25294 := join (a:=61377) (n:=384) (m:=576) (z:=(-3381)) (w:=28675) s149_151 s151_154
private theorem s154_155 : Sum (candidate 13) 62337 192 (-13788) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 13) 62529 192 (-12534) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 13) 62721 192 (-11828) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 13) 62529 384 (-24362) := join (a:=62529) (n:=192) (m:=192) (z:=(-12534)) (w:=(-11828)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 13) 62337 576 (-38150) := join (a:=62337) (n:=192) (m:=384) (z:=(-13788)) (w:=(-24362)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 13) 62913 192 (-18912) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 13) 63105 192 (-19960) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 13) 63297 192 (-12193) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 13) 63105 384 (-32153) := join (a:=63105) (n:=192) (m:=192) (z:=(-19960)) (w:=(-12193)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 13) 62913 576 (-51065) := join (a:=62913) (n:=192) (m:=384) (z:=(-18912)) (w:=(-32153)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 13) 62337 1152 (-89215) := join (a:=62337) (n:=576) (m:=576) (z:=(-38150)) (w:=(-51065)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 13) 61377 2112 (-63921) := join (a:=61377) (n:=960) (m:=1152) (z:=25294) (w:=(-89215)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 13) 63489 192 (-3146) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 13) 63681 192 (-10827) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 13) 63489 384 (-13973) := join (a:=63489) (n:=192) (m:=192) (z:=(-3146)) (w:=(-10827)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 13) 63873 192 (-22580) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 13) 64065 192 (-28518) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 13) 64257 192 (-29306) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 13) 64065 384 (-57824) := join (a:=64065) (n:=192) (m:=192) (z:=(-28518)) (w:=(-29306)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 13) 63873 576 (-80404) := join (a:=63873) (n:=192) (m:=384) (z:=(-22580)) (w:=(-57824)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 13) 63489 960 (-94377) := join (a:=63489) (n:=384) (m:=576) (z:=(-13973)) (w:=(-80404)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 13) 64449 192 (-30063) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 13) 64641 192 (-30339) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 13) 64833 192 (-30073) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 13) 64641 384 (-60412) := join (a:=64641) (n:=192) (m:=192) (z:=(-30339)) (w:=(-30073)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 13) 64449 576 (-90475) := join (a:=64449) (n:=192) (m:=384) (z:=(-30063)) (w:=(-60412)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 13) 65025 192 (-16846) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 13) 65217 192 (-1040) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 13) 65409 128 2445 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 13) 65217 320 1405 := join (a:=65217) (n:=192) (m:=128) (z:=(-1040)) (w:=2445) s169_170 s170_171
private theorem s168_171 : Sum (candidate 13) 65025 512 (-15441) := join (a:=65025) (n:=192) (m:=320) (z:=(-16846)) (w:=1405) s168_169 s169_171
private theorem s165_171 : Sum (candidate 13) 64449 1088 (-105916) := join (a:=64449) (n:=576) (m:=512) (z:=(-90475)) (w:=(-15441)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 13) 63489 2048 (-200293) := join (a:=63489) (n:=960) (m:=1088) (z:=(-94377)) (w:=(-105916)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 13) 61377 4160 (-264214) := join (a:=61377) (n:=2112) (m:=2048) (z:=(-63921)) (w:=(-200293)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 13) 57345 8192 (-740529) := join (a:=57345) (n:=4032) (m:=4160) (z:=(-476315)) (w:=(-264214)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 13) 49089 16448 (-1654036) := join (a:=49089) (n:=8256) (m:=8192) (z:=(-913507)) (w:=(-740529)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 13) 32769 32768 (-1696271) := join (a:=32769) (n:=16320) (m:=16448) (z:=(-42235)) (w:=(-1654036)) s0_85 s85_171
public theorem bound : Sum (candidate 13) 32769 32768 (-1696271) := s0_171
end ButheNumeric.Rect.RectHead13Part01
