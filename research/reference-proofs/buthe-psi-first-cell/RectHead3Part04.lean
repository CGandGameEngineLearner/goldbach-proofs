module
public import RectOps
namespace ButheNumeric.Rect.RectHead3Part04
private theorem s0_1 : Sum (candidate 3) 131073 192 78039 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 3) 131265 192 84210 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 3) 131073 384 162249 := join (a:=131073) (n:=192) (m:=192) (z:=78039) (w:=84210) s0_1 s1_2
private theorem s2_3 : Sum (candidate 3) 131457 192 82471 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 3) 131649 192 66058 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 3) 131841 192 62295 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 3) 131649 384 128353 := join (a:=131649) (n:=192) (m:=192) (z:=66058) (w:=62295) s3_4 s4_5
private theorem s2_5 : Sum (candidate 3) 131457 576 210824 := join (a:=131457) (n:=192) (m:=384) (z:=82471) (w:=128353) s2_3 s3_5
private theorem s0_5 : Sum (candidate 3) 131073 960 373073 := join (a:=131073) (n:=384) (m:=576) (z:=162249) (w:=210824) s0_2 s2_5
private theorem s5_6 : Sum (candidate 3) 132033 192 67704 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 3) 132225 192 65455 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 3) 132033 384 133159 := join (a:=132033) (n:=192) (m:=192) (z:=67704) (w:=65455) s5_6 s6_7
private theorem s7_8 : Sum (candidate 3) 132417 192 56390 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 3) 132609 192 64400 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 3) 132801 192 63663 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 3) 132609 384 128063 := join (a:=132609) (n:=192) (m:=192) (z:=64400) (w:=63663) s8_9 s9_10
private theorem s7_10 : Sum (candidate 3) 132417 576 184453 := join (a:=132417) (n:=192) (m:=384) (z:=56390) (w:=128063) s7_8 s8_10
private theorem s5_10 : Sum (candidate 3) 132033 960 317612 := join (a:=132033) (n:=384) (m:=576) (z:=133159) (w:=184453) s5_7 s7_10
private theorem s0_10 : Sum (candidate 3) 131073 1920 690685 := join (a:=131073) (n:=960) (m:=960) (z:=373073) (w:=317612) s0_5 s5_10
private theorem s10_11 : Sum (candidate 3) 132993 192 66754 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 3) 133185 192 71013 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 3) 132993 384 137767 := join (a:=132993) (n:=192) (m:=192) (z:=66754) (w:=71013) s10_11 s11_12
private theorem s12_13 : Sum (candidate 3) 133377 192 64108 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 3) 133569 192 56732 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 3) 133761 192 53223 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 3) 133569 384 109955 := join (a:=133569) (n:=192) (m:=192) (z:=56732) (w:=53223) s13_14 s14_15
private theorem s12_15 : Sum (candidate 3) 133377 576 174063 := join (a:=133377) (n:=192) (m:=384) (z:=64108) (w:=109955) s12_13 s13_15
private theorem s10_15 : Sum (candidate 3) 132993 960 311830 := join (a:=132993) (n:=384) (m:=576) (z:=137767) (w:=174063) s10_12 s12_15
private theorem s15_16 : Sum (candidate 3) 133953 192 61662 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 3) 134145 192 72782 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 3) 134337 192 73725 := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 3) 134145 384 146507 := join (a:=134145) (n:=192) (m:=192) (z:=72782) (w:=73725) s16_17 s17_18
private theorem s15_18 : Sum (candidate 3) 133953 576 208169 := join (a:=133953) (n:=192) (m:=384) (z:=61662) (w:=146507) s15_16 s16_18
private theorem s18_19 : Sum (candidate 3) 134529 192 58473 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 3) 134721 192 51359 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 3) 134913 192 57827 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 3) 134721 384 109186 := join (a:=134721) (n:=192) (m:=192) (z:=51359) (w:=57827) s19_20 s20_21
private theorem s18_21 : Sum (candidate 3) 134529 576 167659 := join (a:=134529) (n:=192) (m:=384) (z:=58473) (w:=109186) s18_19 s19_21
private theorem s15_21 : Sum (candidate 3) 133953 1152 375828 := join (a:=133953) (n:=576) (m:=576) (z:=208169) (w:=167659) s15_18 s18_21
private theorem s10_21 : Sum (candidate 3) 132993 2112 687658 := join (a:=132993) (n:=960) (m:=1152) (z:=311830) (w:=375828) s10_15 s15_21
private theorem s0_21 : Sum (candidate 3) 131073 4032 1378343 := join (a:=131073) (n:=1920) (m:=2112) (z:=690685) (w:=687658) s0_10 s10_21
private theorem s21_22 : Sum (candidate 3) 135105 192 61645 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 3) 135297 192 59507 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 3) 135105 384 121152 := join (a:=135105) (n:=192) (m:=192) (z:=61645) (w:=59507) s21_22 s22_23
private theorem s23_24 : Sum (candidate 3) 135489 192 61496 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 3) 135681 192 65627 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 3) 135873 192 66015 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 3) 135681 384 131642 := join (a:=135681) (n:=192) (m:=192) (z:=65627) (w:=66015) s24_25 s25_26
private theorem s23_26 : Sum (candidate 3) 135489 576 193138 := join (a:=135489) (n:=192) (m:=384) (z:=61496) (w:=131642) s23_24 s24_26
private theorem s21_26 : Sum (candidate 3) 135105 960 314290 := join (a:=135105) (n:=384) (m:=576) (z:=121152) (w:=193138) s21_23 s23_26
private theorem s26_27 : Sum (candidate 3) 136065 192 62526 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 3) 136257 192 67266 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 3) 136065 384 129792 := join (a:=136065) (n:=192) (m:=192) (z:=62526) (w:=67266) s26_27 s27_28
private theorem s28_29 : Sum (candidate 3) 136449 192 75394 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 3) 136641 192 72768 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 3) 136833 192 61579 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 3) 136641 384 134347 := join (a:=136641) (n:=192) (m:=192) (z:=72768) (w:=61579) s29_30 s30_31
private theorem s28_31 : Sum (candidate 3) 136449 576 209741 := join (a:=136449) (n:=192) (m:=384) (z:=75394) (w:=134347) s28_29 s29_31
private theorem s26_31 : Sum (candidate 3) 136065 960 339533 := join (a:=136065) (n:=384) (m:=576) (z:=129792) (w:=209741) s26_28 s28_31
private theorem s21_31 : Sum (candidate 3) 135105 1920 653823 := join (a:=135105) (n:=960) (m:=960) (z:=314290) (w:=339533) s21_26 s26_31
private theorem s31_32 : Sum (candidate 3) 137025 192 56079 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 3) 137217 192 47068 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 3) 137025 384 103147 := join (a:=137025) (n:=192) (m:=192) (z:=56079) (w:=47068) s31_32 s32_33
private theorem s33_34 : Sum (candidate 3) 137409 192 49049 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 3) 137601 192 50332 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 3) 137793 192 56816 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 3) 137601 384 107148 := join (a:=137601) (n:=192) (m:=192) (z:=50332) (w:=56816) s34_35 s35_36
private theorem s33_36 : Sum (candidate 3) 137409 576 156197 := join (a:=137409) (n:=192) (m:=384) (z:=49049) (w:=107148) s33_34 s34_36
private theorem s31_36 : Sum (candidate 3) 137025 960 259344 := join (a:=137025) (n:=384) (m:=576) (z:=103147) (w:=156197) s31_33 s33_36
private theorem s36_37 : Sum (candidate 3) 137985 192 59737 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 3) 138177 192 63784 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 3) 138369 192 59075 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 3) 138177 384 122859 := join (a:=138177) (n:=192) (m:=192) (z:=63784) (w:=59075) s37_38 s38_39
private theorem s36_39 : Sum (candidate 3) 137985 576 182596 := join (a:=137985) (n:=192) (m:=384) (z:=59737) (w:=122859) s36_37 s37_39
private theorem s39_40 : Sum (candidate 3) 138561 192 54431 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 3) 138753 192 50789 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 3) 138945 192 63559 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 3) 138753 384 114348 := join (a:=138753) (n:=192) (m:=192) (z:=50789) (w:=63559) s40_41 s41_42
private theorem s39_42 : Sum (candidate 3) 138561 576 168779 := join (a:=138561) (n:=192) (m:=384) (z:=54431) (w:=114348) s39_40 s40_42
private theorem s36_42 : Sum (candidate 3) 137985 1152 351375 := join (a:=137985) (n:=576) (m:=576) (z:=182596) (w:=168779) s36_39 s39_42
private theorem s31_42 : Sum (candidate 3) 137025 2112 610719 := join (a:=137025) (n:=960) (m:=1152) (z:=259344) (w:=351375) s31_36 s36_42
private theorem s21_42 : Sum (candidate 3) 135105 4032 1264542 := join (a:=135105) (n:=1920) (m:=2112) (z:=653823) (w:=610719) s21_31 s31_42
private theorem s0_42 : Sum (candidate 3) 131073 8064 2642885 := join (a:=131073) (n:=4032) (m:=4032) (z:=1378343) (w:=1264542) s0_21 s21_42
private theorem s42_43 : Sum (candidate 3) 139137 192 67365 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 3) 139329 192 59680 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 3) 139137 384 127045 := join (a:=139137) (n:=192) (m:=192) (z:=67365) (w:=59680) s42_43 s43_44
private theorem s44_45 : Sum (candidate 3) 139521 192 59996 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 3) 139713 192 60280 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 3) 139905 192 57488 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 3) 139713 384 117768 := join (a:=139713) (n:=192) (m:=192) (z:=60280) (w:=57488) s45_46 s46_47
private theorem s44_47 : Sum (candidate 3) 139521 576 177764 := join (a:=139521) (n:=192) (m:=384) (z:=59996) (w:=117768) s44_45 s45_47
private theorem s42_47 : Sum (candidate 3) 139137 960 304809 := join (a:=139137) (n:=384) (m:=576) (z:=127045) (w:=177764) s42_44 s44_47
private theorem s47_48 : Sum (candidate 3) 140097 192 60135 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 3) 140289 192 49266 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 3) 140097 384 109401 := join (a:=140097) (n:=192) (m:=192) (z:=60135) (w:=49266) s47_48 s48_49
private theorem s49_50 : Sum (candidate 3) 140481 192 54431 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 3) 140673 192 50470 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 3) 140865 192 39038 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 3) 140673 384 89508 := join (a:=140673) (n:=192) (m:=192) (z:=50470) (w:=39038) s50_51 s51_52
private theorem s49_52 : Sum (candidate 3) 140481 576 143939 := join (a:=140481) (n:=192) (m:=384) (z:=54431) (w:=89508) s49_50 s50_52
private theorem s47_52 : Sum (candidate 3) 140097 960 253340 := join (a:=140097) (n:=384) (m:=576) (z:=109401) (w:=143939) s47_49 s49_52
private theorem s42_52 : Sum (candidate 3) 139137 1920 558149 := join (a:=139137) (n:=960) (m:=960) (z:=304809) (w:=253340) s42_47 s47_52
private theorem s52_53 : Sum (candidate 3) 141057 192 37493 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 3) 141249 192 36001 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 3) 141057 384 73494 := join (a:=141057) (n:=192) (m:=192) (z:=37493) (w:=36001) s52_53 s53_54
private theorem s54_55 : Sum (candidate 3) 141441 192 33421 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 3) 141633 192 27084 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 3) 141825 192 23161 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 3) 141633 384 50245 := join (a:=141633) (n:=192) (m:=192) (z:=27084) (w:=23161) s55_56 s56_57
private theorem s54_57 : Sum (candidate 3) 141441 576 83666 := join (a:=141441) (n:=192) (m:=384) (z:=33421) (w:=50245) s54_55 s55_57
private theorem s52_57 : Sum (candidate 3) 141057 960 157160 := join (a:=141057) (n:=384) (m:=576) (z:=73494) (w:=83666) s52_54 s54_57
private theorem s57_58 : Sum (candidate 3) 142017 192 18168 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 3) 142209 192 13765 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 3) 142401 192 18352 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 3) 142209 384 32117 := join (a:=142209) (n:=192) (m:=192) (z:=13765) (w:=18352) s58_59 s59_60
private theorem s57_60 : Sum (candidate 3) 142017 576 50285 := join (a:=142017) (n:=192) (m:=384) (z:=18168) (w:=32117) s57_58 s58_60
private theorem s60_61 : Sum (candidate 3) 142593 192 9766 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 3) 142785 192 8163 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 3) 142977 192 2116 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 3) 142785 384 10279 := join (a:=142785) (n:=192) (m:=192) (z:=8163) (w:=2116) s61_62 s62_63
private theorem s60_63 : Sum (candidate 3) 142593 576 20045 := join (a:=142593) (n:=192) (m:=384) (z:=9766) (w:=10279) s60_61 s61_63
private theorem s57_63 : Sum (candidate 3) 142017 1152 70330 := join (a:=142017) (n:=576) (m:=576) (z:=50285) (w:=20045) s57_60 s60_63
private theorem s52_63 : Sum (candidate 3) 141057 2112 227490 := join (a:=141057) (n:=960) (m:=1152) (z:=157160) (w:=70330) s52_57 s57_63
private theorem s42_63 : Sum (candidate 3) 139137 4032 785639 := join (a:=139137) (n:=1920) (m:=2112) (z:=558149) (w:=227490) s42_52 s52_63
private theorem s63_64 : Sum (candidate 3) 143169 192 5012 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 3) 143361 192 (-11529) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 3) 143169 384 (-6517) := join (a:=143169) (n:=192) (m:=192) (z:=5012) (w:=(-11529)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 3) 143553 192 (-22335) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 3) 143745 192 (-29006) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 3) 143937 192 (-29621) := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 3) 143745 384 (-58627) := join (a:=143745) (n:=192) (m:=192) (z:=(-29006)) (w:=(-29621)) s66_67 s67_68
private theorem s65_68 : Sum (candidate 3) 143553 576 (-80962) := join (a:=143553) (n:=192) (m:=384) (z:=(-22335)) (w:=(-58627)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 3) 143169 960 (-87479) := join (a:=143169) (n:=384) (m:=576) (z:=(-6517)) (w:=(-80962)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 3) 144129 192 (-42586) := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 3) 144321 192 (-41194) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 3) 144513 192 (-43733) := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 3) 144321 384 (-84927) := join (a:=144321) (n:=192) (m:=192) (z:=(-41194)) (w:=(-43733)) s69_70 s70_71
private theorem s68_71 : Sum (candidate 3) 144129 576 (-127513) := join (a:=144129) (n:=192) (m:=384) (z:=(-42586)) (w:=(-84927)) s68_69 s69_71
private theorem s71_72 : Sum (candidate 3) 144705 192 (-43916) := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 3) 144897 192 (-35295) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 3) 145089 192 (-29825) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 3) 144897 384 (-65120) := join (a:=144897) (n:=192) (m:=192) (z:=(-35295)) (w:=(-29825)) s72_73 s73_74
private theorem s71_74 : Sum (candidate 3) 144705 576 (-109036) := join (a:=144705) (n:=192) (m:=384) (z:=(-43916)) (w:=(-65120)) s71_72 s72_74
private theorem s68_74 : Sum (candidate 3) 144129 1152 (-236549) := join (a:=144129) (n:=576) (m:=576) (z:=(-127513)) (w:=(-109036)) s68_71 s71_74
private theorem s63_74 : Sum (candidate 3) 143169 2112 (-324028) := join (a:=143169) (n:=960) (m:=1152) (z:=(-87479)) (w:=(-236549)) s63_68 s68_74
private theorem s74_75 : Sum (candidate 3) 145281 192 (-45026) := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 3) 145473 192 (-43902) := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 3) 145281 384 (-88928) := join (a:=145281) (n:=192) (m:=192) (z:=(-45026)) (w:=(-43902)) s74_75 s75_76
private theorem s76_77 : Sum (candidate 3) 145665 192 (-36428) := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 3) 145857 192 (-34301) := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 3) 146049 192 (-48678) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 3) 145857 384 (-82979) := join (a:=145857) (n:=192) (m:=192) (z:=(-34301)) (w:=(-48678)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 3) 145665 576 (-119407) := join (a:=145665) (n:=192) (m:=384) (z:=(-36428)) (w:=(-82979)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 3) 145281 960 (-208335) := join (a:=145281) (n:=384) (m:=576) (z:=(-88928)) (w:=(-119407)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 3) 146241 192 (-53270) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 3) 146433 192 (-49671) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 3) 146625 192 (-44759) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 3) 146433 384 (-94430) := join (a:=146433) (n:=192) (m:=192) (z:=(-49671)) (w:=(-44759)) s80_81 s81_82
private theorem s79_82 : Sum (candidate 3) 146241 576 (-147700) := join (a:=146241) (n:=192) (m:=384) (z:=(-53270)) (w:=(-94430)) s79_80 s80_82
private theorem s82_83 : Sum (candidate 3) 146817 192 (-38065) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 3) 147009 192 (-32391) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 3) 147201 192 (-30720) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 3) 147009 384 (-63111) := join (a:=147009) (n:=192) (m:=192) (z:=(-32391)) (w:=(-30720)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 3) 146817 576 (-101176) := join (a:=146817) (n:=192) (m:=384) (z:=(-38065)) (w:=(-63111)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 3) 146241 1152 (-248876) := join (a:=146241) (n:=576) (m:=576) (z:=(-147700)) (w:=(-101176)) s79_82 s82_85
private theorem s74_85 : Sum (candidate 3) 145281 2112 (-457211) := join (a:=145281) (n:=960) (m:=1152) (z:=(-208335)) (w:=(-248876)) s74_79 s79_85
private theorem s63_85 : Sum (candidate 3) 143169 4224 (-781239) := join (a:=143169) (n:=2112) (m:=2112) (z:=(-324028)) (w:=(-457211)) s63_74 s74_85
private theorem s42_85 : Sum (candidate 3) 139137 8256 4400 := join (a:=139137) (n:=4032) (m:=4224) (z:=785639) (w:=(-781239)) s42_63 s63_85
private theorem s0_85 : Sum (candidate 3) 131073 16320 2647285 := join (a:=131073) (n:=8064) (m:=8256) (z:=2642885) (w:=4400) s0_42 s42_85
private theorem s85_86 : Sum (candidate 3) 147393 192 (-31440) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 3) 147585 192 (-36393) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 3) 147393 384 (-67833) := join (a:=147393) (n:=192) (m:=192) (z:=(-31440)) (w:=(-36393)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 3) 147777 192 (-35093) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 3) 147969 192 (-41646) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 3) 148161 192 (-42593) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 3) 147969 384 (-84239) := join (a:=147969) (n:=192) (m:=192) (z:=(-41646)) (w:=(-42593)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 3) 147777 576 (-119332) := join (a:=147777) (n:=192) (m:=384) (z:=(-35093)) (w:=(-84239)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 3) 147393 960 (-187165) := join (a:=147393) (n:=384) (m:=576) (z:=(-67833)) (w:=(-119332)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 3) 148353 192 (-41170) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 3) 148545 192 (-35905) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 3) 148353 384 (-77075) := join (a:=148353) (n:=192) (m:=192) (z:=(-41170)) (w:=(-35905)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 3) 148737 192 (-37046) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 3) 148929 192 (-30783) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 3) 149121 192 (-22786) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 3) 148929 384 (-53569) := join (a:=148929) (n:=192) (m:=192) (z:=(-30783)) (w:=(-22786)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 3) 148737 576 (-90615) := join (a:=148737) (n:=192) (m:=384) (z:=(-37046)) (w:=(-53569)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 3) 148353 960 (-167690) := join (a:=148353) (n:=384) (m:=576) (z:=(-77075)) (w:=(-90615)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 3) 147393 1920 (-354855) := join (a:=147393) (n:=960) (m:=960) (z:=(-187165)) (w:=(-167690)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 3) 149313 192 (-10423) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 3) 149505 192 (-9717) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 3) 149313 384 (-20140) := join (a:=149313) (n:=192) (m:=192) (z:=(-10423)) (w:=(-9717)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 3) 149697 192 (-3359) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 3) 149889 192 (-10026) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 3) 150081 192 (-13514) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 3) 149889 384 (-23540) := join (a:=149889) (n:=192) (m:=192) (z:=(-10026)) (w:=(-13514)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 3) 149697 576 (-26899) := join (a:=149697) (n:=192) (m:=384) (z:=(-3359)) (w:=(-23540)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 3) 149313 960 (-47039) := join (a:=149313) (n:=384) (m:=576) (z:=(-20140)) (w:=(-26899)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 3) 150273 192 (-27130) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 3) 150465 192 (-39577) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 3) 150657 192 (-51086) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 3) 150465 384 (-90663) := join (a:=150465) (n:=192) (m:=192) (z:=(-39577)) (w:=(-51086)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 3) 150273 576 (-117793) := join (a:=150273) (n:=192) (m:=384) (z:=(-27130)) (w:=(-90663)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 3) 150849 192 (-42948) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 3) 151041 192 (-43358) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 3) 151233 192 (-45556) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 3) 151041 384 (-88914) := join (a:=151041) (n:=192) (m:=192) (z:=(-43358)) (w:=(-45556)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 3) 150849 576 (-131862) := join (a:=150849) (n:=192) (m:=384) (z:=(-42948)) (w:=(-88914)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 3) 150273 1152 (-249655) := join (a:=150273) (n:=576) (m:=576) (z:=(-117793)) (w:=(-131862)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 3) 149313 2112 (-296694) := join (a:=149313) (n:=960) (m:=1152) (z:=(-47039)) (w:=(-249655)) s95_100 s100_106
private theorem s85_106 : Sum (candidate 3) 147393 4032 (-651549) := join (a:=147393) (n:=1920) (m:=2112) (z:=(-354855)) (w:=(-296694)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 3) 151425 192 (-49892) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 3) 151617 192 (-57492) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 3) 151425 384 (-107384) := join (a:=151425) (n:=192) (m:=192) (z:=(-49892)) (w:=(-57492)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 3) 151809 192 (-60622) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 3) 152001 192 (-55383) := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 3) 152193 192 (-48990) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 3) 152001 384 (-104373) := join (a:=152001) (n:=192) (m:=192) (z:=(-55383)) (w:=(-48990)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 3) 151809 576 (-164995) := join (a:=151809) (n:=192) (m:=384) (z:=(-60622)) (w:=(-104373)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 3) 151425 960 (-272379) := join (a:=151425) (n:=384) (m:=576) (z:=(-107384)) (w:=(-164995)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 3) 152385 192 (-56215) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 3) 152577 192 (-58501) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 3) 152769 192 (-63933) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 3) 152577 384 (-122434) := join (a:=152577) (n:=192) (m:=192) (z:=(-58501)) (w:=(-63933)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 3) 152385 576 (-178649) := join (a:=152385) (n:=192) (m:=384) (z:=(-56215)) (w:=(-122434)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 3) 152961 192 (-64146) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 3) 153153 192 (-62651) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 3) 153345 192 (-64970) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 3) 153153 384 (-127621) := join (a:=153153) (n:=192) (m:=192) (z:=(-62651)) (w:=(-64970)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 3) 152961 576 (-191767) := join (a:=152961) (n:=192) (m:=384) (z:=(-64146)) (w:=(-127621)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 3) 152385 1152 (-370416) := join (a:=152385) (n:=576) (m:=576) (z:=(-178649)) (w:=(-191767)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 3) 151425 2112 (-642795) := join (a:=151425) (n:=960) (m:=1152) (z:=(-272379)) (w:=(-370416)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 3) 153537 192 (-69282) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 3) 153729 192 (-67039) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 3) 153537 384 (-136321) := join (a:=153537) (n:=192) (m:=192) (z:=(-69282)) (w:=(-67039)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 3) 153921 192 (-74376) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 3) 154113 192 (-85566) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 3) 154305 192 (-95056) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 3) 154113 384 (-180622) := join (a:=154113) (n:=192) (m:=192) (z:=(-85566)) (w:=(-95056)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 3) 153921 576 (-254998) := join (a:=153921) (n:=192) (m:=384) (z:=(-74376)) (w:=(-180622)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 3) 153537 960 (-391319) := join (a:=153537) (n:=384) (m:=576) (z:=(-136321)) (w:=(-254998)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 3) 154497 192 (-86930) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 3) 154689 192 (-79308) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 3) 154881 192 (-72093) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 3) 154689 384 (-151401) := join (a:=154689) (n:=192) (m:=192) (z:=(-79308)) (w:=(-72093)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 3) 154497 576 (-238331) := join (a:=154497) (n:=192) (m:=384) (z:=(-86930)) (w:=(-151401)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 3) 155073 192 (-81025) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 3) 155265 192 (-81428) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 3) 155457 192 (-74435) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 3) 155265 384 (-155863) := join (a:=155265) (n:=192) (m:=192) (z:=(-81428)) (w:=(-74435)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 3) 155073 576 (-236888) := join (a:=155073) (n:=192) (m:=384) (z:=(-81025)) (w:=(-155863)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 3) 154497 1152 (-475219) := join (a:=154497) (n:=576) (m:=576) (z:=(-238331)) (w:=(-236888)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 3) 153537 2112 (-866538) := join (a:=153537) (n:=960) (m:=1152) (z:=(-391319)) (w:=(-475219)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 3) 151425 4224 (-1509333) := join (a:=151425) (n:=2112) (m:=2112) (z:=(-642795)) (w:=(-866538)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 3) 147393 8256 (-2160882) := join (a:=147393) (n:=4032) (m:=4224) (z:=(-651549)) (w:=(-1509333)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 3) 155649 192 (-69442) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 3) 155841 192 (-75114) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 3) 155649 384 (-144556) := join (a:=155649) (n:=192) (m:=192) (z:=(-69442)) (w:=(-75114)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 3) 156033 192 (-81877) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 3) 156225 192 (-87934) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 3) 156417 192 (-81044) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 3) 156225 384 (-168978) := join (a:=156225) (n:=192) (m:=192) (z:=(-87934)) (w:=(-81044)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 3) 156033 576 (-250855) := join (a:=156033) (n:=192) (m:=384) (z:=(-81877)) (w:=(-168978)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 3) 155649 960 (-395411) := join (a:=155649) (n:=384) (m:=576) (z:=(-144556)) (w:=(-250855)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 3) 156609 192 (-81298) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 3) 156801 192 (-80014) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 3) 156609 384 (-161312) := join (a:=156609) (n:=192) (m:=192) (z:=(-81298)) (w:=(-80014)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 3) 156993 192 (-74074) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 3) 157185 192 (-77313) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 3) 157377 192 (-78244) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 3) 157185 384 (-155557) := join (a:=157185) (n:=192) (m:=192) (z:=(-77313)) (w:=(-78244)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 3) 156993 576 (-229631) := join (a:=156993) (n:=192) (m:=384) (z:=(-74074)) (w:=(-155557)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 3) 156609 960 (-390943) := join (a:=156609) (n:=384) (m:=576) (z:=(-161312)) (w:=(-229631)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 3) 155649 1920 (-786354) := join (a:=155649) (n:=960) (m:=960) (z:=(-395411)) (w:=(-390943)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 3) 157569 192 (-81310) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 3) 157761 192 (-93507) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 3) 157569 384 (-174817) := join (a:=157569) (n:=192) (m:=192) (z:=(-81310)) (w:=(-93507)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 3) 157953 192 (-88583) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 3) 158145 192 (-85576) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 3) 158337 192 (-82124) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 3) 158145 384 (-167700) := join (a:=158145) (n:=192) (m:=192) (z:=(-85576)) (w:=(-82124)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 3) 157953 576 (-256283) := join (a:=157953) (n:=192) (m:=384) (z:=(-88583)) (w:=(-167700)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 3) 157569 960 (-431100) := join (a:=157569) (n:=384) (m:=576) (z:=(-174817)) (w:=(-256283)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 3) 158529 192 (-73695) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 3) 158721 192 (-69164) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 3) 158913 192 (-68789) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 3) 158721 384 (-137953) := join (a:=158721) (n:=192) (m:=192) (z:=(-69164)) (w:=(-68789)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 3) 158529 576 (-211648) := join (a:=158529) (n:=192) (m:=384) (z:=(-73695)) (w:=(-137953)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 3) 159105 192 (-70375) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 3) 159297 192 (-62759) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 3) 159489 192 (-65792) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 3) 159297 384 (-128551) := join (a:=159297) (n:=192) (m:=192) (z:=(-62759)) (w:=(-65792)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 3) 159105 576 (-198926) := join (a:=159105) (n:=192) (m:=384) (z:=(-70375)) (w:=(-128551)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 3) 158529 1152 (-410574) := join (a:=158529) (n:=576) (m:=576) (z:=(-211648)) (w:=(-198926)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 3) 157569 2112 (-841674) := join (a:=157569) (n:=960) (m:=1152) (z:=(-431100)) (w:=(-410574)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 3) 155649 4032 (-1628028) := join (a:=155649) (n:=1920) (m:=2112) (z:=(-786354)) (w:=(-841674)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 3) 159681 192 (-63581) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 3) 159873 192 (-66178) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 3) 159681 384 (-129759) := join (a:=159681) (n:=192) (m:=192) (z:=(-63581)) (w:=(-66178)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 3) 160065 192 (-65408) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 3) 160257 192 (-56342) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 3) 160449 192 (-54048) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 3) 160257 384 (-110390) := join (a:=160257) (n:=192) (m:=192) (z:=(-56342)) (w:=(-54048)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 3) 160065 576 (-175798) := join (a:=160065) (n:=192) (m:=384) (z:=(-65408)) (w:=(-110390)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 3) 159681 960 (-305557) := join (a:=159681) (n:=384) (m:=576) (z:=(-129759)) (w:=(-175798)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 3) 160641 192 (-60155) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 3) 160833 192 (-65457) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 3) 161025 192 (-62208) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 3) 160833 384 (-127665) := join (a:=160833) (n:=192) (m:=192) (z:=(-65457)) (w:=(-62208)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 3) 160641 576 (-187820) := join (a:=160641) (n:=192) (m:=384) (z:=(-60155)) (w:=(-127665)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 3) 161217 192 (-61487) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 3) 161409 192 (-53982) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 3) 161601 192 (-47647) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 3) 161409 384 (-101629) := join (a:=161409) (n:=192) (m:=192) (z:=(-53982)) (w:=(-47647)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 3) 161217 576 (-163116) := join (a:=161217) (n:=192) (m:=384) (z:=(-61487)) (w:=(-101629)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 3) 160641 1152 (-350936) := join (a:=160641) (n:=576) (m:=576) (z:=(-187820)) (w:=(-163116)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 3) 159681 2112 (-656493) := join (a:=159681) (n:=960) (m:=1152) (z:=(-305557)) (w:=(-350936)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 3) 161793 192 (-50361) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 3) 161985 192 (-55958) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 3) 161793 384 (-106319) := join (a:=161793) (n:=192) (m:=192) (z:=(-50361)) (w:=(-55958)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 3) 162177 192 (-56407) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 3) 162369 192 (-53609) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 3) 162561 192 (-50156) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 3) 162369 384 (-103765) := join (a:=162369) (n:=192) (m:=192) (z:=(-53609)) (w:=(-50156)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 3) 162177 576 (-160172) := join (a:=162177) (n:=192) (m:=384) (z:=(-56407)) (w:=(-103765)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 3) 161793 960 (-266491) := join (a:=161793) (n:=384) (m:=576) (z:=(-106319)) (w:=(-160172)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 3) 162753 192 (-54130) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 3) 162945 192 (-54296) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 3) 163137 192 (-57751) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 3) 162945 384 (-112047) := join (a:=162945) (n:=192) (m:=192) (z:=(-54296)) (w:=(-57751)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 3) 162753 576 (-166177) := join (a:=162753) (n:=192) (m:=384) (z:=(-54130)) (w:=(-112047)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 3) 163329 192 (-63508) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 3) 163521 192 (-75575) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 3) 163713 128 (-53367) := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 3) 163521 320 (-128942) := join (a:=163521) (n:=192) (m:=128) (z:=(-75575)) (w:=(-53367)) s169_170 s170_171
private theorem s168_171 : Sum (candidate 3) 163329 512 (-192450) := join (a:=163329) (n:=192) (m:=320) (z:=(-63508)) (w:=(-128942)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 3) 162753 1088 (-358627) := join (a:=162753) (n:=576) (m:=512) (z:=(-166177)) (w:=(-192450)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 3) 161793 2048 (-625118) := join (a:=161793) (n:=960) (m:=1088) (z:=(-266491)) (w:=(-358627)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 3) 159681 4160 (-1281611) := join (a:=159681) (n:=2112) (m:=2048) (z:=(-656493)) (w:=(-625118)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 3) 155649 8192 (-2909639) := join (a:=155649) (n:=4032) (m:=4160) (z:=(-1628028)) (w:=(-1281611)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 3) 147393 16448 (-5070521) := join (a:=147393) (n:=8256) (m:=8192) (z:=(-2160882)) (w:=(-2909639)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 3) 131073 32768 (-2423236) := join (a:=131073) (n:=16320) (m:=16448) (z:=2647285) (w:=(-5070521)) s0_85 s85_171
public theorem bound : Sum (candidate 3) 131073 32768 (-2423236) := s0_171
end ButheNumeric.Rect.RectHead3Part04
