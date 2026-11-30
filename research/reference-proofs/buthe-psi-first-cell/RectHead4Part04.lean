module
public import RectOps
namespace ButheNumeric.Rect.RectHead4Part04
private theorem s0_1 : Sum (candidate 4) 131073 192 8309 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 4) 131265 192 3675 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 4) 131073 384 11984 := join (a:=131073) (n:=192) (m:=192) (z:=8309) (w:=3675) s0_1 s1_2
private theorem s2_3 : Sum (candidate 4) 131457 192 1183 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 4) 131649 192 5655 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 4) 131841 192 8122 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 4) 131649 384 13777 := join (a:=131649) (n:=192) (m:=192) (z:=5655) (w:=8122) s3_4 s4_5
private theorem s2_5 : Sum (candidate 4) 131457 576 14960 := join (a:=131457) (n:=192) (m:=384) (z:=1183) (w:=13777) s2_3 s3_5
private theorem s0_5 : Sum (candidate 4) 131073 960 26944 := join (a:=131073) (n:=384) (m:=576) (z:=11984) (w:=14960) s0_2 s2_5
private theorem s5_6 : Sum (candidate 4) 132033 192 11382 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 4) 132225 192 15932 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 4) 132033 384 27314 := join (a:=132033) (n:=192) (m:=192) (z:=11382) (w:=15932) s5_6 s6_7
private theorem s7_8 : Sum (candidate 4) 132417 192 14444 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 4) 132609 192 18172 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 4) 132801 192 21242 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 4) 132609 384 39414 := join (a:=132609) (n:=192) (m:=192) (z:=18172) (w:=21242) s8_9 s9_10
private theorem s7_10 : Sum (candidate 4) 132417 576 53858 := join (a:=132417) (n:=192) (m:=384) (z:=14444) (w:=39414) s7_8 s8_10
private theorem s5_10 : Sum (candidate 4) 132033 960 81172 := join (a:=132033) (n:=384) (m:=576) (z:=27314) (w:=53858) s5_7 s7_10
private theorem s0_10 : Sum (candidate 4) 131073 1920 108116 := join (a:=131073) (n:=960) (m:=960) (z:=26944) (w:=81172) s0_5 s5_10
private theorem s10_11 : Sum (candidate 4) 132993 192 22662 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 4) 133185 192 33329 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 4) 132993 384 55991 := join (a:=132993) (n:=192) (m:=192) (z:=22662) (w:=33329) s10_11 s11_12
private theorem s12_13 : Sum (candidate 4) 133377 192 28302 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 4) 133569 192 25131 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 4) 133761 192 25190 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 4) 133569 384 50321 := join (a:=133569) (n:=192) (m:=192) (z:=25131) (w:=25190) s13_14 s14_15
private theorem s12_15 : Sum (candidate 4) 133377 576 78623 := join (a:=133377) (n:=192) (m:=384) (z:=28302) (w:=50321) s12_13 s13_15
private theorem s10_15 : Sum (candidate 4) 132993 960 134614 := join (a:=132993) (n:=384) (m:=576) (z:=55991) (w:=78623) s10_12 s12_15
private theorem s15_16 : Sum (candidate 4) 133953 192 33549 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 4) 134145 192 35296 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 4) 134337 192 34759 := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 4) 134145 384 70055 := join (a:=134145) (n:=192) (m:=192) (z:=35296) (w:=34759) s16_17 s17_18
private theorem s15_18 : Sum (candidate 4) 133953 576 103604 := join (a:=133953) (n:=192) (m:=384) (z:=33549) (w:=70055) s15_16 s16_18
private theorem s18_19 : Sum (candidate 4) 134529 192 45618 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 4) 134721 192 63887 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 4) 134913 192 70762 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 4) 134721 384 134649 := join (a:=134721) (n:=192) (m:=192) (z:=63887) (w:=70762) s19_20 s20_21
private theorem s18_21 : Sum (candidate 4) 134529 576 180267 := join (a:=134529) (n:=192) (m:=384) (z:=45618) (w:=134649) s18_19 s19_21
private theorem s15_21 : Sum (candidate 4) 133953 1152 283871 := join (a:=133953) (n:=576) (m:=576) (z:=103604) (w:=180267) s15_18 s18_21
private theorem s10_21 : Sum (candidate 4) 132993 2112 418485 := join (a:=132993) (n:=960) (m:=1152) (z:=134614) (w:=283871) s10_15 s15_21
private theorem s0_21 : Sum (candidate 4) 131073 4032 526601 := join (a:=131073) (n:=1920) (m:=2112) (z:=108116) (w:=418485) s0_10 s10_21
private theorem s21_22 : Sum (candidate 4) 135105 192 64925 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 4) 135297 192 64647 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 4) 135105 384 129572 := join (a:=135105) (n:=192) (m:=192) (z:=64925) (w:=64647) s21_22 s22_23
private theorem s23_24 : Sum (candidate 4) 135489 192 66779 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 4) 135681 192 65935 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 4) 135873 192 63207 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 4) 135681 384 129142 := join (a:=135681) (n:=192) (m:=192) (z:=65935) (w:=63207) s24_25 s25_26
private theorem s23_26 : Sum (candidate 4) 135489 576 195921 := join (a:=135489) (n:=192) (m:=384) (z:=66779) (w:=129142) s23_24 s24_26
private theorem s21_26 : Sum (candidate 4) 135105 960 325493 := join (a:=135105) (n:=384) (m:=576) (z:=129572) (w:=195921) s21_23 s23_26
private theorem s26_27 : Sum (candidate 4) 136065 192 49951 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 4) 136257 192 50790 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 4) 136065 384 100741 := join (a:=136065) (n:=192) (m:=192) (z:=49951) (w:=50790) s26_27 s27_28
private theorem s28_29 : Sum (candidate 4) 136449 192 54772 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 4) 136641 192 57017 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 4) 136833 192 60567 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 4) 136641 384 117584 := join (a:=136641) (n:=192) (m:=192) (z:=57017) (w:=60567) s29_30 s30_31
private theorem s28_31 : Sum (candidate 4) 136449 576 172356 := join (a:=136449) (n:=192) (m:=384) (z:=54772) (w:=117584) s28_29 s29_31
private theorem s26_31 : Sum (candidate 4) 136065 960 273097 := join (a:=136065) (n:=384) (m:=576) (z:=100741) (w:=172356) s26_28 s28_31
private theorem s21_31 : Sum (candidate 4) 135105 1920 598590 := join (a:=135105) (n:=960) (m:=960) (z:=325493) (w:=273097) s21_26 s26_31
private theorem s31_32 : Sum (candidate 4) 137025 192 73220 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 4) 137217 192 78629 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 4) 137025 384 151849 := join (a:=137025) (n:=192) (m:=192) (z:=73220) (w:=78629) s31_32 s32_33
private theorem s33_34 : Sum (candidate 4) 137409 192 70733 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 4) 137601 192 69959 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 4) 137793 192 71129 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 4) 137601 384 141088 := join (a:=137601) (n:=192) (m:=192) (z:=69959) (w:=71129) s34_35 s35_36
private theorem s33_36 : Sum (candidate 4) 137409 576 211821 := join (a:=137409) (n:=192) (m:=384) (z:=70733) (w:=141088) s33_34 s34_36
private theorem s31_36 : Sum (candidate 4) 137025 960 363670 := join (a:=137025) (n:=384) (m:=576) (z:=151849) (w:=211821) s31_33 s33_36
private theorem s36_37 : Sum (candidate 4) 137985 192 71816 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 4) 138177 192 72535 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 4) 138369 192 75733 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 4) 138177 384 148268 := join (a:=138177) (n:=192) (m:=192) (z:=72535) (w:=75733) s37_38 s38_39
private theorem s36_39 : Sum (candidate 4) 137985 576 220084 := join (a:=137985) (n:=192) (m:=384) (z:=71816) (w:=148268) s36_37 s37_39
private theorem s39_40 : Sum (candidate 4) 138561 192 82050 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 4) 138753 192 79349 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 4) 138945 192 94285 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 4) 138753 384 173634 := join (a:=138753) (n:=192) (m:=192) (z:=79349) (w:=94285) s40_41 s41_42
private theorem s39_42 : Sum (candidate 4) 138561 576 255684 := join (a:=138561) (n:=192) (m:=384) (z:=82050) (w:=173634) s39_40 s40_42
private theorem s36_42 : Sum (candidate 4) 137985 1152 475768 := join (a:=137985) (n:=576) (m:=576) (z:=220084) (w:=255684) s36_39 s39_42
private theorem s31_42 : Sum (candidate 4) 137025 2112 839438 := join (a:=137025) (n:=960) (m:=1152) (z:=363670) (w:=475768) s31_36 s36_42
private theorem s21_42 : Sum (candidate 4) 135105 4032 1438028 := join (a:=135105) (n:=1920) (m:=2112) (z:=598590) (w:=839438) s21_31 s31_42
private theorem s0_42 : Sum (candidate 4) 131073 8064 1964629 := join (a:=131073) (n:=4032) (m:=4032) (z:=526601) (w:=1438028) s0_21 s21_42
private theorem s42_43 : Sum (candidate 4) 139137 192 99721 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 4) 139329 192 100516 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 4) 139137 384 200237 := join (a:=139137) (n:=192) (m:=192) (z:=99721) (w:=100516) s42_43 s43_44
private theorem s44_45 : Sum (candidate 4) 139521 192 99015 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 4) 139713 192 93673 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 4) 139905 192 92126 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 4) 139713 384 185799 := join (a:=139713) (n:=192) (m:=192) (z:=93673) (w:=92126) s45_46 s46_47
private theorem s44_47 : Sum (candidate 4) 139521 576 284814 := join (a:=139521) (n:=192) (m:=384) (z:=99015) (w:=185799) s44_45 s45_47
private theorem s42_47 : Sum (candidate 4) 139137 960 485051 := join (a:=139137) (n:=384) (m:=576) (z:=200237) (w:=284814) s42_44 s44_47
private theorem s47_48 : Sum (candidate 4) 140097 192 81084 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 4) 140289 192 85914 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 4) 140097 384 166998 := join (a:=140097) (n:=192) (m:=192) (z:=81084) (w:=85914) s47_48 s48_49
private theorem s49_50 : Sum (candidate 4) 140481 192 89063 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 4) 140673 192 86138 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 4) 140865 192 88543 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 4) 140673 384 174681 := join (a:=140673) (n:=192) (m:=192) (z:=86138) (w:=88543) s50_51 s51_52
private theorem s49_52 : Sum (candidate 4) 140481 576 263744 := join (a:=140481) (n:=192) (m:=384) (z:=89063) (w:=174681) s49_50 s50_52
private theorem s47_52 : Sum (candidate 4) 140097 960 430742 := join (a:=140097) (n:=384) (m:=576) (z:=166998) (w:=263744) s47_49 s49_52
private theorem s42_52 : Sum (candidate 4) 139137 1920 915793 := join (a:=139137) (n:=960) (m:=960) (z:=485051) (w:=430742) s42_47 s47_52
private theorem s52_53 : Sum (candidate 4) 141057 192 87090 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 4) 141249 192 84518 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 4) 141057 384 171608 := join (a:=141057) (n:=192) (m:=192) (z:=87090) (w:=84518) s52_53 s53_54
private theorem s54_55 : Sum (candidate 4) 141441 192 82167 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 4) 141633 192 87066 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 4) 141825 192 82564 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 4) 141633 384 169630 := join (a:=141633) (n:=192) (m:=192) (z:=87066) (w:=82564) s55_56 s56_57
private theorem s54_57 : Sum (candidate 4) 141441 576 251797 := join (a:=141441) (n:=192) (m:=384) (z:=82167) (w:=169630) s54_55 s55_57
private theorem s52_57 : Sum (candidate 4) 141057 960 423405 := join (a:=141057) (n:=384) (m:=576) (z:=171608) (w:=251797) s52_54 s54_57
private theorem s57_58 : Sum (candidate 4) 142017 192 64790 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 4) 142209 192 55737 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 4) 142401 192 52556 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 4) 142209 384 108293 := join (a:=142209) (n:=192) (m:=192) (z:=55737) (w:=52556) s58_59 s59_60
private theorem s57_60 : Sum (candidate 4) 142017 576 173083 := join (a:=142017) (n:=192) (m:=384) (z:=64790) (w:=108293) s57_58 s58_60
private theorem s60_61 : Sum (candidate 4) 142593 192 55745 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 4) 142785 192 52781 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 4) 142977 192 58828 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 4) 142785 384 111609 := join (a:=142785) (n:=192) (m:=192) (z:=52781) (w:=58828) s61_62 s62_63
private theorem s60_63 : Sum (candidate 4) 142593 576 167354 := join (a:=142593) (n:=192) (m:=384) (z:=55745) (w:=111609) s60_61 s61_63
private theorem s57_63 : Sum (candidate 4) 142017 1152 340437 := join (a:=142017) (n:=576) (m:=576) (z:=173083) (w:=167354) s57_60 s60_63
private theorem s52_63 : Sum (candidate 4) 141057 2112 763842 := join (a:=141057) (n:=960) (m:=1152) (z:=423405) (w:=340437) s52_57 s57_63
private theorem s42_63 : Sum (candidate 4) 139137 4032 1679635 := join (a:=139137) (n:=1920) (m:=2112) (z:=915793) (w:=763842) s42_52 s52_63
private theorem s63_64 : Sum (candidate 4) 143169 192 69217 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 4) 143361 192 62886 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 4) 143169 384 132103 := join (a:=143169) (n:=192) (m:=192) (z:=69217) (w:=62886) s63_64 s64_65
private theorem s65_66 : Sum (candidate 4) 143553 192 63214 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 4) 143745 192 68395 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 4) 143937 192 62390 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 4) 143745 384 130785 := join (a:=143745) (n:=192) (m:=192) (z:=68395) (w:=62390) s66_67 s67_68
private theorem s65_68 : Sum (candidate 4) 143553 576 193999 := join (a:=143553) (n:=192) (m:=384) (z:=63214) (w:=130785) s65_66 s66_68
private theorem s63_68 : Sum (candidate 4) 143169 960 326102 := join (a:=143169) (n:=384) (m:=576) (z:=132103) (w:=193999) s63_65 s65_68
private theorem s68_69 : Sum (candidate 4) 144129 192 58090 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 4) 144321 192 50402 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 4) 144513 192 44693 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 4) 144321 384 95095 := join (a:=144321) (n:=192) (m:=192) (z:=50402) (w:=44693) s69_70 s70_71
private theorem s68_71 : Sum (candidate 4) 144129 576 153185 := join (a:=144129) (n:=192) (m:=384) (z:=58090) (w:=95095) s68_69 s69_71
private theorem s71_72 : Sum (candidate 4) 144705 192 40997 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 4) 144897 192 33336 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 4) 145089 192 28977 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 4) 144897 384 62313 := join (a:=144897) (n:=192) (m:=192) (z:=33336) (w:=28977) s72_73 s73_74
private theorem s71_74 : Sum (candidate 4) 144705 576 103310 := join (a:=144705) (n:=192) (m:=384) (z:=40997) (w:=62313) s71_72 s72_74
private theorem s68_74 : Sum (candidate 4) 144129 1152 256495 := join (a:=144129) (n:=576) (m:=576) (z:=153185) (w:=103310) s68_71 s71_74
private theorem s63_74 : Sum (candidate 4) 143169 2112 582597 := join (a:=143169) (n:=960) (m:=1152) (z:=326102) (w:=256495) s63_68 s68_74
private theorem s74_75 : Sum (candidate 4) 145281 192 26414 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 4) 145473 192 19582 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 4) 145281 384 45996 := join (a:=145281) (n:=192) (m:=192) (z:=26414) (w:=19582) s74_75 s75_76
private theorem s76_77 : Sum (candidate 4) 145665 192 23107 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 4) 145857 192 21459 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 4) 146049 192 8633 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 4) 145857 384 30092 := join (a:=145857) (n:=192) (m:=192) (z:=21459) (w:=8633) s77_78 s78_79
private theorem s76_79 : Sum (candidate 4) 145665 576 53199 := join (a:=145665) (n:=192) (m:=384) (z:=23107) (w:=30092) s76_77 s77_79
private theorem s74_79 : Sum (candidate 4) 145281 960 99195 := join (a:=145281) (n:=384) (m:=576) (z:=45996) (w:=53199) s74_76 s76_79
private theorem s79_80 : Sum (candidate 4) 146241 192 8672 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 4) 146433 192 15618 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 4) 146625 192 15992 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 4) 146433 384 31610 := join (a:=146433) (n:=192) (m:=192) (z:=15618) (w:=15992) s80_81 s81_82
private theorem s79_82 : Sum (candidate 4) 146241 576 40282 := join (a:=146241) (n:=192) (m:=384) (z:=8672) (w:=31610) s79_80 s80_82
private theorem s82_83 : Sum (candidate 4) 146817 192 14367 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 4) 147009 192 23495 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 4) 147201 192 34574 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 4) 147009 384 58069 := join (a:=147009) (n:=192) (m:=192) (z:=23495) (w:=34574) s83_84 s84_85
private theorem s82_85 : Sum (candidate 4) 146817 576 72436 := join (a:=146817) (n:=192) (m:=384) (z:=14367) (w:=58069) s82_83 s83_85
private theorem s79_85 : Sum (candidate 4) 146241 1152 112718 := join (a:=146241) (n:=576) (m:=576) (z:=40282) (w:=72436) s79_82 s82_85
private theorem s74_85 : Sum (candidate 4) 145281 2112 211913 := join (a:=145281) (n:=960) (m:=1152) (z:=99195) (w:=112718) s74_79 s79_85
private theorem s63_85 : Sum (candidate 4) 143169 4224 794510 := join (a:=143169) (n:=2112) (m:=2112) (z:=582597) (w:=211913) s63_74 s74_85
private theorem s42_85 : Sum (candidate 4) 139137 8256 2474145 := join (a:=139137) (n:=4032) (m:=4224) (z:=1679635) (w:=794510) s42_63 s63_85
private theorem s0_85 : Sum (candidate 4) 131073 16320 4438774 := join (a:=131073) (n:=8064) (m:=8256) (z:=1964629) (w:=2474145) s0_42 s42_85
private theorem s85_86 : Sum (candidate 4) 147393 192 37031 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 4) 147585 192 40859 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 4) 147393 384 77890 := join (a:=147393) (n:=192) (m:=192) (z:=37031) (w:=40859) s85_86 s86_87
private theorem s87_88 : Sum (candidate 4) 147777 192 42193 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 4) 147969 192 36990 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 4) 148161 192 29729 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 4) 147969 384 66719 := join (a:=147969) (n:=192) (m:=192) (z:=36990) (w:=29729) s88_89 s89_90
private theorem s87_90 : Sum (candidate 4) 147777 576 108912 := join (a:=147777) (n:=192) (m:=384) (z:=42193) (w:=66719) s87_88 s88_90
private theorem s85_90 : Sum (candidate 4) 147393 960 186802 := join (a:=147393) (n:=384) (m:=576) (z:=77890) (w:=108912) s85_87 s87_90
private theorem s90_91 : Sum (candidate 4) 148353 192 30902 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 4) 148545 192 25996 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 4) 148353 384 56898 := join (a:=148353) (n:=192) (m:=192) (z:=30902) (w:=25996) s90_91 s91_92
private theorem s92_93 : Sum (candidate 4) 148737 192 18576 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 4) 148929 192 19996 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 4) 149121 192 20634 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 4) 148929 384 40630 := join (a:=148929) (n:=192) (m:=192) (z:=19996) (w:=20634) s93_94 s94_95
private theorem s92_95 : Sum (candidate 4) 148737 576 59206 := join (a:=148737) (n:=192) (m:=384) (z:=18576) (w:=40630) s92_93 s93_95
private theorem s90_95 : Sum (candidate 4) 148353 960 116104 := join (a:=148353) (n:=384) (m:=576) (z:=56898) (w:=59206) s90_92 s92_95
private theorem s85_95 : Sum (candidate 4) 147393 1920 302906 := join (a:=147393) (n:=960) (m:=960) (z:=186802) (w:=116104) s85_90 s90_95
private theorem s95_96 : Sum (candidate 4) 149313 192 27471 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 4) 149505 192 25156 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 4) 149313 384 52627 := join (a:=149313) (n:=192) (m:=192) (z:=27471) (w:=25156) s95_96 s96_97
private theorem s97_98 : Sum (candidate 4) 149697 192 24085 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 4) 149889 192 33107 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 4) 150081 192 32715 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 4) 149889 384 65822 := join (a:=149889) (n:=192) (m:=192) (z:=33107) (w:=32715) s98_99 s99_100
private theorem s97_100 : Sum (candidate 4) 149697 576 89907 := join (a:=149697) (n:=192) (m:=384) (z:=24085) (w:=65822) s97_98 s98_100
private theorem s95_100 : Sum (candidate 4) 149313 960 142534 := join (a:=149313) (n:=384) (m:=576) (z:=52627) (w:=89907) s95_97 s97_100
private theorem s100_101 : Sum (candidate 4) 150273 192 31002 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 4) 150465 192 29776 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 4) 150657 192 27877 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 4) 150465 384 57653 := join (a:=150465) (n:=192) (m:=192) (z:=29776) (w:=27877) s101_102 s102_103
private theorem s100_103 : Sum (candidate 4) 150273 576 88655 := join (a:=150273) (n:=192) (m:=384) (z:=31002) (w:=57653) s100_101 s101_103
private theorem s103_104 : Sum (candidate 4) 150849 192 33310 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 4) 151041 192 44820 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 4) 151233 192 41816 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 4) 151041 384 86636 := join (a:=151041) (n:=192) (m:=192) (z:=44820) (w:=41816) s104_105 s105_106
private theorem s103_106 : Sum (candidate 4) 150849 576 119946 := join (a:=150849) (n:=192) (m:=384) (z:=33310) (w:=86636) s103_104 s104_106
private theorem s100_106 : Sum (candidate 4) 150273 1152 208601 := join (a:=150273) (n:=576) (m:=576) (z:=88655) (w:=119946) s100_103 s103_106
private theorem s95_106 : Sum (candidate 4) 149313 2112 351135 := join (a:=149313) (n:=960) (m:=1152) (z:=142534) (w:=208601) s95_100 s100_106
private theorem s85_106 : Sum (candidate 4) 147393 4032 654041 := join (a:=147393) (n:=1920) (m:=2112) (z:=302906) (w:=351135) s85_95 s95_106
private theorem s106_107 : Sum (candidate 4) 151425 192 38659 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 4) 151617 192 39765 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 4) 151425 384 78424 := join (a:=151425) (n:=192) (m:=192) (z:=38659) (w:=39765) s106_107 s107_108
private theorem s108_109 : Sum (candidate 4) 151809 192 36070 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 4) 152001 192 32562 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 4) 152193 192 31243 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 4) 152001 384 63805 := join (a:=152001) (n:=192) (m:=192) (z:=32562) (w:=31243) s109_110 s110_111
private theorem s108_111 : Sum (candidate 4) 151809 576 99875 := join (a:=151809) (n:=192) (m:=384) (z:=36070) (w:=63805) s108_109 s109_111
private theorem s106_111 : Sum (candidate 4) 151425 960 178299 := join (a:=151425) (n:=384) (m:=576) (z:=78424) (w:=99875) s106_108 s108_111
private theorem s111_112 : Sum (candidate 4) 152385 192 22282 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 4) 152577 192 10264 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 4) 152769 192 11186 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 4) 152577 384 21450 := join (a:=152577) (n:=192) (m:=192) (z:=10264) (w:=11186) s112_113 s113_114
private theorem s111_114 : Sum (candidate 4) 152385 576 43732 := join (a:=152385) (n:=192) (m:=384) (z:=22282) (w:=21450) s111_112 s112_114
private theorem s114_115 : Sum (candidate 4) 152961 192 18041 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 4) 153153 192 25983 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 4) 153345 192 26107 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 4) 153153 384 52090 := join (a:=153153) (n:=192) (m:=192) (z:=25983) (w:=26107) s115_116 s116_117
private theorem s114_117 : Sum (candidate 4) 152961 576 70131 := join (a:=152961) (n:=192) (m:=384) (z:=18041) (w:=52090) s114_115 s115_117
private theorem s111_117 : Sum (candidate 4) 152385 1152 113863 := join (a:=152385) (n:=576) (m:=576) (z:=43732) (w:=70131) s111_114 s114_117
private theorem s106_117 : Sum (candidate 4) 151425 2112 292162 := join (a:=151425) (n:=960) (m:=1152) (z:=178299) (w:=113863) s106_111 s111_117
private theorem s117_118 : Sum (candidate 4) 153537 192 31673 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 4) 153729 192 39593 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 4) 153537 384 71266 := join (a:=153537) (n:=192) (m:=192) (z:=31673) (w:=39593) s117_118 s118_119
private theorem s119_120 : Sum (candidate 4) 153921 192 39485 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 4) 154113 192 36716 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 4) 154305 192 33460 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 4) 154113 384 70176 := join (a:=154113) (n:=192) (m:=192) (z:=36716) (w:=33460) s120_121 s121_122
private theorem s119_122 : Sum (candidate 4) 153921 576 109661 := join (a:=153921) (n:=192) (m:=384) (z:=39485) (w:=70176) s119_120 s120_122
private theorem s117_122 : Sum (candidate 4) 153537 960 180927 := join (a:=153537) (n:=384) (m:=576) (z:=71266) (w:=109661) s117_119 s119_122
private theorem s122_123 : Sum (candidate 4) 154497 192 36994 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 4) 154689 192 38826 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 4) 154881 192 37861 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 4) 154689 384 76687 := join (a:=154689) (n:=192) (m:=192) (z:=38826) (w:=37861) s123_124 s124_125
private theorem s122_125 : Sum (candidate 4) 154497 576 113681 := join (a:=154497) (n:=192) (m:=384) (z:=36994) (w:=76687) s122_123 s123_125
private theorem s125_126 : Sum (candidate 4) 155073 192 36277 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 4) 155265 192 25396 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 4) 155457 192 19794 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 4) 155265 384 45190 := join (a:=155265) (n:=192) (m:=192) (z:=25396) (w:=19794) s126_127 s127_128
private theorem s125_128 : Sum (candidate 4) 155073 576 81467 := join (a:=155073) (n:=192) (m:=384) (z:=36277) (w:=45190) s125_126 s126_128
private theorem s122_128 : Sum (candidate 4) 154497 1152 195148 := join (a:=154497) (n:=576) (m:=576) (z:=113681) (w:=81467) s122_125 s125_128
private theorem s117_128 : Sum (candidate 4) 153537 2112 376075 := join (a:=153537) (n:=960) (m:=1152) (z:=180927) (w:=195148) s117_122 s122_128
private theorem s106_128 : Sum (candidate 4) 151425 4224 668237 := join (a:=151425) (n:=2112) (m:=2112) (z:=292162) (w:=376075) s106_117 s117_128
private theorem s85_128 : Sum (candidate 4) 147393 8256 1322278 := join (a:=147393) (n:=4032) (m:=4224) (z:=654041) (w:=668237) s85_106 s106_128
private theorem s128_129 : Sum (candidate 4) 155649 192 25050 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 4) 155841 192 33674 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 4) 155649 384 58724 := join (a:=155649) (n:=192) (m:=192) (z:=25050) (w:=33674) s128_129 s129_130
private theorem s130_131 : Sum (candidate 4) 156033 192 34131 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 4) 156225 192 29596 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 4) 156417 192 30079 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 4) 156225 384 59675 := join (a:=156225) (n:=192) (m:=192) (z:=29596) (w:=30079) s131_132 s132_133
private theorem s130_133 : Sum (candidate 4) 156033 576 93806 := join (a:=156033) (n:=192) (m:=384) (z:=34131) (w:=59675) s130_131 s131_133
private theorem s128_133 : Sum (candidate 4) 155649 960 152530 := join (a:=155649) (n:=384) (m:=576) (z:=58724) (w:=93806) s128_130 s130_133
private theorem s133_134 : Sum (candidate 4) 156609 192 32573 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 4) 156801 192 34754 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 4) 156609 384 67327 := join (a:=156609) (n:=192) (m:=192) (z:=32573) (w:=34754) s133_134 s134_135
private theorem s135_136 : Sum (candidate 4) 156993 192 31429 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 4) 157185 192 27395 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 4) 157377 192 21903 := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 4) 157185 384 49298 := join (a:=157185) (n:=192) (m:=192) (z:=27395) (w:=21903) s136_137 s137_138
private theorem s135_138 : Sum (candidate 4) 156993 576 80727 := join (a:=156993) (n:=192) (m:=384) (z:=31429) (w:=49298) s135_136 s136_138
private theorem s133_138 : Sum (candidate 4) 156609 960 148054 := join (a:=156609) (n:=384) (m:=576) (z:=67327) (w:=80727) s133_135 s135_138
private theorem s128_138 : Sum (candidate 4) 155649 1920 300584 := join (a:=155649) (n:=960) (m:=960) (z:=152530) (w:=148054) s128_133 s133_138
private theorem s138_139 : Sum (candidate 4) 157569 192 15211 := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 4) 157761 192 14827 := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 4) 157569 384 30038 := join (a:=157569) (n:=192) (m:=192) (z:=15211) (w:=14827) s138_139 s139_140
private theorem s140_141 : Sum (candidate 4) 157953 192 17884 := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 4) 158145 192 13060 := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 4) 158337 192 9414 := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 4) 158145 384 22474 := join (a:=158145) (n:=192) (m:=192) (z:=13060) (w:=9414) s141_142 s142_143
private theorem s140_143 : Sum (candidate 4) 157953 576 40358 := join (a:=157953) (n:=192) (m:=384) (z:=17884) (w:=22474) s140_141 s141_143
private theorem s138_143 : Sum (candidate 4) 157569 960 70396 := join (a:=157569) (n:=384) (m:=576) (z:=30038) (w:=40358) s138_140 s140_143
private theorem s143_144 : Sum (candidate 4) 158529 192 (-2486) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 4) 158721 192 (-3321) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 4) 158913 192 1291 := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 4) 158721 384 (-2030) := join (a:=158721) (n:=192) (m:=192) (z:=(-3321)) (w:=1291) s144_145 s145_146
private theorem s143_146 : Sum (candidate 4) 158529 576 (-4516) := join (a:=158529) (n:=192) (m:=384) (z:=(-2486)) (w:=(-2030)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 4) 159105 192 5393 := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 4) 159297 192 4111 := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 4) 159489 192 (-4899) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 4) 159297 384 (-788) := join (a:=159297) (n:=192) (m:=192) (z:=4111) (w:=(-4899)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 4) 159105 576 4605 := join (a:=159105) (n:=192) (m:=384) (z:=5393) (w:=(-788)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 4) 158529 1152 89 := join (a:=158529) (n:=576) (m:=576) (z:=(-4516)) (w:=4605) s143_146 s146_149
private theorem s138_149 : Sum (candidate 4) 157569 2112 70485 := join (a:=157569) (n:=960) (m:=1152) (z:=70396) (w:=89) s138_143 s143_149
private theorem s128_149 : Sum (candidate 4) 155649 4032 371069 := join (a:=155649) (n:=1920) (m:=2112) (z:=300584) (w:=70485) s128_138 s138_149
private theorem s149_150 : Sum (candidate 4) 159681 192 858 := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 4) 159873 192 (-916) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 4) 159681 384 (-58) := join (a:=159681) (n:=192) (m:=192) (z:=858) (w:=(-916)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 4) 160065 192 (-10621) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 4) 160257 192 (-9069) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 4) 160449 192 (-12024) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 4) 160257 384 (-21093) := join (a:=160257) (n:=192) (m:=192) (z:=(-9069)) (w:=(-12024)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 4) 160065 576 (-31714) := join (a:=160065) (n:=192) (m:=384) (z:=(-10621)) (w:=(-21093)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 4) 159681 960 (-31772) := join (a:=159681) (n:=384) (m:=576) (z:=(-58)) (w:=(-31714)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 4) 160641 192 (-13106) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 4) 160833 192 (-16914) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 4) 161025 192 (-15637) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 4) 160833 384 (-32551) := join (a:=160833) (n:=192) (m:=192) (z:=(-16914)) (w:=(-15637)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 4) 160641 576 (-45657) := join (a:=160641) (n:=192) (m:=384) (z:=(-13106)) (w:=(-32551)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 4) 161217 192 (-21454) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 4) 161409 192 (-21532) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 4) 161601 192 (-24672) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 4) 161409 384 (-46204) := join (a:=161409) (n:=192) (m:=192) (z:=(-21532)) (w:=(-24672)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 4) 161217 576 (-67658) := join (a:=161217) (n:=192) (m:=384) (z:=(-21454)) (w:=(-46204)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 4) 160641 1152 (-113315) := join (a:=160641) (n:=576) (m:=576) (z:=(-45657)) (w:=(-67658)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 4) 159681 2112 (-145087) := join (a:=159681) (n:=960) (m:=1152) (z:=(-31772)) (w:=(-113315)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 4) 161793 192 (-23865) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 4) 161985 192 (-24749) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 4) 161793 384 (-48614) := join (a:=161793) (n:=192) (m:=192) (z:=(-23865)) (w:=(-24749)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 4) 162177 192 (-30336) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 4) 162369 192 (-32998) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 4) 162561 192 (-36795) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 4) 162369 384 (-69793) := join (a:=162369) (n:=192) (m:=192) (z:=(-32998)) (w:=(-36795)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 4) 162177 576 (-100129) := join (a:=162177) (n:=192) (m:=384) (z:=(-30336)) (w:=(-69793)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 4) 161793 960 (-148743) := join (a:=161793) (n:=384) (m:=576) (z:=(-48614)) (w:=(-100129)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 4) 162753 192 (-31440) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 4) 162945 192 (-31912) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 4) 163137 192 (-38698) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 4) 162945 384 (-70610) := join (a:=162945) (n:=192) (m:=192) (z:=(-31912)) (w:=(-38698)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 4) 162753 576 (-102050) := join (a:=162753) (n:=192) (m:=384) (z:=(-31440)) (w:=(-70610)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 4) 163329 192 (-43739) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 4) 163521 192 (-46344) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 4) 163713 128 (-33982) := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 4) 163521 320 (-80326) := join (a:=163521) (n:=192) (m:=128) (z:=(-46344)) (w:=(-33982)) s169_170 s170_171
private theorem s168_171 : Sum (candidate 4) 163329 512 (-124065) := join (a:=163329) (n:=192) (m:=320) (z:=(-43739)) (w:=(-80326)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 4) 162753 1088 (-226115) := join (a:=162753) (n:=576) (m:=512) (z:=(-102050)) (w:=(-124065)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 4) 161793 2048 (-374858) := join (a:=161793) (n:=960) (m:=1088) (z:=(-148743)) (w:=(-226115)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 4) 159681 4160 (-519945) := join (a:=159681) (n:=2112) (m:=2048) (z:=(-145087)) (w:=(-374858)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 4) 155649 8192 (-148876) := join (a:=155649) (n:=4032) (m:=4160) (z:=371069) (w:=(-519945)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 4) 147393 16448 1173402 := join (a:=147393) (n:=8256) (m:=8192) (z:=1322278) (w:=(-148876)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 4) 131073 32768 5612176 := join (a:=131073) (n:=16320) (m:=16448) (z:=4438774) (w:=1173402) s0_85 s85_171
public theorem bound : Sum (candidate 4) 131073 32768 5612176 := s0_171
end ButheNumeric.Rect.RectHead4Part04
