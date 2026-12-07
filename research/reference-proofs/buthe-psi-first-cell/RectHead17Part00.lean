module
public import RectOps
namespace ButheNumeric.Rect.RectHead17Part00
private theorem s0_1 : Sum (candidate 17) 1 192 17385 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 17) 193 192 (-39164) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 17) 1 384 (-21779) := join (a:=1) (n:=192) (m:=192) (z:=17385) (w:=(-39164)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 17) 385 192 (-75655) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 17) 577 192 158163 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 17) 769 192 (-55036) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 17) 577 384 103127 := join (a:=577) (n:=192) (m:=192) (z:=158163) (w:=(-55036)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 17) 385 576 27472 := join (a:=385) (n:=192) (m:=384) (z:=(-75655)) (w:=103127) s2_3 s3_5
private theorem s0_5 : Sum (candidate 17) 1 960 5693 := join (a:=1) (n:=384) (m:=576) (z:=(-21779)) (w:=27472) s0_2 s2_5
private theorem s5_6 : Sum (candidate 17) 961 192 42801 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 17) 1153 192 (-106020) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 17) 961 384 (-63219) := join (a:=961) (n:=192) (m:=192) (z:=42801) (w:=(-106020)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 17) 1345 192 (-33452) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 17) 1537 192 308680 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 17) 1729 192 (-269060) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 17) 1537 384 39620 := join (a:=1537) (n:=192) (m:=192) (z:=308680) (w:=(-269060)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 17) 1345 576 6168 := join (a:=1345) (n:=192) (m:=384) (z:=(-33452)) (w:=39620) s7_8 s8_10
private theorem s5_10 : Sum (candidate 17) 961 960 (-57051) := join (a:=961) (n:=384) (m:=576) (z:=(-63219)) (w:=6168) s5_7 s7_10
private theorem s0_10 : Sum (candidate 17) 1 1920 (-51358) := join (a:=1) (n:=960) (m:=960) (z:=5693) (w:=(-57051)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 17) 1921 192 (-98576) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 17) 2113 192 118830 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 17) 1921 384 20254 := join (a:=1921) (n:=192) (m:=192) (z:=(-98576)) (w:=118830) s10_11 s11_12
private theorem s12_13 : Sum (candidate 17) 2305 192 105118 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 17) 2497 192 44187 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 17) 2689 192 (-39975) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 17) 2497 384 4212 := join (a:=2497) (n:=192) (m:=192) (z:=44187) (w:=(-39975)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 17) 2305 576 109330 := join (a:=2305) (n:=192) (m:=384) (z:=105118) (w:=4212) s12_13 s13_15
private theorem s10_15 : Sum (candidate 17) 1921 960 129584 := join (a:=1921) (n:=384) (m:=576) (z:=20254) (w:=109330) s10_12 s12_15
private theorem s15_16 : Sum (candidate 17) 2881 192 (-130703) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 17) 3073 192 (-67996) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 17) 3265 192 (-64626) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 17) 3073 384 (-132622) := join (a:=3073) (n:=192) (m:=192) (z:=(-67996)) (w:=(-64626)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 17) 2881 576 (-263325) := join (a:=2881) (n:=192) (m:=384) (z:=(-130703)) (w:=(-132622)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 17) 3457 192 92147 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 17) 3649 192 126057 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 17) 3841 192 105193 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 17) 3649 384 231250 := join (a:=3649) (n:=192) (m:=192) (z:=126057) (w:=105193) s19_20 s20_21
private theorem s18_21 : Sum (candidate 17) 3457 576 323397 := join (a:=3457) (n:=192) (m:=384) (z:=92147) (w:=231250) s18_19 s19_21
private theorem s15_21 : Sum (candidate 17) 2881 1152 60072 := join (a:=2881) (n:=576) (m:=576) (z:=(-263325)) (w:=323397) s15_18 s18_21
private theorem s10_21 : Sum (candidate 17) 1921 2112 189656 := join (a:=1921) (n:=960) (m:=1152) (z:=129584) (w:=60072) s10_15 s15_21
private theorem s0_21 : Sum (candidate 17) 1 4032 138298 := join (a:=1) (n:=1920) (m:=2112) (z:=(-51358)) (w:=189656) s0_10 s10_21
private theorem s21_22 : Sum (candidate 17) 4033 192 84384 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 17) 4225 192 (-10966) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 17) 4033 384 73418 := join (a:=4033) (n:=192) (m:=192) (z:=84384) (w:=(-10966)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 17) 4417 192 (-166450) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 17) 4609 192 (-156374) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 17) 4801 192 (-101329) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 17) 4609 384 (-257703) := join (a:=4609) (n:=192) (m:=192) (z:=(-156374)) (w:=(-101329)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 17) 4417 576 (-424153) := join (a:=4417) (n:=192) (m:=384) (z:=(-166450)) (w:=(-257703)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 17) 4033 960 (-350735) := join (a:=4033) (n:=384) (m:=576) (z:=73418) (w:=(-424153)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 17) 4993 192 (-63208) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 17) 5185 192 1077 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 17) 4993 384 (-62131) := join (a:=4993) (n:=192) (m:=192) (z:=(-63208)) (w:=1077) s26_27 s27_28
private theorem s28_29 : Sum (candidate 17) 5377 192 93787 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 17) 5569 192 190075 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 17) 5761 192 177472 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 17) 5569 384 367547 := join (a:=5569) (n:=192) (m:=192) (z:=190075) (w:=177472) s29_30 s30_31
private theorem s28_31 : Sum (candidate 17) 5377 576 461334 := join (a:=5377) (n:=192) (m:=384) (z:=93787) (w:=367547) s28_29 s29_31
private theorem s26_31 : Sum (candidate 17) 4993 960 399203 := join (a:=4993) (n:=384) (m:=576) (z:=(-62131)) (w:=461334) s26_28 s28_31
private theorem s21_31 : Sum (candidate 17) 4033 1920 48468 := join (a:=4033) (n:=960) (m:=960) (z:=(-350735)) (w:=399203) s21_26 s26_31
private theorem s31_32 : Sum (candidate 17) 5953 192 66104 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 17) 6145 192 (-27410) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 17) 5953 384 38694 := join (a:=5953) (n:=192) (m:=192) (z:=66104) (w:=(-27410)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 17) 6337 192 (-63326) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 17) 6529 192 (-109383) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 17) 6721 192 (-53452) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 17) 6529 384 (-162835) := join (a:=6529) (n:=192) (m:=192) (z:=(-109383)) (w:=(-53452)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 17) 6337 576 (-226161) := join (a:=6337) (n:=192) (m:=384) (z:=(-63326)) (w:=(-162835)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 17) 5953 960 (-187467) := join (a:=5953) (n:=384) (m:=576) (z:=38694) (w:=(-226161)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 17) 6913 192 9233 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 17) 7105 192 12785 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 17) 7297 192 (-33774) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 17) 7105 384 (-20989) := join (a:=7105) (n:=192) (m:=192) (z:=12785) (w:=(-33774)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 17) 6913 576 (-11756) := join (a:=6913) (n:=192) (m:=384) (z:=9233) (w:=(-20989)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 17) 7489 192 (-23937) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 17) 7681 192 (-36328) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 17) 7873 192 (-104592) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 17) 7681 384 (-140920) := join (a:=7681) (n:=192) (m:=192) (z:=(-36328)) (w:=(-104592)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 17) 7489 576 (-164857) := join (a:=7489) (n:=192) (m:=384) (z:=(-23937)) (w:=(-140920)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 17) 6913 1152 (-176613) := join (a:=6913) (n:=576) (m:=576) (z:=(-11756)) (w:=(-164857)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 17) 5953 2112 (-364080) := join (a:=5953) (n:=960) (m:=1152) (z:=(-187467)) (w:=(-176613)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 17) 4033 4032 (-315612) := join (a:=4033) (n:=1920) (m:=2112) (z:=48468) (w:=(-364080)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 17) 1 8064 (-177314) := join (a:=1) (n:=4032) (m:=4032) (z:=138298) (w:=(-315612)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 17) 8065 192 (-126541) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 17) 8257 192 (-102126) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 17) 8065 384 (-228667) := join (a:=8065) (n:=192) (m:=192) (z:=(-126541)) (w:=(-102126)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 17) 8449 192 61183 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 17) 8641 192 91150 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 17) 8833 192 149473 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 17) 8641 384 240623 := join (a:=8641) (n:=192) (m:=192) (z:=91150) (w:=149473) s45_46 s46_47
private theorem s44_47 : Sum (candidate 17) 8449 576 301806 := join (a:=8449) (n:=192) (m:=384) (z:=61183) (w:=240623) s44_45 s45_47
private theorem s42_47 : Sum (candidate 17) 8065 960 73139 := join (a:=8065) (n:=384) (m:=576) (z:=(-228667)) (w:=301806) s42_44 s44_47
private theorem s47_48 : Sum (candidate 17) 9025 192 161674 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 17) 9217 192 58661 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 17) 9025 384 220335 := join (a:=9025) (n:=192) (m:=192) (z:=161674) (w:=58661) s47_48 s48_49
private theorem s49_50 : Sum (candidate 17) 9409 192 41024 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 17) 9601 192 38182 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 17) 9793 192 46192 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 17) 9601 384 84374 := join (a:=9601) (n:=192) (m:=192) (z:=38182) (w:=46192) s50_51 s51_52
private theorem s49_52 : Sum (candidate 17) 9409 576 125398 := join (a:=9409) (n:=192) (m:=384) (z:=41024) (w:=84374) s49_50 s50_52
private theorem s47_52 : Sum (candidate 17) 9025 960 345733 := join (a:=9025) (n:=384) (m:=576) (z:=220335) (w:=125398) s47_49 s49_52
private theorem s42_52 : Sum (candidate 17) 8065 1920 418872 := join (a:=8065) (n:=960) (m:=960) (z:=73139) (w:=345733) s42_47 s47_52
private theorem s52_53 : Sum (candidate 17) 9985 192 94365 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 17) 10177 192 66850 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 17) 9985 384 161215 := join (a:=9985) (n:=192) (m:=192) (z:=94365) (w:=66850) s52_53 s53_54
private theorem s54_55 : Sum (candidate 17) 10369 192 5441 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 17) 10561 192 (-76584) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 17) 10753 192 (-110805) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 17) 10561 384 (-187389) := join (a:=10561) (n:=192) (m:=192) (z:=(-76584)) (w:=(-110805)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 17) 10369 576 (-181948) := join (a:=10369) (n:=192) (m:=384) (z:=5441) (w:=(-187389)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 17) 9985 960 (-20733) := join (a:=9985) (n:=384) (m:=576) (z:=161215) (w:=(-181948)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 17) 10945 192 (-134271) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 17) 11137 192 (-114846) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 17) 11329 192 (-77388) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 17) 11137 384 (-192234) := join (a:=11137) (n:=192) (m:=192) (z:=(-114846)) (w:=(-77388)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 17) 10945 576 (-326505) := join (a:=10945) (n:=192) (m:=384) (z:=(-134271)) (w:=(-192234)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 17) 11521 192 (-115254) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 17) 11713 192 (-126671) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 17) 11905 192 (-73014) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 17) 11713 384 (-199685) := join (a:=11713) (n:=192) (m:=192) (z:=(-126671)) (w:=(-73014)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 17) 11521 576 (-314939) := join (a:=11521) (n:=192) (m:=384) (z:=(-115254)) (w:=(-199685)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 17) 10945 1152 (-641444) := join (a:=10945) (n:=576) (m:=576) (z:=(-326505)) (w:=(-314939)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 17) 9985 2112 (-662177) := join (a:=9985) (n:=960) (m:=1152) (z:=(-20733)) (w:=(-641444)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 17) 8065 4032 (-243305) := join (a:=8065) (n:=1920) (m:=2112) (z:=418872) (w:=(-662177)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 17) 12097 192 (-27118) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 17) 12289 192 (-14104) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 17) 12097 384 (-41222) := join (a:=12097) (n:=192) (m:=192) (z:=(-27118)) (w:=(-14104)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 17) 12481 192 16566 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 17) 12673 192 52995 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 17) 12865 192 74822 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 17) 12673 384 127817 := join (a:=12673) (n:=192) (m:=192) (z:=52995) (w:=74822) s66_67 s67_68
private theorem s65_68 : Sum (candidate 17) 12481 576 144383 := join (a:=12481) (n:=192) (m:=384) (z:=16566) (w:=127817) s65_66 s66_68
private theorem s63_68 : Sum (candidate 17) 12097 960 103161 := join (a:=12097) (n:=384) (m:=576) (z:=(-41222)) (w:=144383) s63_65 s65_68
private theorem s68_69 : Sum (candidate 17) 13057 192 46227 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 17) 13249 192 88666 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 17) 13441 192 102106 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 17) 13249 384 190772 := join (a:=13249) (n:=192) (m:=192) (z:=88666) (w:=102106) s69_70 s70_71
private theorem s68_71 : Sum (candidate 17) 13057 576 236999 := join (a:=13057) (n:=192) (m:=384) (z:=46227) (w:=190772) s68_69 s69_71
private theorem s71_72 : Sum (candidate 17) 13633 192 51835 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 17) 13825 192 51839 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 17) 14017 192 45774 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 17) 13825 384 97613 := join (a:=13825) (n:=192) (m:=192) (z:=51839) (w:=45774) s72_73 s73_74
private theorem s71_74 : Sum (candidate 17) 13633 576 149448 := join (a:=13633) (n:=192) (m:=384) (z:=51835) (w:=97613) s71_72 s72_74
private theorem s68_74 : Sum (candidate 17) 13057 1152 386447 := join (a:=13057) (n:=576) (m:=576) (z:=236999) (w:=149448) s68_71 s71_74
private theorem s63_74 : Sum (candidate 17) 12097 2112 489608 := join (a:=12097) (n:=960) (m:=1152) (z:=103161) (w:=386447) s63_68 s68_74
private theorem s74_75 : Sum (candidate 17) 14209 192 29696 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 17) 14401 192 31520 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 17) 14209 384 61216 := join (a:=14209) (n:=192) (m:=192) (z:=29696) (w:=31520) s74_75 s75_76
private theorem s76_77 : Sum (candidate 17) 14593 192 37421 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 17) 14785 192 6831 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 17) 14977 192 31379 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 17) 14785 384 38210 := join (a:=14785) (n:=192) (m:=192) (z:=6831) (w:=31379) s77_78 s78_79
private theorem s76_79 : Sum (candidate 17) 14593 576 75631 := join (a:=14593) (n:=192) (m:=384) (z:=37421) (w:=38210) s76_77 s77_79
private theorem s74_79 : Sum (candidate 17) 14209 960 136847 := join (a:=14209) (n:=384) (m:=576) (z:=61216) (w:=75631) s74_76 s76_79
private theorem s79_80 : Sum (candidate 17) 15169 192 28075 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 17) 15361 192 27261 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 17) 15553 192 (-3942) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 17) 15361 384 23319 := join (a:=15361) (n:=192) (m:=192) (z:=27261) (w:=(-3942)) s80_81 s81_82
private theorem s79_82 : Sum (candidate 17) 15169 576 51394 := join (a:=15169) (n:=192) (m:=384) (z:=28075) (w:=23319) s79_80 s80_82
private theorem s82_83 : Sum (candidate 17) 15745 192 (-8749) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 17) 15937 192 24846 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 17) 16129 192 6127 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 17) 15937 384 30973 := join (a:=15937) (n:=192) (m:=192) (z:=24846) (w:=6127) s83_84 s84_85
private theorem s82_85 : Sum (candidate 17) 15745 576 22224 := join (a:=15745) (n:=192) (m:=384) (z:=(-8749)) (w:=30973) s82_83 s83_85
private theorem s79_85 : Sum (candidate 17) 15169 1152 73618 := join (a:=15169) (n:=576) (m:=576) (z:=51394) (w:=22224) s79_82 s82_85
private theorem s74_85 : Sum (candidate 17) 14209 2112 210465 := join (a:=14209) (n:=960) (m:=1152) (z:=136847) (w:=73618) s74_79 s79_85
private theorem s63_85 : Sum (candidate 17) 12097 4224 700073 := join (a:=12097) (n:=2112) (m:=2112) (z:=489608) (w:=210465) s63_74 s74_85
private theorem s42_85 : Sum (candidate 17) 8065 8256 456768 := join (a:=8065) (n:=4032) (m:=4224) (z:=(-243305)) (w:=700073) s42_63 s63_85
private theorem s0_85 : Sum (candidate 17) 1 16320 279454 := join (a:=1) (n:=8064) (m:=8256) (z:=(-177314)) (w:=456768) s0_42 s42_85
private theorem s85_86 : Sum (candidate 17) 16321 192 36920 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 17) 16513 192 14894 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 17) 16321 384 51814 := join (a:=16321) (n:=192) (m:=192) (z:=36920) (w:=14894) s85_86 s86_87
private theorem s87_88 : Sum (candidate 17) 16705 192 (-28655) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 17) 16897 192 (-94802) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 17) 17089 192 (-70296) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 17) 16897 384 (-165098) := join (a:=16897) (n:=192) (m:=192) (z:=(-94802)) (w:=(-70296)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 17) 16705 576 (-193753) := join (a:=16705) (n:=192) (m:=384) (z:=(-28655)) (w:=(-165098)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 17) 16321 960 (-141939) := join (a:=16321) (n:=384) (m:=576) (z:=51814) (w:=(-193753)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 17) 17281 192 (-63844) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 17) 17473 192 (-59631) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 17) 17281 384 (-123475) := join (a:=17281) (n:=192) (m:=192) (z:=(-63844)) (w:=(-59631)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 17) 17665 192 (-97536) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 17) 17857 192 (-112363) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 17) 18049 192 (-120601) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 17) 17857 384 (-232964) := join (a:=17857) (n:=192) (m:=192) (z:=(-112363)) (w:=(-120601)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 17) 17665 576 (-330500) := join (a:=17665) (n:=192) (m:=384) (z:=(-97536)) (w:=(-232964)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 17) 17281 960 (-453975) := join (a:=17281) (n:=384) (m:=576) (z:=(-123475)) (w:=(-330500)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 17) 16321 1920 (-595914) := join (a:=16321) (n:=960) (m:=960) (z:=(-141939)) (w:=(-453975)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 17) 18241 192 (-95195) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 17) 18433 192 (-40497) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 17) 18241 384 (-135692) := join (a:=18241) (n:=192) (m:=192) (z:=(-95195)) (w:=(-40497)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 17) 18625 192 (-6732) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 17) 18817 192 25804 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 17) 19009 192 52383 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 17) 18817 384 78187 := join (a:=18817) (n:=192) (m:=192) (z:=25804) (w:=52383) s98_99 s99_100
private theorem s97_100 : Sum (candidate 17) 18625 576 71455 := join (a:=18625) (n:=192) (m:=384) (z:=(-6732)) (w:=78187) s97_98 s98_100
private theorem s95_100 : Sum (candidate 17) 18241 960 (-64237) := join (a:=18241) (n:=384) (m:=576) (z:=(-135692)) (w:=71455) s95_97 s97_100
private theorem s100_101 : Sum (candidate 17) 19201 192 67183 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 17) 19393 192 42287 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 17) 19585 192 19357 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 17) 19393 384 61644 := join (a:=19393) (n:=192) (m:=192) (z:=42287) (w:=19357) s101_102 s102_103
private theorem s100_103 : Sum (candidate 17) 19201 576 128827 := join (a:=19201) (n:=192) (m:=384) (z:=67183) (w:=61644) s100_101 s101_103
private theorem s103_104 : Sum (candidate 17) 19777 192 3713 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 17) 19969 192 2947 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 17) 20161 192 (-9175) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 17) 19969 384 (-6228) := join (a:=19969) (n:=192) (m:=192) (z:=2947) (w:=(-9175)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 17) 19777 576 (-2515) := join (a:=19777) (n:=192) (m:=384) (z:=3713) (w:=(-6228)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 17) 19201 1152 126312 := join (a:=19201) (n:=576) (m:=576) (z:=128827) (w:=(-2515)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 17) 18241 2112 62075 := join (a:=18241) (n:=960) (m:=1152) (z:=(-64237)) (w:=126312) s95_100 s100_106
private theorem s85_106 : Sum (candidate 17) 16321 4032 (-533839) := join (a:=16321) (n:=1920) (m:=2112) (z:=(-595914)) (w:=62075) s85_95 s95_106
private theorem s106_107 : Sum (candidate 17) 20353 192 (-28022) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 17) 20545 192 (-44470) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 17) 20353 384 (-72492) := join (a:=20353) (n:=192) (m:=192) (z:=(-28022)) (w:=(-44470)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 17) 20737 192 (-1142) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 17) 20929 192 37487 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 17) 21121 192 30624 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 17) 20929 384 68111 := join (a:=20929) (n:=192) (m:=192) (z:=37487) (w:=30624) s109_110 s110_111
private theorem s108_111 : Sum (candidate 17) 20737 576 66969 := join (a:=20737) (n:=192) (m:=384) (z:=(-1142)) (w:=68111) s108_109 s109_111
private theorem s106_111 : Sum (candidate 17) 20353 960 (-5523) := join (a:=20353) (n:=384) (m:=576) (z:=(-72492)) (w:=66969) s106_108 s108_111
private theorem s111_112 : Sum (candidate 17) 21313 192 18115 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 17) 21505 192 (-4586) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 17) 21697 192 12451 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 17) 21505 384 7865 := join (a:=21505) (n:=192) (m:=192) (z:=(-4586)) (w:=12451) s112_113 s113_114
private theorem s111_114 : Sum (candidate 17) 21313 576 25980 := join (a:=21313) (n:=192) (m:=384) (z:=18115) (w:=7865) s111_112 s112_114
private theorem s114_115 : Sum (candidate 17) 21889 192 14215 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 17) 22081 192 20517 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 17) 22273 192 38675 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 17) 22081 384 59192 := join (a:=22081) (n:=192) (m:=192) (z:=20517) (w:=38675) s115_116 s116_117
private theorem s114_117 : Sum (candidate 17) 21889 576 73407 := join (a:=21889) (n:=192) (m:=384) (z:=14215) (w:=59192) s114_115 s115_117
private theorem s111_117 : Sum (candidate 17) 21313 1152 99387 := join (a:=21313) (n:=576) (m:=576) (z:=25980) (w:=73407) s111_114 s114_117
private theorem s106_117 : Sum (candidate 17) 20353 2112 93864 := join (a:=20353) (n:=960) (m:=1152) (z:=(-5523)) (w:=99387) s106_111 s111_117
private theorem s117_118 : Sum (candidate 17) 22465 192 35900 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 17) 22657 192 41354 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 17) 22465 384 77254 := join (a:=22465) (n:=192) (m:=192) (z:=35900) (w:=41354) s117_118 s118_119
private theorem s119_120 : Sum (candidate 17) 22849 192 57602 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 17) 23041 192 78528 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 17) 23233 192 63361 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 17) 23041 384 141889 := join (a:=23041) (n:=192) (m:=192) (z:=78528) (w:=63361) s120_121 s121_122
private theorem s119_122 : Sum (candidate 17) 22849 576 199491 := join (a:=22849) (n:=192) (m:=384) (z:=57602) (w:=141889) s119_120 s120_122
private theorem s117_122 : Sum (candidate 17) 22465 960 276745 := join (a:=22465) (n:=384) (m:=576) (z:=77254) (w:=199491) s117_119 s119_122
private theorem s122_123 : Sum (candidate 17) 23425 192 63965 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 17) 23617 192 62468 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 17) 23809 192 61934 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 17) 23617 384 124402 := join (a:=23617) (n:=192) (m:=192) (z:=62468) (w:=61934) s123_124 s124_125
private theorem s122_125 : Sum (candidate 17) 23425 576 188367 := join (a:=23425) (n:=192) (m:=384) (z:=63965) (w:=124402) s122_123 s123_125
private theorem s125_126 : Sum (candidate 17) 24001 192 66951 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 17) 24193 192 52966 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 17) 24385 192 59485 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 17) 24193 384 112451 := join (a:=24193) (n:=192) (m:=192) (z:=52966) (w:=59485) s126_127 s127_128
private theorem s125_128 : Sum (candidate 17) 24001 576 179402 := join (a:=24001) (n:=192) (m:=384) (z:=66951) (w:=112451) s125_126 s126_128
private theorem s122_128 : Sum (candidate 17) 23425 1152 367769 := join (a:=23425) (n:=576) (m:=576) (z:=188367) (w:=179402) s122_125 s125_128
private theorem s117_128 : Sum (candidate 17) 22465 2112 644514 := join (a:=22465) (n:=960) (m:=1152) (z:=276745) (w:=367769) s117_122 s122_128
private theorem s106_128 : Sum (candidate 17) 20353 4224 738378 := join (a:=20353) (n:=2112) (m:=2112) (z:=93864) (w:=644514) s106_117 s117_128
private theorem s85_128 : Sum (candidate 17) 16321 8256 204539 := join (a:=16321) (n:=4032) (m:=4224) (z:=(-533839)) (w:=738378) s85_106 s106_128
private theorem s128_129 : Sum (candidate 17) 24577 192 59550 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 17) 24769 192 43802 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 17) 24577 384 103352 := join (a:=24577) (n:=192) (m:=192) (z:=59550) (w:=43802) s128_129 s129_130
private theorem s130_131 : Sum (candidate 17) 24961 192 22719 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 17) 25153 192 2178 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 17) 25345 192 (-35759) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 17) 25153 384 (-33581) := join (a:=25153) (n:=192) (m:=192) (z:=2178) (w:=(-35759)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 17) 24961 576 (-10862) := join (a:=24961) (n:=192) (m:=384) (z:=22719) (w:=(-33581)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 17) 24577 960 92490 := join (a:=24577) (n:=384) (m:=576) (z:=103352) (w:=(-10862)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 17) 25537 192 (-39222) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 17) 25729 192 (-45186) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 17) 25537 384 (-84408) := join (a:=25537) (n:=192) (m:=192) (z:=(-39222)) (w:=(-45186)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 17) 25921 192 (-33688) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 17) 26113 192 (-38675) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 17) 26305 192 (-12502) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 17) 26113 384 (-51177) := join (a:=26113) (n:=192) (m:=192) (z:=(-38675)) (w:=(-12502)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 17) 25921 576 (-84865) := join (a:=25921) (n:=192) (m:=384) (z:=(-33688)) (w:=(-51177)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 17) 25537 960 (-169273) := join (a:=25537) (n:=384) (m:=576) (z:=(-84408)) (w:=(-84865)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 17) 24577 1920 (-76783) := join (a:=24577) (n:=960) (m:=960) (z:=92490) (w:=(-169273)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 17) 26497 192 (-37596) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 17) 26689 192 (-53135) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 17) 26497 384 (-90731) := join (a:=26497) (n:=192) (m:=192) (z:=(-37596)) (w:=(-53135)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 17) 26881 192 (-60866) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 17) 27073 192 (-76700) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 17) 27265 192 (-79594) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 17) 27073 384 (-156294) := join (a:=27073) (n:=192) (m:=192) (z:=(-76700)) (w:=(-79594)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 17) 26881 576 (-217160) := join (a:=26881) (n:=192) (m:=384) (z:=(-60866)) (w:=(-156294)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 17) 26497 960 (-307891) := join (a:=26497) (n:=384) (m:=576) (z:=(-90731)) (w:=(-217160)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 17) 27457 192 (-78544) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 17) 27649 192 (-78822) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 17) 27841 192 (-82804) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 17) 27649 384 (-161626) := join (a:=27649) (n:=192) (m:=192) (z:=(-78822)) (w:=(-82804)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 17) 27457 576 (-240170) := join (a:=27457) (n:=192) (m:=384) (z:=(-78544)) (w:=(-161626)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 17) 28033 192 (-66541) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 17) 28225 192 (-60913) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 17) 28417 192 (-55043) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 17) 28225 384 (-115956) := join (a:=28225) (n:=192) (m:=192) (z:=(-60913)) (w:=(-55043)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 17) 28033 576 (-182497) := join (a:=28033) (n:=192) (m:=384) (z:=(-66541)) (w:=(-115956)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 17) 27457 1152 (-422667) := join (a:=27457) (n:=576) (m:=576) (z:=(-240170)) (w:=(-182497)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 17) 26497 2112 (-730558) := join (a:=26497) (n:=960) (m:=1152) (z:=(-307891)) (w:=(-422667)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 17) 24577 4032 (-807341) := join (a:=24577) (n:=1920) (m:=2112) (z:=(-76783)) (w:=(-730558)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 17) 28609 192 (-54152) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 17) 28801 192 (-70666) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 17) 28609 384 (-124818) := join (a:=28609) (n:=192) (m:=192) (z:=(-54152)) (w:=(-70666)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 17) 28993 192 (-63810) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 17) 29185 192 (-58807) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 17) 29377 192 (-46793) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 17) 29185 384 (-105600) := join (a:=29185) (n:=192) (m:=192) (z:=(-58807)) (w:=(-46793)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 17) 28993 576 (-169410) := join (a:=28993) (n:=192) (m:=384) (z:=(-63810)) (w:=(-105600)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 17) 28609 960 (-294228) := join (a:=28609) (n:=384) (m:=576) (z:=(-124818)) (w:=(-169410)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 17) 29569 192 (-44019) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 17) 29761 192 (-45356) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 17) 29953 192 (-53129) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 17) 29761 384 (-98485) := join (a:=29761) (n:=192) (m:=192) (z:=(-45356)) (w:=(-53129)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 17) 29569 576 (-142504) := join (a:=29569) (n:=192) (m:=384) (z:=(-44019)) (w:=(-98485)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 17) 30145 192 (-41151) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 17) 30337 192 (-43439) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 17) 30529 192 (-28642) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 17) 30337 384 (-72081) := join (a:=30337) (n:=192) (m:=192) (z:=(-43439)) (w:=(-28642)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 17) 30145 576 (-113232) := join (a:=30145) (n:=192) (m:=384) (z:=(-41151)) (w:=(-72081)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 17) 29569 1152 (-255736) := join (a:=29569) (n:=576) (m:=576) (z:=(-142504)) (w:=(-113232)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 17) 28609 2112 (-549964) := join (a:=28609) (n:=960) (m:=1152) (z:=(-294228)) (w:=(-255736)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 17) 30721 192 1476 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 17) 30913 192 5881 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 17) 30721 384 7357 := join (a:=30721) (n:=192) (m:=192) (z:=1476) (w:=5881) s160_161 s161_162
private theorem s162_163 : Sum (candidate 17) 31105 192 17423 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 17) 31297 192 27206 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 17) 31489 192 34388 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 17) 31297 384 61594 := join (a:=31297) (n:=192) (m:=192) (z:=27206) (w:=34388) s163_164 s164_165
private theorem s162_165 : Sum (candidate 17) 31105 576 79017 := join (a:=31105) (n:=192) (m:=384) (z:=17423) (w:=61594) s162_163 s163_165
private theorem s160_165 : Sum (candidate 17) 30721 960 86374 := join (a:=30721) (n:=384) (m:=576) (z:=7357) (w:=79017) s160_162 s162_165
private theorem s165_166 : Sum (candidate 17) 31681 192 64354 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 17) 31873 192 61412 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 17) 32065 192 56951 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 17) 31873 384 118363 := join (a:=31873) (n:=192) (m:=192) (z:=61412) (w:=56951) s166_167 s167_168
private theorem s165_168 : Sum (candidate 17) 31681 576 182717 := join (a:=31681) (n:=192) (m:=384) (z:=64354) (w:=118363) s165_166 s166_168
private theorem s168_169 : Sum (candidate 17) 32257 192 73171 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 17) 32449 192 74834 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 17) 32641 128 59754 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 17) 32449 320 134588 := join (a:=32449) (n:=192) (m:=128) (z:=74834) (w:=59754) s169_170 s170_171
private theorem s168_171 : Sum (candidate 17) 32257 512 207759 := join (a:=32257) (n:=192) (m:=320) (z:=73171) (w:=134588) s168_169 s169_171
private theorem s165_171 : Sum (candidate 17) 31681 1088 390476 := join (a:=31681) (n:=576) (m:=512) (z:=182717) (w:=207759) s165_168 s168_171
private theorem s160_171 : Sum (candidate 17) 30721 2048 476850 := join (a:=30721) (n:=960) (m:=1088) (z:=86374) (w:=390476) s160_165 s165_171
private theorem s149_171 : Sum (candidate 17) 28609 4160 (-73114) := join (a:=28609) (n:=2112) (m:=2048) (z:=(-549964)) (w:=476850) s149_160 s160_171
private theorem s128_171 : Sum (candidate 17) 24577 8192 (-880455) := join (a:=24577) (n:=4032) (m:=4160) (z:=(-807341)) (w:=(-73114)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 17) 16321 16448 (-675916) := join (a:=16321) (n:=8256) (m:=8192) (z:=204539) (w:=(-880455)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 17) 1 32768 (-396462) := join (a:=1) (n:=16320) (m:=16448) (z:=279454) (w:=(-675916)) s0_85 s85_171
public theorem bound : Sum (candidate 17) 1 32768 (-396462) := s0_171
end ButheNumeric.Rect.RectHead17Part00
