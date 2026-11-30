module
public import RectOps
namespace ButheNumeric.Rect.RectHead23Part00
private theorem s0_1 : Sum (candidate 23) 1 192 (-11385) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 23) 193 192 23989 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 23) 1 384 12604 := join (a:=1) (n:=192) (m:=192) (z:=(-11385)) (w:=23989) s0_1 s1_2
private theorem s2_3 : Sum (candidate 23) 385 192 10366 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 23) 577 192 16337 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 23) 769 192 (-90379) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 23) 577 384 (-74042) := join (a:=577) (n:=192) (m:=192) (z:=16337) (w:=(-90379)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 23) 385 576 (-63676) := join (a:=385) (n:=192) (m:=384) (z:=10366) (w:=(-74042)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 23) 1 960 (-51072) := join (a:=1) (n:=384) (m:=576) (z:=12604) (w:=(-63676)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 23) 961 192 11289 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 23) 1153 192 112375 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 23) 961 384 123664 := join (a:=961) (n:=192) (m:=192) (z:=11289) (w:=112375) s5_6 s6_7
private theorem s7_8 : Sum (candidate 23) 1345 192 (-183216) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 23) 1537 192 109564 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 23) 1729 192 70194 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 23) 1537 384 179758 := join (a:=1537) (n:=192) (m:=192) (z:=109564) (w:=70194) s8_9 s9_10
private theorem s7_10 : Sum (candidate 23) 1345 576 (-3458) := join (a:=1345) (n:=192) (m:=384) (z:=(-183216)) (w:=179758) s7_8 s8_10
private theorem s5_10 : Sum (candidate 23) 961 960 120206 := join (a:=961) (n:=384) (m:=576) (z:=123664) (w:=(-3458)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 23) 1 1920 69134 := join (a:=1) (n:=960) (m:=960) (z:=(-51072)) (w:=120206) s0_5 s5_10
private theorem s10_11 : Sum (candidate 23) 1921 192 (-1884) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 23) 2113 192 (-118466) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 23) 1921 384 (-120350) := join (a:=1921) (n:=192) (m:=192) (z:=(-1884)) (w:=(-118466)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 23) 2305 192 (-80426) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 23) 2497 192 54568 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 23) 2689 192 124804 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 23) 2497 384 179372 := join (a:=2497) (n:=192) (m:=192) (z:=54568) (w:=124804) s13_14 s14_15
private theorem s12_15 : Sum (candidate 23) 2305 576 98946 := join (a:=2305) (n:=192) (m:=384) (z:=(-80426)) (w:=179372) s12_13 s13_15
private theorem s10_15 : Sum (candidate 23) 1921 960 (-21404) := join (a:=1921) (n:=384) (m:=576) (z:=(-120350)) (w:=98946) s10_12 s12_15
private theorem s15_16 : Sum (candidate 23) 2881 192 99282 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 23) 3073 192 8519 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 23) 3265 192 (-162322) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 23) 3073 384 (-153803) := join (a:=3073) (n:=192) (m:=192) (z:=8519) (w:=(-162322)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 23) 2881 576 (-54521) := join (a:=2881) (n:=192) (m:=384) (z:=99282) (w:=(-153803)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 23) 3457 192 (-133354) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 23) 3649 192 (-65672) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 23) 3841 192 28301 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 23) 3649 384 (-37371) := join (a:=3649) (n:=192) (m:=192) (z:=(-65672)) (w:=28301) s19_20 s20_21
private theorem s18_21 : Sum (candidate 23) 3457 576 (-170725) := join (a:=3457) (n:=192) (m:=384) (z:=(-133354)) (w:=(-37371)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 23) 2881 1152 (-225246) := join (a:=2881) (n:=576) (m:=576) (z:=(-54521)) (w:=(-170725)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 23) 1921 2112 (-246650) := join (a:=1921) (n:=960) (m:=1152) (z:=(-21404)) (w:=(-225246)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 23) 1 4032 (-177516) := join (a:=1) (n:=1920) (m:=2112) (z:=69134) (w:=(-246650)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 23) 4033 192 148757 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 23) 4225 192 178492 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 23) 4033 384 327249 := join (a:=4033) (n:=192) (m:=192) (z:=148757) (w:=178492) s21_22 s22_23
private theorem s23_24 : Sum (candidate 23) 4417 192 38507 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 23) 4609 192 (-62153) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 23) 4801 192 (-105272) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 23) 4609 384 (-167425) := join (a:=4609) (n:=192) (m:=192) (z:=(-62153)) (w:=(-105272)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 23) 4417 576 (-128918) := join (a:=4417) (n:=192) (m:=384) (z:=38507) (w:=(-167425)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 23) 4033 960 198331 := join (a:=4033) (n:=384) (m:=576) (z:=327249) (w:=(-128918)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 23) 4993 192 (-12296) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 23) 5185 192 9280 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 23) 4993 384 (-3016) := join (a:=4993) (n:=192) (m:=192) (z:=(-12296)) (w:=9280) s26_27 s27_28
private theorem s28_29 : Sum (candidate 23) 5377 192 (-28199) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 23) 5569 192 (-35887) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 23) 5761 192 (-78908) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 23) 5569 384 (-114795) := join (a:=5569) (n:=192) (m:=192) (z:=(-35887)) (w:=(-78908)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 23) 5377 576 (-142994) := join (a:=5377) (n:=192) (m:=384) (z:=(-28199)) (w:=(-114795)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 23) 4993 960 (-146010) := join (a:=4993) (n:=384) (m:=576) (z:=(-3016)) (w:=(-142994)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 23) 4033 1920 52321 := join (a:=4033) (n:=960) (m:=960) (z:=198331) (w:=(-146010)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 23) 5953 192 (-137254) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 23) 6145 192 (-17945) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 23) 5953 384 (-155199) := join (a:=5953) (n:=192) (m:=192) (z:=(-137254)) (w:=(-17945)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 23) 6337 192 93323 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 23) 6529 192 157779 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 23) 6721 192 101259 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 23) 6529 384 259038 := join (a:=6529) (n:=192) (m:=192) (z:=157779) (w:=101259) s34_35 s35_36
private theorem s33_36 : Sum (candidate 23) 6337 576 352361 := join (a:=6337) (n:=192) (m:=384) (z:=93323) (w:=259038) s33_34 s34_36
private theorem s31_36 : Sum (candidate 23) 5953 960 197162 := join (a:=5953) (n:=384) (m:=576) (z:=(-155199)) (w:=352361) s31_33 s33_36
private theorem s36_37 : Sum (candidate 23) 6913 192 45279 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 23) 7105 192 41184 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 23) 7297 192 73514 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 23) 7105 384 114698 := join (a:=7105) (n:=192) (m:=192) (z:=41184) (w:=73514) s37_38 s38_39
private theorem s36_39 : Sum (candidate 23) 6913 576 159977 := join (a:=6913) (n:=192) (m:=384) (z:=45279) (w:=114698) s36_37 s37_39
private theorem s39_40 : Sum (candidate 23) 7489 192 70258 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 23) 7681 192 (-21318) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 23) 7873 192 (-98982) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 23) 7681 384 (-120300) := join (a:=7681) (n:=192) (m:=192) (z:=(-21318)) (w:=(-98982)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 23) 7489 576 (-50042) := join (a:=7489) (n:=192) (m:=384) (z:=70258) (w:=(-120300)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 23) 6913 1152 109935 := join (a:=6913) (n:=576) (m:=576) (z:=159977) (w:=(-50042)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 23) 5953 2112 307097 := join (a:=5953) (n:=960) (m:=1152) (z:=197162) (w:=109935) s31_36 s36_42
private theorem s21_42 : Sum (candidate 23) 4033 4032 359418 := join (a:=4033) (n:=1920) (m:=2112) (z:=52321) (w:=307097) s21_31 s31_42
private theorem s0_42 : Sum (candidate 23) 1 8064 181902 := join (a:=1) (n:=4032) (m:=4032) (z:=(-177516)) (w:=359418) s0_21 s21_42
private theorem s42_43 : Sum (candidate 23) 8065 192 (-134755) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 23) 8257 192 (-96266) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 23) 8065 384 (-231021) := join (a:=8065) (n:=192) (m:=192) (z:=(-134755)) (w:=(-96266)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 23) 8449 192 (-103360) := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 23) 8641 192 (-121850) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 23) 8833 192 (-51541) := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 23) 8641 384 (-173391) := join (a:=8641) (n:=192) (m:=192) (z:=(-121850)) (w:=(-51541)) s45_46 s46_47
private theorem s44_47 : Sum (candidate 23) 8449 576 (-276751) := join (a:=8449) (n:=192) (m:=384) (z:=(-103360)) (w:=(-173391)) s44_45 s45_47
private theorem s42_47 : Sum (candidate 23) 8065 960 (-507772) := join (a:=8065) (n:=384) (m:=576) (z:=(-231021)) (w:=(-276751)) s42_44 s44_47
private theorem s47_48 : Sum (candidate 23) 9025 192 (-14753) := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 23) 9217 192 21467 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 23) 9025 384 6714 := join (a:=9025) (n:=192) (m:=192) (z:=(-14753)) (w:=21467) s47_48 s48_49
private theorem s49_50 : Sum (candidate 23) 9409 192 71660 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 23) 9601 192 47348 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 23) 9793 192 93161 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 23) 9601 384 140509 := join (a:=9601) (n:=192) (m:=192) (z:=47348) (w:=93161) s50_51 s51_52
private theorem s49_52 : Sum (candidate 23) 9409 576 212169 := join (a:=9409) (n:=192) (m:=384) (z:=71660) (w:=140509) s49_50 s50_52
private theorem s47_52 : Sum (candidate 23) 9025 960 218883 := join (a:=9025) (n:=384) (m:=576) (z:=6714) (w:=212169) s47_49 s49_52
private theorem s42_52 : Sum (candidate 23) 8065 1920 (-288889) := join (a:=8065) (n:=960) (m:=960) (z:=(-507772)) (w:=218883) s42_47 s47_52
private theorem s52_53 : Sum (candidate 23) 9985 192 79444 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 23) 10177 192 46936 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 23) 9985 384 126380 := join (a:=9985) (n:=192) (m:=192) (z:=79444) (w:=46936) s52_53 s53_54
private theorem s54_55 : Sum (candidate 23) 10369 192 46999 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 23) 10561 192 22274 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 23) 10753 192 37145 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 23) 10561 384 59419 := join (a:=10561) (n:=192) (m:=192) (z:=22274) (w:=37145) s55_56 s56_57
private theorem s54_57 : Sum (candidate 23) 10369 576 106418 := join (a:=10369) (n:=192) (m:=384) (z:=46999) (w:=59419) s54_55 s55_57
private theorem s52_57 : Sum (candidate 23) 9985 960 232798 := join (a:=9985) (n:=384) (m:=576) (z:=126380) (w:=106418) s52_54 s54_57
private theorem s57_58 : Sum (candidate 23) 10945 192 15707 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 23) 11137 192 28849 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 23) 11329 192 26304 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 23) 11137 384 55153 := join (a:=11137) (n:=192) (m:=192) (z:=28849) (w:=26304) s58_59 s59_60
private theorem s57_60 : Sum (candidate 23) 10945 576 70860 := join (a:=10945) (n:=192) (m:=384) (z:=15707) (w:=55153) s57_58 s58_60
private theorem s60_61 : Sum (candidate 23) 11521 192 (-12716) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 23) 11713 192 16154 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 23) 11905 192 12404 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 23) 11713 384 28558 := join (a:=11713) (n:=192) (m:=192) (z:=16154) (w:=12404) s61_62 s62_63
private theorem s60_63 : Sum (candidate 23) 11521 576 15842 := join (a:=11521) (n:=192) (m:=384) (z:=(-12716)) (w:=28558) s60_61 s61_63
private theorem s57_63 : Sum (candidate 23) 10945 1152 86702 := join (a:=10945) (n:=576) (m:=576) (z:=70860) (w:=15842) s57_60 s60_63
private theorem s52_63 : Sum (candidate 23) 9985 2112 319500 := join (a:=9985) (n:=960) (m:=1152) (z:=232798) (w:=86702) s52_57 s57_63
private theorem s42_63 : Sum (candidate 23) 8065 4032 30611 := join (a:=8065) (n:=1920) (m:=2112) (z:=(-288889)) (w:=319500) s42_52 s52_63
private theorem s63_64 : Sum (candidate 23) 12097 192 35635 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 23) 12289 192 (-21698) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 23) 12097 384 13937 := join (a:=12097) (n:=192) (m:=192) (z:=35635) (w:=(-21698)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 23) 12481 192 (-91029) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 23) 12673 192 (-65705) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 23) 12865 192 (-59274) := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 23) 12673 384 (-124979) := join (a:=12673) (n:=192) (m:=192) (z:=(-65705)) (w:=(-59274)) s66_67 s67_68
private theorem s65_68 : Sum (candidate 23) 12481 576 (-216008) := join (a:=12481) (n:=192) (m:=384) (z:=(-91029)) (w:=(-124979)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 23) 12097 960 (-202071) := join (a:=12097) (n:=384) (m:=576) (z:=13937) (w:=(-216008)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 23) 13057 192 (-101501) := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 23) 13249 192 (-117205) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 23) 13441 192 (-98352) := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 23) 13249 384 (-215557) := join (a:=13249) (n:=192) (m:=192) (z:=(-117205)) (w:=(-98352)) s69_70 s70_71
private theorem s68_71 : Sum (candidate 23) 13057 576 (-317058) := join (a:=13057) (n:=192) (m:=384) (z:=(-101501)) (w:=(-215557)) s68_69 s69_71
private theorem s71_72 : Sum (candidate 23) 13633 192 (-31659) := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 23) 13825 192 11960 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 23) 14017 192 51665 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 23) 13825 384 63625 := join (a:=13825) (n:=192) (m:=192) (z:=11960) (w:=51665) s72_73 s73_74
private theorem s71_74 : Sum (candidate 23) 13633 576 31966 := join (a:=13633) (n:=192) (m:=384) (z:=(-31659)) (w:=63625) s71_72 s72_74
private theorem s68_74 : Sum (candidate 23) 13057 1152 (-285092) := join (a:=13057) (n:=576) (m:=576) (z:=(-317058)) (w:=31966) s68_71 s71_74
private theorem s63_74 : Sum (candidate 23) 12097 2112 (-487163) := join (a:=12097) (n:=960) (m:=1152) (z:=(-202071)) (w:=(-285092)) s63_68 s68_74
private theorem s74_75 : Sum (candidate 23) 14209 192 61570 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 23) 14401 192 25492 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 23) 14209 384 87062 := join (a:=14209) (n:=192) (m:=192) (z:=61570) (w:=25492) s74_75 s75_76
private theorem s76_77 : Sum (candidate 23) 14593 192 4214 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 23) 14785 192 (-129) := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 23) 14977 192 (-22650) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 23) 14785 384 (-22779) := join (a:=14785) (n:=192) (m:=192) (z:=(-129)) (w:=(-22650)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 23) 14593 576 (-18565) := join (a:=14593) (n:=192) (m:=384) (z:=4214) (w:=(-22779)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 23) 14209 960 68497 := join (a:=14209) (n:=384) (m:=576) (z:=87062) (w:=(-18565)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 23) 15169 192 (-38662) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 23) 15361 192 22198 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 23) 15553 192 29293 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 23) 15361 384 51491 := join (a:=15361) (n:=192) (m:=192) (z:=22198) (w:=29293) s80_81 s81_82
private theorem s79_82 : Sum (candidate 23) 15169 576 12829 := join (a:=15169) (n:=192) (m:=384) (z:=(-38662)) (w:=51491) s79_80 s80_82
private theorem s82_83 : Sum (candidate 23) 15745 192 16141 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 23) 15937 192 (-2438) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 23) 16129 192 17165 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 23) 15937 384 14727 := join (a:=15937) (n:=192) (m:=192) (z:=(-2438)) (w:=17165) s83_84 s84_85
private theorem s82_85 : Sum (candidate 23) 15745 576 30868 := join (a:=15745) (n:=192) (m:=384) (z:=16141) (w:=14727) s82_83 s83_85
private theorem s79_85 : Sum (candidate 23) 15169 1152 43697 := join (a:=15169) (n:=576) (m:=576) (z:=12829) (w:=30868) s79_82 s82_85
private theorem s74_85 : Sum (candidate 23) 14209 2112 112194 := join (a:=14209) (n:=960) (m:=1152) (z:=68497) (w:=43697) s74_79 s79_85
private theorem s63_85 : Sum (candidate 23) 12097 4224 (-374969) := join (a:=12097) (n:=2112) (m:=2112) (z:=(-487163)) (w:=112194) s63_74 s74_85
private theorem s42_85 : Sum (candidate 23) 8065 8256 (-344358) := join (a:=8065) (n:=4032) (m:=4224) (z:=30611) (w:=(-374969)) s42_63 s63_85
private theorem s0_85 : Sum (candidate 23) 1 16320 (-162456) := join (a:=1) (n:=8064) (m:=8256) (z:=181902) (w:=(-344358)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 23) 16321 192 25839 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 23) 16513 192 36997 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 23) 16321 384 62836 := join (a:=16321) (n:=192) (m:=192) (z:=25839) (w:=36997) s85_86 s86_87
private theorem s87_88 : Sum (candidate 23) 16705 192 40209 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 23) 16897 192 63033 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 23) 17089 192 71954 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 23) 16897 384 134987 := join (a:=16897) (n:=192) (m:=192) (z:=63033) (w:=71954) s88_89 s89_90
private theorem s87_90 : Sum (candidate 23) 16705 576 175196 := join (a:=16705) (n:=192) (m:=384) (z:=40209) (w:=134987) s87_88 s88_90
private theorem s85_90 : Sum (candidate 23) 16321 960 238032 := join (a:=16321) (n:=384) (m:=576) (z:=62836) (w:=175196) s85_87 s87_90
private theorem s90_91 : Sum (candidate 23) 17281 192 62164 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 23) 17473 192 62210 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 23) 17281 384 124374 := join (a:=17281) (n:=192) (m:=192) (z:=62164) (w:=62210) s90_91 s91_92
private theorem s92_93 : Sum (candidate 23) 17665 192 66727 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 23) 17857 192 55242 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 23) 18049 192 59460 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 23) 17857 384 114702 := join (a:=17857) (n:=192) (m:=192) (z:=55242) (w:=59460) s93_94 s94_95
private theorem s92_95 : Sum (candidate 23) 17665 576 181429 := join (a:=17665) (n:=192) (m:=384) (z:=66727) (w:=114702) s92_93 s93_95
private theorem s90_95 : Sum (candidate 23) 17281 960 305803 := join (a:=17281) (n:=384) (m:=576) (z:=124374) (w:=181429) s90_92 s92_95
private theorem s85_95 : Sum (candidate 23) 16321 1920 543835 := join (a:=16321) (n:=960) (m:=960) (z:=238032) (w:=305803) s85_90 s90_95
private theorem s95_96 : Sum (candidate 23) 18241 192 49362 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 23) 18433 192 21950 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 23) 18241 384 71312 := join (a:=18241) (n:=192) (m:=192) (z:=49362) (w:=21950) s95_96 s96_97
private theorem s97_98 : Sum (candidate 23) 18625 192 (-13772) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 23) 18817 192 (-40473) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 23) 19009 192 (-42411) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 23) 18817 384 (-82884) := join (a:=18817) (n:=192) (m:=192) (z:=(-40473)) (w:=(-42411)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 23) 18625 576 (-96656) := join (a:=18625) (n:=192) (m:=384) (z:=(-13772)) (w:=(-82884)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 23) 18241 960 (-25344) := join (a:=18241) (n:=384) (m:=576) (z:=71312) (w:=(-96656)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 23) 19201 192 (-36864) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 23) 19393 192 (-18304) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 23) 19585 192 (-40310) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 23) 19393 384 (-58614) := join (a:=19393) (n:=192) (m:=192) (z:=(-18304)) (w:=(-40310)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 23) 19201 576 (-95478) := join (a:=19201) (n:=192) (m:=384) (z:=(-36864)) (w:=(-58614)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 23) 19777 192 (-58161) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 23) 19969 192 (-74126) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 23) 20161 192 (-76947) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 23) 19969 384 (-151073) := join (a:=19969) (n:=192) (m:=192) (z:=(-74126)) (w:=(-76947)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 23) 19777 576 (-209234) := join (a:=19777) (n:=192) (m:=384) (z:=(-58161)) (w:=(-151073)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 23) 19201 1152 (-304712) := join (a:=19201) (n:=576) (m:=576) (z:=(-95478)) (w:=(-209234)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 23) 18241 2112 (-330056) := join (a:=18241) (n:=960) (m:=1152) (z:=(-25344)) (w:=(-304712)) s95_100 s100_106
private theorem s85_106 : Sum (candidate 23) 16321 4032 213779 := join (a:=16321) (n:=1920) (m:=2112) (z:=543835) (w:=(-330056)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 23) 20353 192 (-80417) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 23) 20545 192 (-81039) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 23) 20353 384 (-161456) := join (a:=20353) (n:=192) (m:=192) (z:=(-80417)) (w:=(-81039)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 23) 20737 192 (-64656) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 23) 20929 192 (-57051) := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 23) 21121 192 (-54916) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 23) 20929 384 (-111967) := join (a:=20929) (n:=192) (m:=192) (z:=(-57051)) (w:=(-54916)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 23) 20737 576 (-176623) := join (a:=20737) (n:=192) (m:=384) (z:=(-64656)) (w:=(-111967)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 23) 20353 960 (-338079) := join (a:=20353) (n:=384) (m:=576) (z:=(-161456)) (w:=(-176623)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 23) 21313 192 (-69197) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 23) 21505 192 (-61686) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 23) 21697 192 (-48535) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 23) 21505 384 (-110221) := join (a:=21505) (n:=192) (m:=192) (z:=(-61686)) (w:=(-48535)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 23) 21313 576 (-179418) := join (a:=21313) (n:=192) (m:=384) (z:=(-69197)) (w:=(-110221)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 23) 21889 192 (-40232) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 23) 22081 192 (-53426) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 23) 22273 192 (-42261) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 23) 22081 384 (-95687) := join (a:=22081) (n:=192) (m:=192) (z:=(-53426)) (w:=(-42261)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 23) 21889 576 (-135919) := join (a:=21889) (n:=192) (m:=384) (z:=(-40232)) (w:=(-95687)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 23) 21313 1152 (-315337) := join (a:=21313) (n:=576) (m:=576) (z:=(-179418)) (w:=(-135919)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 23) 20353 2112 (-653416) := join (a:=20353) (n:=960) (m:=1152) (z:=(-338079)) (w:=(-315337)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 23) 22465 192 (-36211) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 23) 22657 192 (-5956) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 23) 22465 384 (-42167) := join (a:=22465) (n:=192) (m:=192) (z:=(-36211)) (w:=(-5956)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 23) 22849 192 8330 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 23) 23041 192 23633 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 23) 23233 192 32934 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 23) 23041 384 56567 := join (a:=23041) (n:=192) (m:=192) (z:=23633) (w:=32934) s120_121 s121_122
private theorem s119_122 : Sum (candidate 23) 22849 576 64897 := join (a:=22849) (n:=192) (m:=384) (z:=8330) (w:=56567) s119_120 s120_122
private theorem s117_122 : Sum (candidate 23) 22465 960 22730 := join (a:=22465) (n:=384) (m:=576) (z:=(-42167)) (w:=64897) s117_119 s119_122
private theorem s122_123 : Sum (candidate 23) 23425 192 65962 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 23) 23617 192 55805 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 23) 23809 192 71668 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 23) 23617 384 127473 := join (a:=23617) (n:=192) (m:=192) (z:=55805) (w:=71668) s123_124 s124_125
private theorem s122_125 : Sum (candidate 23) 23425 576 193435 := join (a:=23425) (n:=192) (m:=384) (z:=65962) (w:=127473) s122_123 s123_125
private theorem s125_126 : Sum (candidate 23) 24001 192 78850 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 23) 24193 192 95588 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 23) 24385 192 86502 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 23) 24193 384 182090 := join (a:=24193) (n:=192) (m:=192) (z:=95588) (w:=86502) s126_127 s127_128
private theorem s125_128 : Sum (candidate 23) 24001 576 260940 := join (a:=24001) (n:=192) (m:=384) (z:=78850) (w:=182090) s125_126 s126_128
private theorem s122_128 : Sum (candidate 23) 23425 1152 454375 := join (a:=23425) (n:=576) (m:=576) (z:=193435) (w:=260940) s122_125 s125_128
private theorem s117_128 : Sum (candidate 23) 22465 2112 477105 := join (a:=22465) (n:=960) (m:=1152) (z:=22730) (w:=454375) s117_122 s122_128
private theorem s106_128 : Sum (candidate 23) 20353 4224 (-176311) := join (a:=20353) (n:=2112) (m:=2112) (z:=(-653416)) (w:=477105) s106_117 s117_128
private theorem s85_128 : Sum (candidate 23) 16321 8256 37468 := join (a:=16321) (n:=4032) (m:=4224) (z:=213779) (w:=(-176311)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 23) 24577 192 75428 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 23) 24769 192 58657 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 23) 24577 384 134085 := join (a:=24577) (n:=192) (m:=192) (z:=75428) (w:=58657) s128_129 s129_130
private theorem s130_131 : Sum (candidate 23) 24961 192 59007 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 23) 25153 192 30094 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 23) 25345 192 15250 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 23) 25153 384 45344 := join (a:=25153) (n:=192) (m:=192) (z:=30094) (w:=15250) s131_132 s132_133
private theorem s130_133 : Sum (candidate 23) 24961 576 104351 := join (a:=24961) (n:=192) (m:=384) (z:=59007) (w:=45344) s130_131 s131_133
private theorem s128_133 : Sum (candidate 23) 24577 960 238436 := join (a:=24577) (n:=384) (m:=576) (z:=134085) (w:=104351) s128_130 s130_133
private theorem s133_134 : Sum (candidate 23) 25537 192 32094 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 23) 25729 192 28000 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 23) 25537 384 60094 := join (a:=25537) (n:=192) (m:=192) (z:=32094) (w:=28000) s133_134 s134_135
private theorem s135_136 : Sum (candidate 23) 25921 192 26341 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 23) 26113 192 33162 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 23) 26305 192 36722 := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 23) 26113 384 69884 := join (a:=26113) (n:=192) (m:=192) (z:=33162) (w:=36722) s136_137 s137_138
private theorem s135_138 : Sum (candidate 23) 25921 576 96225 := join (a:=25921) (n:=192) (m:=384) (z:=26341) (w:=69884) s135_136 s136_138
private theorem s133_138 : Sum (candidate 23) 25537 960 156319 := join (a:=25537) (n:=384) (m:=576) (z:=60094) (w:=96225) s133_135 s135_138
private theorem s128_138 : Sum (candidate 23) 24577 1920 394755 := join (a:=24577) (n:=960) (m:=960) (z:=238436) (w:=156319) s128_133 s133_138
private theorem s138_139 : Sum (candidate 23) 26497 192 18864 := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 23) 26689 192 35462 := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 23) 26497 384 54326 := join (a:=26497) (n:=192) (m:=192) (z:=18864) (w:=35462) s138_139 s139_140
private theorem s140_141 : Sum (candidate 23) 26881 192 32150 := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 23) 27073 192 30786 := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 23) 27265 192 25037 := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 23) 27073 384 55823 := join (a:=27073) (n:=192) (m:=192) (z:=30786) (w:=25037) s141_142 s142_143
private theorem s140_143 : Sum (candidate 23) 26881 576 87973 := join (a:=26881) (n:=192) (m:=384) (z:=32150) (w:=55823) s140_141 s141_143
private theorem s138_143 : Sum (candidate 23) 26497 960 142299 := join (a:=26497) (n:=384) (m:=576) (z:=54326) (w:=87973) s138_140 s140_143
private theorem s143_144 : Sum (candidate 23) 27457 192 7132 := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 23) 27649 192 1022 := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 23) 27841 192 (-12834) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 23) 27649 384 (-11812) := join (a:=27649) (n:=192) (m:=192) (z:=1022) (w:=(-12834)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 23) 27457 576 (-4680) := join (a:=27457) (n:=192) (m:=384) (z:=7132) (w:=(-11812)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 23) 28033 192 (-23854) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 23) 28225 192 (-34502) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 23) 28417 192 (-49545) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 23) 28225 384 (-84047) := join (a:=28225) (n:=192) (m:=192) (z:=(-34502)) (w:=(-49545)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 23) 28033 576 (-107901) := join (a:=28033) (n:=192) (m:=384) (z:=(-23854)) (w:=(-84047)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 23) 27457 1152 (-112581) := join (a:=27457) (n:=576) (m:=576) (z:=(-4680)) (w:=(-107901)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 23) 26497 2112 29718 := join (a:=26497) (n:=960) (m:=1152) (z:=142299) (w:=(-112581)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 23) 24577 4032 424473 := join (a:=24577) (n:=1920) (m:=2112) (z:=394755) (w:=29718) s128_138 s138_149
private theorem s149_150 : Sum (candidate 23) 28609 192 (-62117) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 23) 28801 192 (-59609) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 23) 28609 384 (-121726) := join (a:=28609) (n:=192) (m:=192) (z:=(-62117)) (w:=(-59609)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 23) 28993 192 (-59528) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 23) 29185 192 (-25590) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 23) 29377 192 (-8722) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 23) 29185 384 (-34312) := join (a:=29185) (n:=192) (m:=192) (z:=(-25590)) (w:=(-8722)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 23) 28993 576 (-93840) := join (a:=28993) (n:=192) (m:=384) (z:=(-59528)) (w:=(-34312)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 23) 28609 960 (-215566) := join (a:=28609) (n:=384) (m:=576) (z:=(-121726)) (w:=(-93840)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 23) 29569 192 (-14662) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 23) 29761 192 (-12773) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 23) 29953 192 (-7992) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 23) 29761 384 (-20765) := join (a:=29761) (n:=192) (m:=192) (z:=(-12773)) (w:=(-7992)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 23) 29569 576 (-35427) := join (a:=29569) (n:=192) (m:=384) (z:=(-14662)) (w:=(-20765)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 23) 30145 192 (-13567) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 23) 30337 192 5229 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 23) 30529 192 426 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 23) 30337 384 5655 := join (a:=30337) (n:=192) (m:=192) (z:=5229) (w:=426) s158_159 s159_160
private theorem s157_160 : Sum (candidate 23) 30145 576 (-7912) := join (a:=30145) (n:=192) (m:=384) (z:=(-13567)) (w:=5655) s157_158 s158_160
private theorem s154_160 : Sum (candidate 23) 29569 1152 (-43339) := join (a:=29569) (n:=576) (m:=576) (z:=(-35427)) (w:=(-7912)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 23) 28609 2112 (-258905) := join (a:=28609) (n:=960) (m:=1152) (z:=(-215566)) (w:=(-43339)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 23) 30721 192 (-24844) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 23) 30913 192 (-38296) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 23) 30721 384 (-63140) := join (a:=30721) (n:=192) (m:=192) (z:=(-24844)) (w:=(-38296)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 23) 31105 192 (-20142) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 23) 31297 192 (-20885) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 23) 31489 192 (-9560) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 23) 31297 384 (-30445) := join (a:=31297) (n:=192) (m:=192) (z:=(-20885)) (w:=(-9560)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 23) 31105 576 (-50587) := join (a:=31105) (n:=192) (m:=384) (z:=(-20142)) (w:=(-30445)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 23) 30721 960 (-113727) := join (a:=30721) (n:=384) (m:=576) (z:=(-63140)) (w:=(-50587)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 23) 31681 192 (-357) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 23) 31873 192 (-996) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 23) 32065 192 (-5165) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 23) 31873 384 (-6161) := join (a:=31873) (n:=192) (m:=192) (z:=(-996)) (w:=(-5165)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 23) 31681 576 (-6518) := join (a:=31681) (n:=192) (m:=384) (z:=(-357)) (w:=(-6161)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 23) 32257 192 (-18684) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 23) 32449 192 (-4982) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 23) 32641 128 (-6650) := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 23) 32449 320 (-11632) := join (a:=32449) (n:=192) (m:=128) (z:=(-4982)) (w:=(-6650)) s169_170 s170_171
private theorem s168_171 : Sum (candidate 23) 32257 512 (-30316) := join (a:=32257) (n:=192) (m:=320) (z:=(-18684)) (w:=(-11632)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 23) 31681 1088 (-36834) := join (a:=31681) (n:=576) (m:=512) (z:=(-6518)) (w:=(-30316)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 23) 30721 2048 (-150561) := join (a:=30721) (n:=960) (m:=1088) (z:=(-113727)) (w:=(-36834)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 23) 28609 4160 (-409466) := join (a:=28609) (n:=2112) (m:=2048) (z:=(-258905)) (w:=(-150561)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 23) 24577 8192 15007 := join (a:=24577) (n:=4032) (m:=4160) (z:=424473) (w:=(-409466)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 23) 16321 16448 52475 := join (a:=16321) (n:=8256) (m:=8192) (z:=37468) (w:=15007) s85_128 s128_171
private theorem s0_171 : Sum (candidate 23) 1 32768 (-109981) := join (a:=1) (n:=16320) (m:=16448) (z:=(-162456)) (w:=52475) s0_85 s85_171
public theorem bound : Sum (candidate 23) 1 32768 (-109981) := s0_171
end ButheNumeric.Rect.RectHead23Part00
