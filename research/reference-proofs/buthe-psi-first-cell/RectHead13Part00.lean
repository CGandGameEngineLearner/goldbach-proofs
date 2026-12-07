module
public import RectOps
namespace ButheNumeric.Rect.RectHead13Part00
private theorem s0_1 : Sum (candidate 13) 1 192 (-52677) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 13) 193 192 141504 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 13) 1 384 88827 := join (a:=1) (n:=192) (m:=192) (z:=(-52677)) (w:=141504) s0_1 s1_2
private theorem s2_3 : Sum (candidate 13) 385 192 (-17127) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 13) 577 192 (-164558) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 13) 769 192 194728 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 13) 577 384 30170 := join (a:=577) (n:=192) (m:=192) (z:=(-164558)) (w:=194728) s3_4 s4_5
private theorem s2_5 : Sum (candidate 13) 385 576 13043 := join (a:=385) (n:=192) (m:=384) (z:=(-17127)) (w:=30170) s2_3 s3_5
private theorem s0_5 : Sum (candidate 13) 1 960 101870 := join (a:=1) (n:=384) (m:=576) (z:=88827) (w:=13043) s0_2 s2_5
private theorem s5_6 : Sum (candidate 13) 961 192 (-263962) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 13) 1153 192 229516 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 13) 961 384 (-34446) := join (a:=961) (n:=192) (m:=192) (z:=(-263962)) (w:=229516) s5_6 s6_7
private theorem s7_8 : Sum (candidate 13) 1345 192 (-29754) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 13) 1537 192 (-134536) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 13) 1729 192 (-51139) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 13) 1537 384 (-185675) := join (a:=1537) (n:=192) (m:=192) (z:=(-134536)) (w:=(-51139)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 13) 1345 576 (-215429) := join (a:=1345) (n:=192) (m:=384) (z:=(-29754)) (w:=(-185675)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 13) 961 960 (-249875) := join (a:=961) (n:=384) (m:=576) (z:=(-34446)) (w:=(-215429)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 13) 1 1920 (-148005) := join (a:=1) (n:=960) (m:=960) (z:=101870) (w:=(-249875)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 13) 1921 192 226078 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 13) 2113 192 160301 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 13) 1921 384 386379 := join (a:=1921) (n:=192) (m:=192) (z:=226078) (w:=160301) s10_11 s11_12
private theorem s12_13 : Sum (candidate 13) 2305 192 (-271735) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 13) 2497 192 (-143257) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 13) 2689 192 6505 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 13) 2497 384 (-136752) := join (a:=2497) (n:=192) (m:=192) (z:=(-143257)) (w:=6505) s13_14 s14_15
private theorem s12_15 : Sum (candidate 13) 2305 576 (-408487) := join (a:=2305) (n:=192) (m:=384) (z:=(-271735)) (w:=(-136752)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 13) 1921 960 (-22108) := join (a:=1921) (n:=384) (m:=576) (z:=386379) (w:=(-408487)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 13) 2881 192 180020 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 13) 3073 192 87502 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 13) 3265 192 59835 := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 13) 3073 384 147337 := join (a:=3073) (n:=192) (m:=192) (z:=87502) (w:=59835) s16_17 s17_18
private theorem s15_18 : Sum (candidate 13) 2881 576 327357 := join (a:=2881) (n:=192) (m:=384) (z:=180020) (w:=147337) s15_16 s16_18
private theorem s18_19 : Sum (candidate 13) 3457 192 11516 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 13) 3649 192 (-131182) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 13) 3841 192 (-112499) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 13) 3649 384 (-243681) := join (a:=3649) (n:=192) (m:=192) (z:=(-131182)) (w:=(-112499)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 13) 3457 576 (-232165) := join (a:=3457) (n:=192) (m:=384) (z:=11516) (w:=(-243681)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 13) 2881 1152 95192 := join (a:=2881) (n:=576) (m:=576) (z:=327357) (w:=(-232165)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 13) 1921 2112 73084 := join (a:=1921) (n:=960) (m:=1152) (z:=(-22108)) (w:=95192) s10_15 s15_21
private theorem s0_21 : Sum (candidate 13) 1 4032 (-74921) := join (a:=1) (n:=1920) (m:=2112) (z:=(-148005)) (w:=73084) s0_10 s10_21
private theorem s21_22 : Sum (candidate 13) 4033 192 (-63016) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 13) 4225 192 (-92938) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 13) 4033 384 (-155954) := join (a:=4033) (n:=192) (m:=192) (z:=(-63016)) (w:=(-92938)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 13) 4417 192 (-6749) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 13) 4609 192 141159 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 13) 4801 192 121668 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 13) 4609 384 262827 := join (a:=4609) (n:=192) (m:=192) (z:=141159) (w:=121668) s24_25 s25_26
private theorem s23_26 : Sum (candidate 13) 4417 576 256078 := join (a:=4417) (n:=192) (m:=384) (z:=(-6749)) (w:=262827) s23_24 s24_26
private theorem s21_26 : Sum (candidate 13) 4033 960 100124 := join (a:=4033) (n:=384) (m:=576) (z:=(-155954)) (w:=256078) s21_23 s23_26
private theorem s26_27 : Sum (candidate 13) 4993 192 110975 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 13) 5185 192 78927 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 13) 4993 384 189902 := join (a:=4993) (n:=192) (m:=192) (z:=110975) (w:=78927) s26_27 s27_28
private theorem s28_29 : Sum (candidate 13) 5377 192 73643 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 13) 5569 192 (-7853) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 13) 5761 192 (-132779) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 13) 5569 384 (-140632) := join (a:=5569) (n:=192) (m:=192) (z:=(-7853)) (w:=(-132779)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 13) 5377 576 (-66989) := join (a:=5377) (n:=192) (m:=384) (z:=73643) (w:=(-140632)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 13) 4993 960 122913 := join (a:=4993) (n:=384) (m:=576) (z:=189902) (w:=(-66989)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 13) 4033 1920 223037 := join (a:=4033) (n:=960) (m:=960) (z:=100124) (w:=122913) s21_26 s26_31
private theorem s31_32 : Sum (candidate 13) 5953 192 (-183372) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 13) 6145 192 (-146235) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 13) 5953 384 (-329607) := join (a:=5953) (n:=192) (m:=192) (z:=(-183372)) (w:=(-146235)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 13) 6337 192 (-96078) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 13) 6529 192 (-78717) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 13) 6721 192 (-16678) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 13) 6529 384 (-95395) := join (a:=6529) (n:=192) (m:=192) (z:=(-78717)) (w:=(-16678)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 13) 6337 576 (-191473) := join (a:=6337) (n:=192) (m:=384) (z:=(-96078)) (w:=(-95395)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 13) 5953 960 (-521080) := join (a:=5953) (n:=384) (m:=576) (z:=(-329607)) (w:=(-191473)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 13) 6913 192 45918 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 13) 7105 192 102924 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 13) 7297 192 189156 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 13) 7105 384 292080 := join (a:=7105) (n:=192) (m:=192) (z:=102924) (w:=189156) s37_38 s38_39
private theorem s36_39 : Sum (candidate 13) 6913 576 337998 := join (a:=6913) (n:=192) (m:=384) (z:=45918) (w:=292080) s36_37 s37_39
private theorem s39_40 : Sum (candidate 13) 7489 192 190199 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 13) 7681 192 143203 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 13) 7873 192 33487 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 13) 7681 384 176690 := join (a:=7681) (n:=192) (m:=192) (z:=143203) (w:=33487) s40_41 s41_42
private theorem s39_42 : Sum (candidate 13) 7489 576 366889 := join (a:=7489) (n:=192) (m:=384) (z:=190199) (w:=176690) s39_40 s40_42
private theorem s36_42 : Sum (candidate 13) 6913 1152 704887 := join (a:=6913) (n:=576) (m:=576) (z:=337998) (w:=366889) s36_39 s39_42
private theorem s31_42 : Sum (candidate 13) 5953 2112 183807 := join (a:=5953) (n:=960) (m:=1152) (z:=(-521080)) (w:=704887) s31_36 s36_42
private theorem s21_42 : Sum (candidate 13) 4033 4032 406844 := join (a:=4033) (n:=1920) (m:=2112) (z:=223037) (w:=183807) s21_31 s31_42
private theorem s0_42 : Sum (candidate 13) 1 8064 331923 := join (a:=1) (n:=4032) (m:=4032) (z:=(-74921)) (w:=406844) s0_21 s21_42
private theorem s42_43 : Sum (candidate 13) 8065 192 (-26602) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 13) 8257 192 (-67020) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 13) 8065 384 (-93622) := join (a:=8065) (n:=192) (m:=192) (z:=(-26602)) (w:=(-67020)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 13) 8449 192 (-71399) := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 13) 8641 192 (-130064) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 13) 8833 192 (-41430) := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 13) 8641 384 (-171494) := join (a:=8641) (n:=192) (m:=192) (z:=(-130064)) (w:=(-41430)) s45_46 s46_47
private theorem s44_47 : Sum (candidate 13) 8449 576 (-242893) := join (a:=8449) (n:=192) (m:=384) (z:=(-71399)) (w:=(-171494)) s44_45 s45_47
private theorem s42_47 : Sum (candidate 13) 8065 960 (-336515) := join (a:=8065) (n:=384) (m:=576) (z:=(-93622)) (w:=(-242893)) s42_44 s44_47
private theorem s47_48 : Sum (candidate 13) 9025 192 17727 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 13) 9217 192 (-694) := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 13) 9025 384 17033 := join (a:=9025) (n:=192) (m:=192) (z:=17727) (w:=(-694)) s47_48 s48_49
private theorem s49_50 : Sum (candidate 13) 9409 192 6271 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 13) 9601 192 (-34735) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 13) 9793 192 (-17127) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 13) 9601 384 (-51862) := join (a:=9601) (n:=192) (m:=192) (z:=(-34735)) (w:=(-17127)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 13) 9409 576 (-45591) := join (a:=9409) (n:=192) (m:=384) (z:=6271) (w:=(-51862)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 13) 9025 960 (-28558) := join (a:=9025) (n:=384) (m:=576) (z:=17033) (w:=(-45591)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 13) 8065 1920 (-365073) := join (a:=8065) (n:=960) (m:=960) (z:=(-336515)) (w:=(-28558)) s42_47 s47_52
private theorem s52_53 : Sum (candidate 13) 9985 192 (-45903) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 13) 10177 192 (-43348) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 13) 9985 384 (-89251) := join (a:=9985) (n:=192) (m:=192) (z:=(-45903)) (w:=(-43348)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 13) 10369 192 (-118248) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 13) 10561 192 (-120644) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 13) 10753 192 (-145247) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 13) 10561 384 (-265891) := join (a:=10561) (n:=192) (m:=192) (z:=(-120644)) (w:=(-145247)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 13) 10369 576 (-384139) := join (a:=10369) (n:=192) (m:=384) (z:=(-118248)) (w:=(-265891)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 13) 9985 960 (-473390) := join (a:=9985) (n:=384) (m:=576) (z:=(-89251)) (w:=(-384139)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 13) 10945 192 (-14173) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 13) 11137 192 84839 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 13) 11329 192 88586 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 13) 11137 384 173425 := join (a:=11137) (n:=192) (m:=192) (z:=84839) (w:=88586) s58_59 s59_60
private theorem s57_60 : Sum (candidate 13) 10945 576 159252 := join (a:=10945) (n:=192) (m:=384) (z:=(-14173)) (w:=173425) s57_58 s58_60
private theorem s60_61 : Sum (candidate 13) 11521 192 129811 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 13) 11713 192 178080 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 13) 11905 192 133000 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 13) 11713 384 311080 := join (a:=11713) (n:=192) (m:=192) (z:=178080) (w:=133000) s61_62 s62_63
private theorem s60_63 : Sum (candidate 13) 11521 576 440891 := join (a:=11521) (n:=192) (m:=384) (z:=129811) (w:=311080) s60_61 s61_63
private theorem s57_63 : Sum (candidate 13) 10945 1152 600143 := join (a:=10945) (n:=576) (m:=576) (z:=159252) (w:=440891) s57_60 s60_63
private theorem s52_63 : Sum (candidate 13) 9985 2112 126753 := join (a:=9985) (n:=960) (m:=1152) (z:=(-473390)) (w:=600143) s52_57 s57_63
private theorem s42_63 : Sum (candidate 13) 8065 4032 (-238320) := join (a:=8065) (n:=1920) (m:=2112) (z:=(-365073)) (w:=126753) s42_52 s52_63
private theorem s63_64 : Sum (candidate 13) 12097 192 52454 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 13) 12289 192 46594 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 13) 12097 384 99048 := join (a:=12097) (n:=192) (m:=192) (z:=52454) (w:=46594) s63_64 s64_65
private theorem s65_66 : Sum (candidate 13) 12481 192 35897 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 13) 12673 192 38615 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 13) 12865 192 47815 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 13) 12673 384 86430 := join (a:=12673) (n:=192) (m:=192) (z:=38615) (w:=47815) s66_67 s67_68
private theorem s65_68 : Sum (candidate 13) 12481 576 122327 := join (a:=12481) (n:=192) (m:=384) (z:=35897) (w:=86430) s65_66 s66_68
private theorem s63_68 : Sum (candidate 13) 12097 960 221375 := join (a:=12097) (n:=384) (m:=576) (z:=99048) (w:=122327) s63_65 s65_68
private theorem s68_69 : Sum (candidate 13) 13057 192 94102 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 13) 13249 192 75931 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 13) 13441 192 56700 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 13) 13249 384 132631 := join (a:=13249) (n:=192) (m:=192) (z:=75931) (w:=56700) s69_70 s70_71
private theorem s68_71 : Sum (candidate 13) 13057 576 226733 := join (a:=13057) (n:=192) (m:=384) (z:=94102) (w:=132631) s68_69 s69_71
private theorem s71_72 : Sum (candidate 13) 13633 192 (-11231) := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 13) 13825 192 (-76502) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 13) 14017 192 (-98176) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 13) 13825 384 (-174678) := join (a:=13825) (n:=192) (m:=192) (z:=(-76502)) (w:=(-98176)) s72_73 s73_74
private theorem s71_74 : Sum (candidate 13) 13633 576 (-185909) := join (a:=13633) (n:=192) (m:=384) (z:=(-11231)) (w:=(-174678)) s71_72 s72_74
private theorem s68_74 : Sum (candidate 13) 13057 1152 40824 := join (a:=13057) (n:=576) (m:=576) (z:=226733) (w:=(-185909)) s68_71 s71_74
private theorem s63_74 : Sum (candidate 13) 12097 2112 262199 := join (a:=12097) (n:=960) (m:=1152) (z:=221375) (w:=40824) s63_68 s68_74
private theorem s74_75 : Sum (candidate 13) 14209 192 (-131805) := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 13) 14401 192 (-132090) := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 13) 14209 384 (-263895) := join (a:=14209) (n:=192) (m:=192) (z:=(-131805)) (w:=(-132090)) s74_75 s75_76
private theorem s76_77 : Sum (candidate 13) 14593 192 (-117772) := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 13) 14785 192 (-75620) := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 13) 14977 192 (-99958) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 13) 14785 384 (-175578) := join (a:=14785) (n:=192) (m:=192) (z:=(-75620)) (w:=(-99958)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 13) 14593 576 (-293350) := join (a:=14593) (n:=192) (m:=384) (z:=(-117772)) (w:=(-175578)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 13) 14209 960 (-557245) := join (a:=14209) (n:=384) (m:=576) (z:=(-263895)) (w:=(-293350)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 13) 15169 192 (-115425) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 13) 15361 192 (-129814) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 13) 15553 192 (-85908) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 13) 15361 384 (-215722) := join (a:=15361) (n:=192) (m:=192) (z:=(-129814)) (w:=(-85908)) s80_81 s81_82
private theorem s79_82 : Sum (candidate 13) 15169 576 (-331147) := join (a:=15169) (n:=192) (m:=384) (z:=(-115425)) (w:=(-215722)) s79_80 s80_82
private theorem s82_83 : Sum (candidate 13) 15745 192 (-40399) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 13) 15937 192 (-17236) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 13) 16129 192 (-14185) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 13) 15937 384 (-31421) := join (a:=15937) (n:=192) (m:=192) (z:=(-17236)) (w:=(-14185)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 13) 15745 576 (-71820) := join (a:=15745) (n:=192) (m:=384) (z:=(-40399)) (w:=(-31421)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 13) 15169 1152 (-402967) := join (a:=15169) (n:=576) (m:=576) (z:=(-331147)) (w:=(-71820)) s79_82 s82_85
private theorem s74_85 : Sum (candidate 13) 14209 2112 (-960212) := join (a:=14209) (n:=960) (m:=1152) (z:=(-557245)) (w:=(-402967)) s74_79 s79_85
private theorem s63_85 : Sum (candidate 13) 12097 4224 (-698013) := join (a:=12097) (n:=2112) (m:=2112) (z:=262199) (w:=(-960212)) s63_74 s74_85
private theorem s42_85 : Sum (candidate 13) 8065 8256 (-936333) := join (a:=8065) (n:=4032) (m:=4224) (z:=(-238320)) (w:=(-698013)) s42_63 s63_85
private theorem s0_85 : Sum (candidate 13) 1 16320 (-604410) := join (a:=1) (n:=8064) (m:=8256) (z:=331923) (w:=(-936333)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 13) 16321 192 12129 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 13) 16513 192 42493 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 13) 16321 384 54622 := join (a:=16321) (n:=192) (m:=192) (z:=12129) (w:=42493) s85_86 s86_87
private theorem s87_88 : Sum (candidate 13) 16705 192 68645 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 13) 16897 192 68694 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 13) 17089 192 48528 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 13) 16897 384 117222 := join (a:=16897) (n:=192) (m:=192) (z:=68694) (w:=48528) s88_89 s89_90
private theorem s87_90 : Sum (candidate 13) 16705 576 185867 := join (a:=16705) (n:=192) (m:=384) (z:=68645) (w:=117222) s87_88 s88_90
private theorem s85_90 : Sum (candidate 13) 16321 960 240489 := join (a:=16321) (n:=384) (m:=576) (z:=54622) (w:=185867) s85_87 s87_90
private theorem s90_91 : Sum (candidate 13) 17281 192 67475 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 13) 17473 192 106025 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 13) 17281 384 173500 := join (a:=17281) (n:=192) (m:=192) (z:=67475) (w:=106025) s90_91 s91_92
private theorem s92_93 : Sum (candidate 13) 17665 192 97509 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 13) 17857 192 50551 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 13) 18049 192 50167 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 13) 17857 384 100718 := join (a:=17857) (n:=192) (m:=192) (z:=50551) (w:=50167) s93_94 s94_95
private theorem s92_95 : Sum (candidate 13) 17665 576 198227 := join (a:=17665) (n:=192) (m:=384) (z:=97509) (w:=100718) s92_93 s93_95
private theorem s90_95 : Sum (candidate 13) 17281 960 371727 := join (a:=17281) (n:=384) (m:=576) (z:=173500) (w:=198227) s90_92 s92_95
private theorem s85_95 : Sum (candidate 13) 16321 1920 612216 := join (a:=16321) (n:=960) (m:=960) (z:=240489) (w:=371727) s85_90 s90_95
private theorem s95_96 : Sum (candidate 13) 18241 192 44255 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 13) 18433 192 52353 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 13) 18241 384 96608 := join (a:=18241) (n:=192) (m:=192) (z:=44255) (w:=52353) s95_96 s96_97
private theorem s97_98 : Sum (candidate 13) 18625 192 22225 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 13) 18817 192 27259 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 13) 19009 192 46129 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 13) 18817 384 73388 := join (a:=18817) (n:=192) (m:=192) (z:=27259) (w:=46129) s98_99 s99_100
private theorem s97_100 : Sum (candidate 13) 18625 576 95613 := join (a:=18625) (n:=192) (m:=384) (z:=22225) (w:=73388) s97_98 s98_100
private theorem s95_100 : Sum (candidate 13) 18241 960 192221 := join (a:=18241) (n:=384) (m:=576) (z:=96608) (w:=95613) s95_97 s97_100
private theorem s100_101 : Sum (candidate 13) 19201 192 24054 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 13) 19393 192 3344 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 13) 19585 192 32094 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 13) 19393 384 35438 := join (a:=19393) (n:=192) (m:=192) (z:=3344) (w:=32094) s101_102 s102_103
private theorem s100_103 : Sum (candidate 13) 19201 576 59492 := join (a:=19201) (n:=192) (m:=384) (z:=24054) (w:=35438) s100_101 s101_103
private theorem s103_104 : Sum (candidate 13) 19777 192 34632 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 13) 19969 192 16570 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 13) 20161 192 32822 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 13) 19969 384 49392 := join (a:=19969) (n:=192) (m:=192) (z:=16570) (w:=32822) s104_105 s105_106
private theorem s103_106 : Sum (candidate 13) 19777 576 84024 := join (a:=19777) (n:=192) (m:=384) (z:=34632) (w:=49392) s103_104 s104_106
private theorem s100_106 : Sum (candidate 13) 19201 1152 143516 := join (a:=19201) (n:=576) (m:=576) (z:=59492) (w:=84024) s100_103 s103_106
private theorem s95_106 : Sum (candidate 13) 18241 2112 335737 := join (a:=18241) (n:=960) (m:=1152) (z:=192221) (w:=143516) s95_100 s100_106
private theorem s85_106 : Sum (candidate 13) 16321 4032 947953 := join (a:=16321) (n:=1920) (m:=2112) (z:=612216) (w:=335737) s85_95 s95_106
private theorem s106_107 : Sum (candidate 13) 20353 192 (-1422) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 13) 20545 192 (-17125) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 13) 20353 384 (-18547) := join (a:=20353) (n:=192) (m:=192) (z:=(-1422)) (w:=(-17125)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 13) 20737 192 4266 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 13) 20929 192 28692 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 13) 21121 192 2819 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 13) 20929 384 31511 := join (a:=20929) (n:=192) (m:=192) (z:=28692) (w:=2819) s109_110 s110_111
private theorem s108_111 : Sum (candidate 13) 20737 576 35777 := join (a:=20737) (n:=192) (m:=384) (z:=4266) (w:=31511) s108_109 s109_111
private theorem s106_111 : Sum (candidate 13) 20353 960 17230 := join (a:=20353) (n:=384) (m:=576) (z:=(-18547)) (w:=35777) s106_108 s108_111
private theorem s111_112 : Sum (candidate 13) 21313 192 33464 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 13) 21505 192 40134 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 13) 21697 192 (-5781) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 13) 21505 384 34353 := join (a:=21505) (n:=192) (m:=192) (z:=40134) (w:=(-5781)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 13) 21313 576 67817 := join (a:=21313) (n:=192) (m:=384) (z:=33464) (w:=34353) s111_112 s112_114
private theorem s114_115 : Sum (candidate 13) 21889 192 (-28392) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 13) 22081 192 (-89835) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 13) 22273 192 (-88894) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 13) 22081 384 (-178729) := join (a:=22081) (n:=192) (m:=192) (z:=(-89835)) (w:=(-88894)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 13) 21889 576 (-207121) := join (a:=21889) (n:=192) (m:=384) (z:=(-28392)) (w:=(-178729)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 13) 21313 1152 (-139304) := join (a:=21313) (n:=576) (m:=576) (z:=67817) (w:=(-207121)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 13) 20353 2112 (-122074) := join (a:=20353) (n:=960) (m:=1152) (z:=17230) (w:=(-139304)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 13) 22465 192 (-61028) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 13) 22657 192 (-64525) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 13) 22465 384 (-125553) := join (a:=22465) (n:=192) (m:=192) (z:=(-61028)) (w:=(-64525)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 13) 22849 192 (-56450) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 13) 23041 192 (-82122) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 13) 23233 192 (-110276) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 13) 23041 384 (-192398) := join (a:=23041) (n:=192) (m:=192) (z:=(-82122)) (w:=(-110276)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 13) 22849 576 (-248848) := join (a:=22849) (n:=192) (m:=384) (z:=(-56450)) (w:=(-192398)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 13) 22465 960 (-374401) := join (a:=22465) (n:=384) (m:=576) (z:=(-125553)) (w:=(-248848)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 13) 23425 192 (-112081) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 13) 23617 192 (-122378) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 13) 23809 192 (-107888) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 13) 23617 384 (-230266) := join (a:=23617) (n:=192) (m:=192) (z:=(-122378)) (w:=(-107888)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 13) 23425 576 (-342347) := join (a:=23425) (n:=192) (m:=384) (z:=(-112081)) (w:=(-230266)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 13) 24001 192 (-66683) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 13) 24193 192 (-33083) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 13) 24385 192 (-6176) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 13) 24193 384 (-39259) := join (a:=24193) (n:=192) (m:=192) (z:=(-33083)) (w:=(-6176)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 13) 24001 576 (-105942) := join (a:=24001) (n:=192) (m:=384) (z:=(-66683)) (w:=(-39259)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 13) 23425 1152 (-448289) := join (a:=23425) (n:=576) (m:=576) (z:=(-342347)) (w:=(-105942)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 13) 22465 2112 (-822690) := join (a:=22465) (n:=960) (m:=1152) (z:=(-374401)) (w:=(-448289)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 13) 20353 4224 (-944764) := join (a:=20353) (n:=2112) (m:=2112) (z:=(-122074)) (w:=(-822690)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 13) 16321 8256 3189 := join (a:=16321) (n:=4032) (m:=4224) (z:=947953) (w:=(-944764)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 13) 24577 192 17892 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 13) 24769 192 38858 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 13) 24577 384 56750 := join (a:=24577) (n:=192) (m:=192) (z:=17892) (w:=38858) s128_129 s129_130
private theorem s130_131 : Sum (candidate 13) 24961 192 63967 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 13) 25153 192 66627 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 13) 25345 192 47915 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 13) 25153 384 114542 := join (a:=25153) (n:=192) (m:=192) (z:=66627) (w:=47915) s131_132 s132_133
private theorem s130_133 : Sum (candidate 13) 24961 576 178509 := join (a:=24961) (n:=192) (m:=384) (z:=63967) (w:=114542) s130_131 s131_133
private theorem s128_133 : Sum (candidate 13) 24577 960 235259 := join (a:=24577) (n:=384) (m:=576) (z:=56750) (w:=178509) s128_130 s130_133
private theorem s133_134 : Sum (candidate 13) 25537 192 29023 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 13) 25729 192 9566 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 13) 25537 384 38589 := join (a:=25537) (n:=192) (m:=192) (z:=29023) (w:=9566) s133_134 s134_135
private theorem s135_136 : Sum (candidate 13) 25921 192 3131 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 13) 26113 192 3278 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 13) 26305 192 (-3604) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 13) 26113 384 (-326) := join (a:=26113) (n:=192) (m:=192) (z:=3278) (w:=(-3604)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 13) 25921 576 2805 := join (a:=25921) (n:=192) (m:=384) (z:=3131) (w:=(-326)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 13) 25537 960 41394 := join (a:=25537) (n:=384) (m:=576) (z:=38589) (w:=2805) s133_135 s135_138
private theorem s128_138 : Sum (candidate 13) 24577 1920 276653 := join (a:=24577) (n:=960) (m:=960) (z:=235259) (w:=41394) s128_133 s133_138
private theorem s138_139 : Sum (candidate 13) 26497 192 (-15054) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 13) 26689 192 (-32351) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 13) 26497 384 (-47405) := join (a:=26497) (n:=192) (m:=192) (z:=(-15054)) (w:=(-32351)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 13) 26881 192 (-47541) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 13) 27073 192 (-14356) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 13) 27265 192 24015 := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 13) 27073 384 9659 := join (a:=27073) (n:=192) (m:=192) (z:=(-14356)) (w:=24015) s141_142 s142_143
private theorem s140_143 : Sum (candidate 13) 26881 576 (-37882) := join (a:=26881) (n:=192) (m:=384) (z:=(-47541)) (w:=9659) s140_141 s141_143
private theorem s138_143 : Sum (candidate 13) 26497 960 (-85287) := join (a:=26497) (n:=384) (m:=576) (z:=(-47405)) (w:=(-37882)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 13) 27457 192 35098 := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 13) 27649 192 30644 := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 13) 27841 192 22611 := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 13) 27649 384 53255 := join (a:=27649) (n:=192) (m:=192) (z:=30644) (w:=22611) s144_145 s145_146
private theorem s143_146 : Sum (candidate 13) 27457 576 88353 := join (a:=27457) (n:=192) (m:=384) (z:=35098) (w:=53255) s143_144 s144_146
private theorem s146_147 : Sum (candidate 13) 28033 192 8237 := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 13) 28225 192 (-10378) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 13) 28417 192 15731 := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 13) 28225 384 5353 := join (a:=28225) (n:=192) (m:=192) (z:=(-10378)) (w:=15731) s147_148 s148_149
private theorem s146_149 : Sum (candidate 13) 28033 576 13590 := join (a:=28033) (n:=192) (m:=384) (z:=8237) (w:=5353) s146_147 s147_149
private theorem s143_149 : Sum (candidate 13) 27457 1152 101943 := join (a:=27457) (n:=576) (m:=576) (z:=88353) (w:=13590) s143_146 s146_149
private theorem s138_149 : Sum (candidate 13) 26497 2112 16656 := join (a:=26497) (n:=960) (m:=1152) (z:=(-85287)) (w:=101943) s138_143 s143_149
private theorem s128_149 : Sum (candidate 13) 24577 4032 293309 := join (a:=24577) (n:=1920) (m:=2112) (z:=276653) (w:=16656) s128_138 s138_149
private theorem s149_150 : Sum (candidate 13) 28609 192 19316 := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 13) 28801 192 5771 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 13) 28609 384 25087 := join (a:=28609) (n:=192) (m:=192) (z:=19316) (w:=5771) s149_150 s150_151
private theorem s151_152 : Sum (candidate 13) 28993 192 34925 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 13) 29185 192 37920 := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 13) 29377 192 36423 := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 13) 29185 384 74343 := join (a:=29185) (n:=192) (m:=192) (z:=37920) (w:=36423) s152_153 s153_154
private theorem s151_154 : Sum (candidate 13) 28993 576 109268 := join (a:=28993) (n:=192) (m:=384) (z:=34925) (w:=74343) s151_152 s152_154
private theorem s149_154 : Sum (candidate 13) 28609 960 134355 := join (a:=28609) (n:=384) (m:=576) (z:=25087) (w:=109268) s149_151 s151_154
private theorem s154_155 : Sum (candidate 13) 29569 192 37833 := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 13) 29761 192 47617 := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 13) 29953 192 59877 := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 13) 29761 384 107494 := join (a:=29761) (n:=192) (m:=192) (z:=47617) (w:=59877) s155_156 s156_157
private theorem s154_157 : Sum (candidate 13) 29569 576 145327 := join (a:=29569) (n:=192) (m:=384) (z:=37833) (w:=107494) s154_155 s155_157
private theorem s157_158 : Sum (candidate 13) 30145 192 78322 := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 13) 30337 192 69375 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 13) 30529 192 62974 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 13) 30337 384 132349 := join (a:=30337) (n:=192) (m:=192) (z:=69375) (w:=62974) s158_159 s159_160
private theorem s157_160 : Sum (candidate 13) 30145 576 210671 := join (a:=30145) (n:=192) (m:=384) (z:=78322) (w:=132349) s157_158 s158_160
private theorem s154_160 : Sum (candidate 13) 29569 1152 355998 := join (a:=29569) (n:=576) (m:=576) (z:=145327) (w:=210671) s154_157 s157_160
private theorem s149_160 : Sum (candidate 13) 28609 2112 490353 := join (a:=28609) (n:=960) (m:=1152) (z:=134355) (w:=355998) s149_154 s154_160
private theorem s160_161 : Sum (candidate 13) 30721 192 61485 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 13) 30913 192 65122 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 13) 30721 384 126607 := join (a:=30721) (n:=192) (m:=192) (z:=61485) (w:=65122) s160_161 s161_162
private theorem s162_163 : Sum (candidate 13) 31105 192 58944 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 13) 31297 192 65140 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 13) 31489 192 64969 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 13) 31297 384 130109 := join (a:=31297) (n:=192) (m:=192) (z:=65140) (w:=64969) s163_164 s164_165
private theorem s162_165 : Sum (candidate 13) 31105 576 189053 := join (a:=31105) (n:=192) (m:=384) (z:=58944) (w:=130109) s162_163 s163_165
private theorem s160_165 : Sum (candidate 13) 30721 960 315660 := join (a:=30721) (n:=384) (m:=576) (z:=126607) (w:=189053) s160_162 s162_165
private theorem s165_166 : Sum (candidate 13) 31681 192 52377 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 13) 31873 192 57303 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 13) 32065 192 62576 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 13) 31873 384 119879 := join (a:=31873) (n:=192) (m:=192) (z:=57303) (w:=62576) s166_167 s167_168
private theorem s165_168 : Sum (candidate 13) 31681 576 172256 := join (a:=31681) (n:=192) (m:=384) (z:=52377) (w:=119879) s165_166 s166_168
private theorem s168_169 : Sum (candidate 13) 32257 192 56004 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 13) 32449 192 41779 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 13) 32641 128 18633 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 13) 32449 320 60412 := join (a:=32449) (n:=192) (m:=128) (z:=41779) (w:=18633) s169_170 s170_171
private theorem s168_171 : Sum (candidate 13) 32257 512 116416 := join (a:=32257) (n:=192) (m:=320) (z:=56004) (w:=60412) s168_169 s169_171
private theorem s165_171 : Sum (candidate 13) 31681 1088 288672 := join (a:=31681) (n:=576) (m:=512) (z:=172256) (w:=116416) s165_168 s168_171
private theorem s160_171 : Sum (candidate 13) 30721 2048 604332 := join (a:=30721) (n:=960) (m:=1088) (z:=315660) (w:=288672) s160_165 s165_171
private theorem s149_171 : Sum (candidate 13) 28609 4160 1094685 := join (a:=28609) (n:=2112) (m:=2048) (z:=490353) (w:=604332) s149_160 s160_171
private theorem s128_171 : Sum (candidate 13) 24577 8192 1387994 := join (a:=24577) (n:=4032) (m:=4160) (z:=293309) (w:=1094685) s128_149 s149_171
private theorem s85_171 : Sum (candidate 13) 16321 16448 1391183 := join (a:=16321) (n:=8256) (m:=8192) (z:=3189) (w:=1387994) s85_128 s128_171
private theorem s0_171 : Sum (candidate 13) 1 32768 786773 := join (a:=1) (n:=16320) (m:=16448) (z:=(-604410)) (w:=1391183) s0_85 s85_171
public theorem bound : Sum (candidate 13) 1 32768 786773 := s0_171
end ButheNumeric.Rect.RectHead13Part00
