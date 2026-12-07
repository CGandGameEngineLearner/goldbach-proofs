module
public import RectOps
namespace ButheNumeric.Rect.RectHead16Part00
private theorem s0_1 : Sum (candidate 16) 1 192 33483 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 16) 193 192 (-91055) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 16) 1 384 (-57572) := join (a:=1) (n:=192) (m:=192) (z:=33483) (w:=(-91055)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 16) 385 192 (-7661) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 16) 577 192 140512 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 16) 769 192 (-169379) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 16) 577 384 (-28867) := join (a:=577) (n:=192) (m:=192) (z:=140512) (w:=(-169379)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 16) 385 576 (-36528) := join (a:=385) (n:=192) (m:=384) (z:=(-7661)) (w:=(-28867)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 16) 1 960 (-94100) := join (a:=1) (n:=384) (m:=576) (z:=(-57572)) (w:=(-36528)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 16) 961 192 186386 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 16) 1153 192 (-118428) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 16) 961 384 67958 := join (a:=961) (n:=192) (m:=192) (z:=186386) (w:=(-118428)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 16) 1345 192 (-78555) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 16) 1537 192 187549 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 16) 1729 192 42158 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 16) 1537 384 229707 := join (a:=1537) (n:=192) (m:=192) (z:=187549) (w:=42158) s8_9 s9_10
private theorem s7_10 : Sum (candidate 16) 1345 576 151152 := join (a:=1345) (n:=192) (m:=384) (z:=(-78555)) (w:=229707) s7_8 s8_10
private theorem s5_10 : Sum (candidate 16) 961 960 219110 := join (a:=961) (n:=384) (m:=576) (z:=67958) (w:=151152) s5_7 s7_10
private theorem s0_10 : Sum (candidate 16) 1 1920 125010 := join (a:=1) (n:=960) (m:=960) (z:=(-94100)) (w:=219110) s0_5 s5_10
private theorem s10_11 : Sum (candidate 16) 1921 192 (-258608) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 16) 2113 192 (-15748) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 16) 1921 384 (-274356) := join (a:=1921) (n:=192) (m:=192) (z:=(-258608)) (w:=(-15748)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 16) 2305 192 157192 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 16) 2497 192 79083 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 16) 2689 192 35052 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 16) 2497 384 114135 := join (a:=2497) (n:=192) (m:=192) (z:=79083) (w:=35052) s13_14 s14_15
private theorem s12_15 : Sum (candidate 16) 2305 576 271327 := join (a:=2305) (n:=192) (m:=384) (z:=157192) (w:=114135) s12_13 s13_15
private theorem s10_15 : Sum (candidate 16) 1921 960 (-3029) := join (a:=1921) (n:=384) (m:=576) (z:=(-274356)) (w:=271327) s10_12 s12_15
private theorem s15_16 : Sum (candidate 16) 2881 192 (-49361) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 16) 3073 192 (-128522) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 16) 3265 192 (-65676) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 16) 3073 384 (-194198) := join (a:=3073) (n:=192) (m:=192) (z:=(-128522)) (w:=(-65676)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 16) 2881 576 (-243559) := join (a:=2881) (n:=192) (m:=384) (z:=(-49361)) (w:=(-194198)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 16) 3457 192 (-65590) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 16) 3649 192 61175 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 16) 3841 192 125580 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 16) 3649 384 186755 := join (a:=3649) (n:=192) (m:=192) (z:=61175) (w:=125580) s19_20 s20_21
private theorem s18_21 : Sum (candidate 16) 3457 576 121165 := join (a:=3457) (n:=192) (m:=384) (z:=(-65590)) (w:=186755) s18_19 s19_21
private theorem s15_21 : Sum (candidate 16) 2881 1152 (-122394) := join (a:=2881) (n:=576) (m:=576) (z:=(-243559)) (w:=121165) s15_18 s18_21
private theorem s10_21 : Sum (candidate 16) 1921 2112 (-125423) := join (a:=1921) (n:=960) (m:=1152) (z:=(-3029)) (w:=(-122394)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 16) 1 4032 (-413) := join (a:=1) (n:=1920) (m:=2112) (z:=125010) (w:=(-125423)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 16) 4033 192 116300 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 16) 4225 192 97023 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 16) 4033 384 213323 := join (a:=4033) (n:=192) (m:=192) (z:=116300) (w:=97023) s21_22 s22_23
private theorem s23_24 : Sum (candidate 16) 4417 192 18189 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 16) 4609 192 (-71598) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 16) 4801 192 (-187718) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 16) 4609 384 (-259316) := join (a:=4609) (n:=192) (m:=192) (z:=(-71598)) (w:=(-187718)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 16) 4417 576 (-241127) := join (a:=4417) (n:=192) (m:=384) (z:=18189) (w:=(-259316)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 16) 4033 960 (-27804) := join (a:=4033) (n:=384) (m:=576) (z:=213323) (w:=(-241127)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 16) 4993 192 (-139405) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 16) 5185 192 (-103037) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 16) 4993 384 (-242442) := join (a:=4993) (n:=192) (m:=192) (z:=(-139405)) (w:=(-103037)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 16) 5377 192 (-27595) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 16) 5569 192 27002 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 16) 5761 192 108525 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 16) 5569 384 135527 := join (a:=5569) (n:=192) (m:=192) (z:=27002) (w:=108525) s29_30 s30_31
private theorem s28_31 : Sum (candidate 16) 5377 576 107932 := join (a:=5377) (n:=192) (m:=384) (z:=(-27595)) (w:=135527) s28_29 s29_31
private theorem s26_31 : Sum (candidate 16) 4993 960 (-134510) := join (a:=4993) (n:=384) (m:=576) (z:=(-242442)) (w:=107932) s26_28 s28_31
private theorem s21_31 : Sum (candidate 16) 4033 1920 (-162314) := join (a:=4033) (n:=960) (m:=960) (z:=(-27804)) (w:=(-134510)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 16) 5953 192 199834 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 16) 6145 192 170334 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 16) 5953 384 370168 := join (a:=5953) (n:=192) (m:=192) (z:=199834) (w:=170334) s31_32 s32_33
private theorem s33_34 : Sum (candidate 16) 6337 192 61801 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 16) 6529 192 (-25947) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 16) 6721 192 (-64302) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 16) 6529 384 (-90249) := join (a:=6529) (n:=192) (m:=192) (z:=(-25947)) (w:=(-64302)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 16) 6337 576 (-28448) := join (a:=6337) (n:=192) (m:=384) (z:=61801) (w:=(-90249)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 16) 5953 960 341720 := join (a:=5953) (n:=384) (m:=576) (z:=370168) (w:=(-28448)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 16) 6913 192 (-96453) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 16) 7105 192 (-91964) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 16) 7297 192 20050 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 16) 7105 384 (-71914) := join (a:=7105) (n:=192) (m:=192) (z:=(-91964)) (w:=20050) s37_38 s38_39
private theorem s36_39 : Sum (candidate 16) 6913 576 (-168367) := join (a:=6913) (n:=192) (m:=384) (z:=(-96453)) (w:=(-71914)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 16) 7489 192 9378 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 16) 7681 192 (-17847) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 16) 7873 192 (-17853) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 16) 7681 384 (-35700) := join (a:=7681) (n:=192) (m:=192) (z:=(-17847)) (w:=(-17853)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 16) 7489 576 (-26322) := join (a:=7489) (n:=192) (m:=384) (z:=9378) (w:=(-35700)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 16) 6913 1152 (-194689) := join (a:=6913) (n:=576) (m:=576) (z:=(-168367)) (w:=(-26322)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 16) 5953 2112 147031 := join (a:=5953) (n:=960) (m:=1152) (z:=341720) (w:=(-194689)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 16) 4033 4032 (-15283) := join (a:=4033) (n:=1920) (m:=2112) (z:=(-162314)) (w:=147031) s21_31 s31_42
private theorem s0_42 : Sum (candidate 16) 1 8064 (-15696) := join (a:=1) (n:=4032) (m:=4032) (z:=(-413)) (w:=(-15283)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 16) 8065 192 (-45681) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 16) 8257 192 (-48319) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 16) 8065 384 (-94000) := join (a:=8065) (n:=192) (m:=192) (z:=(-45681)) (w:=(-48319)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 16) 8449 192 (-119276) := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 16) 8641 192 (-148913) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 16) 8833 192 (-50422) := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 16) 8641 384 (-199335) := join (a:=8641) (n:=192) (m:=192) (z:=(-148913)) (w:=(-50422)) s45_46 s46_47
private theorem s44_47 : Sum (candidate 16) 8449 576 (-318611) := join (a:=8449) (n:=192) (m:=384) (z:=(-119276)) (w:=(-199335)) s44_45 s45_47
private theorem s42_47 : Sum (candidate 16) 8065 960 (-412611) := join (a:=8065) (n:=384) (m:=576) (z:=(-94000)) (w:=(-318611)) s42_44 s44_47
private theorem s47_48 : Sum (candidate 16) 9025 192 79356 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 16) 9217 192 92570 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 16) 9025 384 171926 := join (a:=9025) (n:=192) (m:=192) (z:=79356) (w:=92570) s47_48 s48_49
private theorem s49_50 : Sum (candidate 16) 9409 192 155965 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 16) 9601 192 161306 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 16) 9793 192 58048 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 16) 9601 384 219354 := join (a:=9601) (n:=192) (m:=192) (z:=161306) (w:=58048) s50_51 s51_52
private theorem s49_52 : Sum (candidate 16) 9409 576 375319 := join (a:=9409) (n:=192) (m:=384) (z:=155965) (w:=219354) s49_50 s50_52
private theorem s47_52 : Sum (candidate 16) 9025 960 547245 := join (a:=9025) (n:=384) (m:=576) (z:=171926) (w:=375319) s47_49 s49_52
private theorem s42_52 : Sum (candidate 16) 8065 1920 134634 := join (a:=8065) (n:=960) (m:=960) (z:=(-412611)) (w:=547245) s42_47 s47_52
private theorem s52_53 : Sum (candidate 16) 9985 192 44277 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 16) 10177 192 38217 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 16) 9985 384 82494 := join (a:=9985) (n:=192) (m:=192) (z:=44277) (w:=38217) s52_53 s53_54
private theorem s54_55 : Sum (candidate 16) 10369 192 37438 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 16) 10561 192 88041 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 16) 10753 192 73808 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 16) 10561 384 161849 := join (a:=10561) (n:=192) (m:=192) (z:=88041) (w:=73808) s55_56 s56_57
private theorem s54_57 : Sum (candidate 16) 10369 576 199287 := join (a:=10369) (n:=192) (m:=384) (z:=37438) (w:=161849) s54_55 s55_57
private theorem s52_57 : Sum (candidate 16) 9985 960 281781 := join (a:=9985) (n:=384) (m:=576) (z:=82494) (w:=199287) s52_54 s54_57
private theorem s57_58 : Sum (candidate 16) 10945 192 41219 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 16) 11137 192 (-44077) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 16) 11329 192 (-96392) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 16) 11137 384 (-140469) := join (a:=11137) (n:=192) (m:=192) (z:=(-44077)) (w:=(-96392)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 16) 10945 576 (-99250) := join (a:=10945) (n:=192) (m:=384) (z:=41219) (w:=(-140469)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 16) 11521 192 (-128066) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 16) 11713 192 (-130569) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 16) 11905 192 (-96442) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 16) 11713 384 (-227011) := join (a:=11713) (n:=192) (m:=192) (z:=(-130569)) (w:=(-96442)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 16) 11521 576 (-355077) := join (a:=11521) (n:=192) (m:=384) (z:=(-128066)) (w:=(-227011)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 16) 10945 1152 (-454327) := join (a:=10945) (n:=576) (m:=576) (z:=(-99250)) (w:=(-355077)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 16) 9985 2112 (-172546) := join (a:=9985) (n:=960) (m:=1152) (z:=281781) (w:=(-454327)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 16) 8065 4032 (-37912) := join (a:=8065) (n:=1920) (m:=2112) (z:=134634) (w:=(-172546)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 16) 12097 192 (-87922) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 16) 12289 192 (-115803) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 16) 12097 384 (-203725) := join (a:=12097) (n:=192) (m:=192) (z:=(-87922)) (w:=(-115803)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 16) 12481 192 (-125484) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 16) 12673 192 (-66490) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 16) 12865 192 (-26845) := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 16) 12673 384 (-93335) := join (a:=12673) (n:=192) (m:=192) (z:=(-66490)) (w:=(-26845)) s66_67 s67_68
private theorem s65_68 : Sum (candidate 16) 12481 576 (-218819) := join (a:=12481) (n:=192) (m:=384) (z:=(-125484)) (w:=(-93335)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 16) 12097 960 (-422544) := join (a:=12097) (n:=384) (m:=576) (z:=(-203725)) (w:=(-218819)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 16) 13057 192 (-14104) := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 16) 13249 192 13165 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 16) 13441 192 46657 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 16) 13249 384 59822 := join (a:=13249) (n:=192) (m:=192) (z:=13165) (w:=46657) s69_70 s70_71
private theorem s68_71 : Sum (candidate 16) 13057 576 45718 := join (a:=13057) (n:=192) (m:=384) (z:=(-14104)) (w:=59822) s68_69 s69_71
private theorem s71_72 : Sum (candidate 16) 13633 192 81186 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 16) 13825 192 48749 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 16) 14017 192 66561 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 16) 13825 384 115310 := join (a:=13825) (n:=192) (m:=192) (z:=48749) (w:=66561) s72_73 s73_74
private theorem s71_74 : Sum (candidate 16) 13633 576 196496 := join (a:=13633) (n:=192) (m:=384) (z:=81186) (w:=115310) s71_72 s72_74
private theorem s68_74 : Sum (candidate 16) 13057 1152 242214 := join (a:=13057) (n:=576) (m:=576) (z:=45718) (w:=196496) s68_71 s71_74
private theorem s63_74 : Sum (candidate 16) 12097 2112 (-180330) := join (a:=12097) (n:=960) (m:=1152) (z:=(-422544)) (w:=242214) s63_68 s68_74
private theorem s74_75 : Sum (candidate 16) 14209 192 104312 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 16) 14401 192 83204 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 16) 14209 384 187516 := join (a:=14209) (n:=192) (m:=192) (z:=104312) (w:=83204) s74_75 s75_76
private theorem s76_77 : Sum (candidate 16) 14593 192 40655 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 16) 14785 192 48051 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 16) 14977 192 50554 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 16) 14785 384 98605 := join (a:=14785) (n:=192) (m:=192) (z:=48051) (w:=50554) s77_78 s78_79
private theorem s76_79 : Sum (candidate 16) 14593 576 139260 := join (a:=14593) (n:=192) (m:=384) (z:=40655) (w:=98605) s76_77 s77_79
private theorem s74_79 : Sum (candidate 16) 14209 960 326776 := join (a:=14209) (n:=384) (m:=576) (z:=187516) (w:=139260) s74_76 s76_79
private theorem s79_80 : Sum (candidate 16) 15169 192 20580 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 16) 15361 192 38221 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 16) 15553 192 29700 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 16) 15361 384 67921 := join (a:=15361) (n:=192) (m:=192) (z:=38221) (w:=29700) s80_81 s81_82
private theorem s79_82 : Sum (candidate 16) 15169 576 88501 := join (a:=15169) (n:=192) (m:=384) (z:=20580) (w:=67921) s79_80 s80_82
private theorem s82_83 : Sum (candidate 16) 15745 192 7926 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 16) 15937 192 31161 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 16) 16129 192 27545 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 16) 15937 384 58706 := join (a:=15937) (n:=192) (m:=192) (z:=31161) (w:=27545) s83_84 s84_85
private theorem s82_85 : Sum (candidate 16) 15745 576 66632 := join (a:=15745) (n:=192) (m:=384) (z:=7926) (w:=58706) s82_83 s83_85
private theorem s79_85 : Sum (candidate 16) 15169 1152 155133 := join (a:=15169) (n:=576) (m:=576) (z:=88501) (w:=66632) s79_82 s82_85
private theorem s74_85 : Sum (candidate 16) 14209 2112 481909 := join (a:=14209) (n:=960) (m:=1152) (z:=326776) (w:=155133) s74_79 s79_85
private theorem s63_85 : Sum (candidate 16) 12097 4224 301579 := join (a:=12097) (n:=2112) (m:=2112) (z:=(-180330)) (w:=481909) s63_74 s74_85
private theorem s42_85 : Sum (candidate 16) 8065 8256 263667 := join (a:=8065) (n:=4032) (m:=4224) (z:=(-37912)) (w:=301579) s42_63 s63_85
private theorem s0_85 : Sum (candidate 16) 1 16320 247971 := join (a:=1) (n:=8064) (m:=8256) (z:=(-15696)) (w:=263667) s0_42 s42_85
private theorem s85_86 : Sum (candidate 16) 16321 192 26787 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 16) 16513 192 1872 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 16) 16321 384 28659 := join (a:=16321) (n:=192) (m:=192) (z:=26787) (w:=1872) s85_86 s86_87
private theorem s87_88 : Sum (candidate 16) 16705 192 (-14543) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 16) 16897 192 20352 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 16) 17089 192 8092 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 16) 16897 384 28444 := join (a:=16897) (n:=192) (m:=192) (z:=20352) (w:=8092) s88_89 s89_90
private theorem s87_90 : Sum (candidate 16) 16705 576 13901 := join (a:=16705) (n:=192) (m:=384) (z:=(-14543)) (w:=28444) s87_88 s88_90
private theorem s85_90 : Sum (candidate 16) 16321 960 42560 := join (a:=16321) (n:=384) (m:=576) (z:=28659) (w:=13901) s85_87 s87_90
private theorem s90_91 : Sum (candidate 16) 17281 192 29806 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 16) 17473 192 35907 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 16) 17281 384 65713 := join (a:=17281) (n:=192) (m:=192) (z:=29806) (w:=35907) s90_91 s91_92
private theorem s92_93 : Sum (candidate 16) 17665 192 (-12688) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 16) 17857 192 (-67227) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 16) 18049 192 (-91744) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 16) 17857 384 (-158971) := join (a:=17857) (n:=192) (m:=192) (z:=(-67227)) (w:=(-91744)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 16) 17665 576 (-171659) := join (a:=17665) (n:=192) (m:=384) (z:=(-12688)) (w:=(-158971)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 16) 17281 960 (-105946) := join (a:=17281) (n:=384) (m:=576) (z:=65713) (w:=(-171659)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 16) 16321 1920 (-63386) := join (a:=16321) (n:=960) (m:=960) (z:=42560) (w:=(-105946)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 16) 18241 192 (-63158) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 16) 18433 192 (-56818) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 16) 18241 384 (-119976) := join (a:=18241) (n:=192) (m:=192) (z:=(-63158)) (w:=(-56818)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 16) 18625 192 (-70759) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 16) 18817 192 (-104512) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 16) 19009 192 (-111951) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 16) 18817 384 (-216463) := join (a:=18817) (n:=192) (m:=192) (z:=(-104512)) (w:=(-111951)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 16) 18625 576 (-287222) := join (a:=18625) (n:=192) (m:=384) (z:=(-70759)) (w:=(-216463)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 16) 18241 960 (-407198) := join (a:=18241) (n:=384) (m:=576) (z:=(-119976)) (w:=(-287222)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 16) 19201 192 (-121333) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 16) 19393 192 (-93511) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 16) 19585 192 (-41678) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 16) 19393 384 (-135189) := join (a:=19393) (n:=192) (m:=192) (z:=(-93511)) (w:=(-41678)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 16) 19201 576 (-256522) := join (a:=19201) (n:=192) (m:=384) (z:=(-121333)) (w:=(-135189)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 16) 19777 192 (-9496) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 16) 19969 192 21817 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 16) 20161 192 44506 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 16) 19969 384 66323 := join (a:=19969) (n:=192) (m:=192) (z:=21817) (w:=44506) s104_105 s105_106
private theorem s103_106 : Sum (candidate 16) 19777 576 56827 := join (a:=19777) (n:=192) (m:=384) (z:=(-9496)) (w:=66323) s103_104 s104_106
private theorem s100_106 : Sum (candidate 16) 19201 1152 (-199695) := join (a:=19201) (n:=576) (m:=576) (z:=(-256522)) (w:=56827) s100_103 s103_106
private theorem s95_106 : Sum (candidate 16) 18241 2112 (-606893) := join (a:=18241) (n:=960) (m:=1152) (z:=(-407198)) (w:=(-199695)) s95_100 s100_106
private theorem s85_106 : Sum (candidate 16) 16321 4032 (-670279) := join (a:=16321) (n:=1920) (m:=2112) (z:=(-63386)) (w:=(-606893)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 16) 20353 192 70101 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 16) 20545 192 52960 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 16) 20353 384 123061 := join (a:=20353) (n:=192) (m:=192) (z:=70101) (w:=52960) s106_107 s107_108
private theorem s108_109 : Sum (candidate 16) 20737 192 27221 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 16) 20929 192 8215 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 16) 21121 192 1772 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 16) 20929 384 9987 := join (a:=20929) (n:=192) (m:=192) (z:=8215) (w:=1772) s109_110 s110_111
private theorem s108_111 : Sum (candidate 16) 20737 576 37208 := join (a:=20737) (n:=192) (m:=384) (z:=27221) (w:=9987) s108_109 s109_111
private theorem s106_111 : Sum (candidate 16) 20353 960 160269 := join (a:=20353) (n:=384) (m:=576) (z:=123061) (w:=37208) s106_108 s108_111
private theorem s111_112 : Sum (candidate 16) 21313 192 51 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 16) 21505 192 (-15511) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 16) 21697 192 (-36330) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 16) 21505 384 (-51841) := join (a:=21505) (n:=192) (m:=192) (z:=(-15511)) (w:=(-36330)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 16) 21313 576 (-51790) := join (a:=21313) (n:=192) (m:=384) (z:=51) (w:=(-51841)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 16) 21889 192 (-38055) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 16) 22081 192 9664 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 16) 22273 192 37665 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 16) 22081 384 47329 := join (a:=22081) (n:=192) (m:=192) (z:=9664) (w:=37665) s115_116 s116_117
private theorem s114_117 : Sum (candidate 16) 21889 576 9274 := join (a:=21889) (n:=192) (m:=384) (z:=(-38055)) (w:=47329) s114_115 s115_117
private theorem s111_117 : Sum (candidate 16) 21313 1152 (-42516) := join (a:=21313) (n:=576) (m:=576) (z:=(-51790)) (w:=9274) s111_114 s114_117
private theorem s106_117 : Sum (candidate 16) 20353 2112 117753 := join (a:=20353) (n:=960) (m:=1152) (z:=160269) (w:=(-42516)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 16) 22465 192 30596 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 16) 22657 192 17068 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 16) 22465 384 47664 := join (a:=22465) (n:=192) (m:=192) (z:=30596) (w:=17068) s117_118 s118_119
private theorem s119_120 : Sum (candidate 16) 22849 192 (-4077) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 16) 23041 192 9273 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 16) 23233 192 18077 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 16) 23041 384 27350 := join (a:=23041) (n:=192) (m:=192) (z:=9273) (w:=18077) s120_121 s121_122
private theorem s119_122 : Sum (candidate 16) 22849 576 23273 := join (a:=22849) (n:=192) (m:=384) (z:=(-4077)) (w:=27350) s119_120 s120_122
private theorem s117_122 : Sum (candidate 16) 22465 960 70937 := join (a:=22465) (n:=384) (m:=576) (z:=47664) (w:=23273) s117_119 s119_122
private theorem s122_123 : Sum (candidate 16) 23425 192 13100 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 16) 23617 192 39573 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 16) 23809 192 35930 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 16) 23617 384 75503 := join (a:=23617) (n:=192) (m:=192) (z:=39573) (w:=35930) s123_124 s124_125
private theorem s122_125 : Sum (candidate 16) 23425 576 88603 := join (a:=23425) (n:=192) (m:=384) (z:=13100) (w:=75503) s122_123 s123_125
private theorem s125_126 : Sum (candidate 16) 24001 192 37696 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 16) 24193 192 49523 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 16) 24385 192 68314 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 16) 24193 384 117837 := join (a:=24193) (n:=192) (m:=192) (z:=49523) (w:=68314) s126_127 s127_128
private theorem s125_128 : Sum (candidate 16) 24001 576 155533 := join (a:=24001) (n:=192) (m:=384) (z:=37696) (w:=117837) s125_126 s126_128
private theorem s122_128 : Sum (candidate 16) 23425 1152 244136 := join (a:=23425) (n:=576) (m:=576) (z:=88603) (w:=155533) s122_125 s125_128
private theorem s117_128 : Sum (candidate 16) 22465 2112 315073 := join (a:=22465) (n:=960) (m:=1152) (z:=70937) (w:=244136) s117_122 s122_128
private theorem s106_128 : Sum (candidate 16) 20353 4224 432826 := join (a:=20353) (n:=2112) (m:=2112) (z:=117753) (w:=315073) s106_117 s117_128
private theorem s85_128 : Sum (candidate 16) 16321 8256 (-237453) := join (a:=16321) (n:=4032) (m:=4224) (z:=(-670279)) (w:=432826) s85_106 s106_128
private theorem s128_129 : Sum (candidate 16) 24577 192 74025 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 16) 24769 192 63935 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 16) 24577 384 137960 := join (a:=24577) (n:=192) (m:=192) (z:=74025) (w:=63935) s128_129 s129_130
private theorem s130_131 : Sum (candidate 16) 24961 192 61560 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 16) 25153 192 62754 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 16) 25345 192 62893 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 16) 25153 384 125647 := join (a:=25153) (n:=192) (m:=192) (z:=62754) (w:=62893) s131_132 s132_133
private theorem s130_133 : Sum (candidate 16) 24961 576 187207 := join (a:=24961) (n:=192) (m:=384) (z:=61560) (w:=125647) s130_131 s131_133
private theorem s128_133 : Sum (candidate 16) 24577 960 325167 := join (a:=24577) (n:=384) (m:=576) (z:=137960) (w:=187207) s128_130 s130_133
private theorem s133_134 : Sum (candidate 16) 25537 192 66369 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 16) 25729 192 53304 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 16) 25537 384 119673 := join (a:=25537) (n:=192) (m:=192) (z:=66369) (w:=53304) s133_134 s134_135
private theorem s135_136 : Sum (candidate 16) 25921 192 59366 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 16) 26113 192 59876 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 16) 26305 192 45274 := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 16) 26113 384 105150 := join (a:=26113) (n:=192) (m:=192) (z:=59876) (w:=45274) s136_137 s137_138
private theorem s135_138 : Sum (candidate 16) 25921 576 164516 := join (a:=25921) (n:=192) (m:=384) (z:=59366) (w:=105150) s135_136 s136_138
private theorem s133_138 : Sum (candidate 16) 25537 960 284189 := join (a:=25537) (n:=384) (m:=576) (z:=119673) (w:=164516) s133_135 s135_138
private theorem s128_138 : Sum (candidate 16) 24577 1920 609356 := join (a:=24577) (n:=960) (m:=960) (z:=325167) (w:=284189) s128_133 s133_138
private theorem s138_139 : Sum (candidate 16) 26497 192 25257 := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 16) 26689 192 9103 := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 16) 26497 384 34360 := join (a:=26497) (n:=192) (m:=192) (z:=25257) (w:=9103) s138_139 s139_140
private theorem s140_141 : Sum (candidate 16) 26881 192 (-28270) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 16) 27073 192 (-38893) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 16) 27265 192 (-43728) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 16) 27073 384 (-82621) := join (a:=27073) (n:=192) (m:=192) (z:=(-38893)) (w:=(-43728)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 16) 26881 576 (-110891) := join (a:=26881) (n:=192) (m:=384) (z:=(-28270)) (w:=(-82621)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 16) 26497 960 (-76531) := join (a:=26497) (n:=384) (m:=576) (z:=34360) (w:=(-110891)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 16) 27457 192 (-38561) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 16) 27649 192 (-38608) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 16) 27841 192 (-27874) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 16) 27649 384 (-66482) := join (a:=27649) (n:=192) (m:=192) (z:=(-38608)) (w:=(-27874)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 16) 27457 576 (-105043) := join (a:=27457) (n:=192) (m:=384) (z:=(-38561)) (w:=(-66482)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 16) 28033 192 (-14094) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 16) 28225 192 (-45556) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 16) 28417 192 (-55724) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 16) 28225 384 (-101280) := join (a:=28225) (n:=192) (m:=192) (z:=(-45556)) (w:=(-55724)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 16) 28033 576 (-115374) := join (a:=28033) (n:=192) (m:=384) (z:=(-14094)) (w:=(-101280)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 16) 27457 1152 (-220417) := join (a:=27457) (n:=576) (m:=576) (z:=(-105043)) (w:=(-115374)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 16) 26497 2112 (-296948) := join (a:=26497) (n:=960) (m:=1152) (z:=(-76531)) (w:=(-220417)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 16) 24577 4032 312408 := join (a:=24577) (n:=1920) (m:=2112) (z:=609356) (w:=(-296948)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 16) 28609 192 (-63275) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 16) 28801 192 (-80018) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 16) 28609 384 (-143293) := join (a:=28609) (n:=192) (m:=192) (z:=(-63275)) (w:=(-80018)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 16) 28993 192 (-78056) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 16) 29185 192 (-79015) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 16) 29377 192 (-78555) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 16) 29185 384 (-157570) := join (a:=29185) (n:=192) (m:=192) (z:=(-79015)) (w:=(-78555)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 16) 28993 576 (-235626) := join (a:=28993) (n:=192) (m:=384) (z:=(-78056)) (w:=(-157570)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 16) 28609 960 (-378919) := join (a:=28609) (n:=384) (m:=576) (z:=(-143293)) (w:=(-235626)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 16) 29569 192 (-84560) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 16) 29761 192 (-67201) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 16) 29953 192 (-60680) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 16) 29761 384 (-127881) := join (a:=29761) (n:=192) (m:=192) (z:=(-67201)) (w:=(-60680)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 16) 29569 576 (-212441) := join (a:=29569) (n:=192) (m:=384) (z:=(-84560)) (w:=(-127881)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 16) 30145 192 (-58370) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 16) 30337 192 (-53084) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 16) 30529 192 (-64156) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 16) 30337 384 (-117240) := join (a:=30337) (n:=192) (m:=192) (z:=(-53084)) (w:=(-64156)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 16) 30145 576 (-175610) := join (a:=30145) (n:=192) (m:=384) (z:=(-58370)) (w:=(-117240)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 16) 29569 1152 (-388051) := join (a:=29569) (n:=576) (m:=576) (z:=(-212441)) (w:=(-175610)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 16) 28609 2112 (-766970) := join (a:=28609) (n:=960) (m:=1152) (z:=(-378919)) (w:=(-388051)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 16) 30721 192 (-67152) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 16) 30913 192 (-64326) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 16) 30721 384 (-131478) := join (a:=30721) (n:=192) (m:=192) (z:=(-67152)) (w:=(-64326)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 16) 31105 192 (-51624) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 16) 31297 192 (-49352) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 16) 31489 192 (-37223) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 16) 31297 384 (-86575) := join (a:=31297) (n:=192) (m:=192) (z:=(-49352)) (w:=(-37223)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 16) 31105 576 (-138199) := join (a:=31105) (n:=192) (m:=384) (z:=(-51624)) (w:=(-86575)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 16) 30721 960 (-269677) := join (a:=30721) (n:=384) (m:=576) (z:=(-131478)) (w:=(-138199)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 16) 31681 192 (-51537) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 16) 31873 192 (-50546) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 16) 32065 192 (-40701) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 16) 31873 384 (-91247) := join (a:=31873) (n:=192) (m:=192) (z:=(-50546)) (w:=(-40701)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 16) 31681 576 (-142784) := join (a:=31681) (n:=192) (m:=384) (z:=(-51537)) (w:=(-91247)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 16) 32257 192 (-42334) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 16) 32449 192 (-28516) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 16) 32641 128 (-1229) := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 16) 32449 320 (-29745) := join (a:=32449) (n:=192) (m:=128) (z:=(-28516)) (w:=(-1229)) s169_170 s170_171
private theorem s168_171 : Sum (candidate 16) 32257 512 (-72079) := join (a:=32257) (n:=192) (m:=320) (z:=(-42334)) (w:=(-29745)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 16) 31681 1088 (-214863) := join (a:=31681) (n:=576) (m:=512) (z:=(-142784)) (w:=(-72079)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 16) 30721 2048 (-484540) := join (a:=30721) (n:=960) (m:=1088) (z:=(-269677)) (w:=(-214863)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 16) 28609 4160 (-1251510) := join (a:=28609) (n:=2112) (m:=2048) (z:=(-766970)) (w:=(-484540)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 16) 24577 8192 (-939102) := join (a:=24577) (n:=4032) (m:=4160) (z:=312408) (w:=(-1251510)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 16) 16321 16448 (-1176555) := join (a:=16321) (n:=8256) (m:=8192) (z:=(-237453)) (w:=(-939102)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 16) 1 32768 (-928584) := join (a:=1) (n:=16320) (m:=16448) (z:=247971) (w:=(-1176555)) s0_85 s85_171
public theorem bound : Sum (candidate 16) 1 32768 (-928584) := s0_171
end ButheNumeric.Rect.RectHead16Part00
