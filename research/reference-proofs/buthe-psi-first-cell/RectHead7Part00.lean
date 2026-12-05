module
public import RectOps
namespace ButheNumeric.Rect.RectHead7Part00
private theorem s0_1 : Sum (candidate 7) 1 192 58633 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 7) 193 192 (-119723) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 7) 1 384 (-61090) := join (a:=1) (n:=192) (m:=192) (z:=58633) (w:=(-119723)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 7) 385 192 (-30730) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 7) 577 192 138069 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 7) 769 192 (-39326) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 7) 577 384 98743 := join (a:=577) (n:=192) (m:=192) (z:=138069) (w:=(-39326)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 7) 385 576 68013 := join (a:=385) (n:=192) (m:=384) (z:=(-30730)) (w:=98743) s2_3 s3_5
private theorem s0_5 : Sum (candidate 7) 1 960 6923 := join (a:=1) (n:=384) (m:=576) (z:=(-61090)) (w:=68013) s0_2 s2_5
private theorem s5_6 : Sum (candidate 7) 961 192 46153 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 7) 1153 192 (-249796) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 7) 961 384 (-203643) := join (a:=961) (n:=192) (m:=192) (z:=46153) (w:=(-249796)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 7) 1345 192 189349 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 7) 1537 192 179219 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 7) 1729 192 (-151895) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 7) 1537 384 27324 := join (a:=1537) (n:=192) (m:=192) (z:=179219) (w:=(-151895)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 7) 1345 576 216673 := join (a:=1345) (n:=192) (m:=384) (z:=189349) (w:=27324) s7_8 s8_10
private theorem s5_10 : Sum (candidate 7) 961 960 13030 := join (a:=961) (n:=384) (m:=576) (z:=(-203643)) (w:=216673) s5_7 s7_10
private theorem s0_10 : Sum (candidate 7) 1 1920 19953 := join (a:=1) (n:=960) (m:=960) (z:=6923) (w:=13030) s0_5 s5_10
private theorem s10_11 : Sum (candidate 7) 1921 192 (-326630) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 7) 2113 192 253700 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 7) 1921 384 (-72930) := join (a:=1921) (n:=192) (m:=192) (z:=(-326630)) (w:=253700) s10_11 s11_12
private theorem s12_13 : Sum (candidate 7) 2305 192 175404 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 7) 2497 192 89161 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 7) 2689 192 (-158641) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 7) 2497 384 (-69480) := join (a:=2497) (n:=192) (m:=192) (z:=89161) (w:=(-158641)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 7) 2305 576 105924 := join (a:=2305) (n:=192) (m:=384) (z:=175404) (w:=(-69480)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 7) 1921 960 32994 := join (a:=1921) (n:=384) (m:=576) (z:=(-72930)) (w:=105924) s10_12 s12_15
private theorem s15_16 : Sum (candidate 7) 2881 192 (-113802) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 7) 3073 192 (-81489) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 7) 3265 192 (-44408) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 7) 3073 384 (-125897) := join (a:=3073) (n:=192) (m:=192) (z:=(-81489)) (w:=(-44408)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 7) 2881 576 (-239699) := join (a:=2881) (n:=192) (m:=384) (z:=(-113802)) (w:=(-125897)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 7) 3457 192 (-128561) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 7) 3649 192 293784 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 7) 3841 192 370807 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 7) 3649 384 664591 := join (a:=3649) (n:=192) (m:=192) (z:=293784) (w:=370807) s19_20 s20_21
private theorem s18_21 : Sum (candidate 7) 3457 576 536030 := join (a:=3457) (n:=192) (m:=384) (z:=(-128561)) (w:=664591) s18_19 s19_21
private theorem s15_21 : Sum (candidate 7) 2881 1152 296331 := join (a:=2881) (n:=576) (m:=576) (z:=(-239699)) (w:=536030) s15_18 s18_21
private theorem s10_21 : Sum (candidate 7) 1921 2112 329325 := join (a:=1921) (n:=960) (m:=1152) (z:=32994) (w:=296331) s10_15 s15_21
private theorem s0_21 : Sum (candidate 7) 1 4032 349278 := join (a:=1) (n:=1920) (m:=2112) (z:=19953) (w:=329325) s0_10 s10_21
private theorem s21_22 : Sum (candidate 7) 4033 192 154923 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 7) 4225 192 (-259307) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 7) 4033 384 (-104384) := join (a:=4033) (n:=192) (m:=192) (z:=154923) (w:=(-259307)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 7) 4417 192 (-242001) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 7) 4609 192 (-307667) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 7) 4801 192 (-26078) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 7) 4609 384 (-333745) := join (a:=4609) (n:=192) (m:=192) (z:=(-307667)) (w:=(-26078)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 7) 4417 576 (-575746) := join (a:=4417) (n:=192) (m:=384) (z:=(-242001)) (w:=(-333745)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 7) 4033 960 (-680130) := join (a:=4033) (n:=384) (m:=576) (z:=(-104384)) (w:=(-575746)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 7) 4993 192 (-20409) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 7) 5185 192 44032 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 7) 4993 384 23623 := join (a:=4993) (n:=192) (m:=192) (z:=(-20409)) (w:=44032) s26_27 s27_28
private theorem s28_29 : Sum (candidate 7) 5377 192 199100 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 7) 5569 192 153759 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 7) 5761 192 66663 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 7) 5569 384 220422 := join (a:=5569) (n:=192) (m:=192) (z:=153759) (w:=66663) s29_30 s30_31
private theorem s28_31 : Sum (candidate 7) 5377 576 419522 := join (a:=5377) (n:=192) (m:=384) (z:=199100) (w:=220422) s28_29 s29_31
private theorem s26_31 : Sum (candidate 7) 4993 960 443145 := join (a:=4993) (n:=384) (m:=576) (z:=23623) (w:=419522) s26_28 s28_31
private theorem s21_31 : Sum (candidate 7) 4033 1920 (-236985) := join (a:=4033) (n:=960) (m:=960) (z:=(-680130)) (w:=443145) s21_26 s26_31
private theorem s31_32 : Sum (candidate 7) 5953 192 84314 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 7) 6145 192 44303 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 7) 5953 384 128617 := join (a:=5953) (n:=192) (m:=192) (z:=84314) (w:=44303) s31_32 s32_33
private theorem s33_34 : Sum (candidate 7) 6337 192 45168 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 7) 6529 192 20400 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 7) 6721 192 (-62188) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 7) 6529 384 (-41788) := join (a:=6529) (n:=192) (m:=192) (z:=20400) (w:=(-62188)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 7) 6337 576 3380 := join (a:=6337) (n:=192) (m:=384) (z:=45168) (w:=(-41788)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 7) 5953 960 131997 := join (a:=5953) (n:=384) (m:=576) (z:=128617) (w:=3380) s31_33 s33_36
private theorem s36_37 : Sum (candidate 7) 6913 192 (-142673) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 7) 7105 192 (-133863) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 7) 7297 192 (-107218) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 7) 7105 384 (-241081) := join (a:=7105) (n:=192) (m:=192) (z:=(-133863)) (w:=(-107218)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 7) 6913 576 (-383754) := join (a:=6913) (n:=192) (m:=384) (z:=(-142673)) (w:=(-241081)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 7) 7489 192 (-52962) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 7) 7681 192 (-73615) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 7) 7873 192 (-95873) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 7) 7681 384 (-169488) := join (a:=7681) (n:=192) (m:=192) (z:=(-73615)) (w:=(-95873)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 7) 7489 576 (-222450) := join (a:=7489) (n:=192) (m:=384) (z:=(-52962)) (w:=(-169488)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 7) 6913 1152 (-606204) := join (a:=6913) (n:=576) (m:=576) (z:=(-383754)) (w:=(-222450)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 7) 5953 2112 (-474207) := join (a:=5953) (n:=960) (m:=1152) (z:=131997) (w:=(-606204)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 7) 4033 4032 (-711192) := join (a:=4033) (n:=1920) (m:=2112) (z:=(-236985)) (w:=(-474207)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 7) 1 8064 (-361914) := join (a:=1) (n:=4032) (m:=4032) (z:=349278) (w:=(-711192)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 7) 8065 192 (-73712) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 7) 8257 192 (-28787) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 7) 8065 384 (-102499) := join (a:=8065) (n:=192) (m:=192) (z:=(-73712)) (w:=(-28787)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 7) 8449 192 71869 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 7) 8641 192 141650 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 7) 8833 192 147222 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 7) 8641 384 288872 := join (a:=8641) (n:=192) (m:=192) (z:=141650) (w:=147222) s45_46 s46_47
private theorem s44_47 : Sum (candidate 7) 8449 576 360741 := join (a:=8449) (n:=192) (m:=384) (z:=71869) (w:=288872) s44_45 s45_47
private theorem s42_47 : Sum (candidate 7) 8065 960 258242 := join (a:=8065) (n:=384) (m:=576) (z:=(-102499)) (w:=360741) s42_44 s44_47
private theorem s47_48 : Sum (candidate 7) 9025 192 100891 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 7) 9217 192 130465 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 7) 9025 384 231356 := join (a:=9025) (n:=192) (m:=192) (z:=100891) (w:=130465) s47_48 s48_49
private theorem s49_50 : Sum (candidate 7) 9409 192 112670 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 7) 9601 192 94473 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 7) 9793 192 64411 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 7) 9601 384 158884 := join (a:=9601) (n:=192) (m:=192) (z:=94473) (w:=64411) s50_51 s51_52
private theorem s49_52 : Sum (candidate 7) 9409 576 271554 := join (a:=9409) (n:=192) (m:=384) (z:=112670) (w:=158884) s49_50 s50_52
private theorem s47_52 : Sum (candidate 7) 9025 960 502910 := join (a:=9025) (n:=384) (m:=576) (z:=231356) (w:=271554) s47_49 s49_52
private theorem s42_52 : Sum (candidate 7) 8065 1920 761152 := join (a:=8065) (n:=960) (m:=960) (z:=258242) (w:=502910) s42_47 s47_52
private theorem s52_53 : Sum (candidate 7) 9985 192 133427 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 7) 10177 192 4310 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 7) 9985 384 137737 := join (a:=9985) (n:=192) (m:=192) (z:=133427) (w:=4310) s52_53 s53_54
private theorem s54_55 : Sum (candidate 7) 10369 192 (-1242) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 7) 10561 192 (-28608) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 7) 10753 192 (-116198) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 7) 10561 384 (-144806) := join (a:=10561) (n:=192) (m:=192) (z:=(-28608)) (w:=(-116198)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 7) 10369 576 (-146048) := join (a:=10369) (n:=192) (m:=384) (z:=(-1242)) (w:=(-144806)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 7) 9985 960 (-8311) := join (a:=9985) (n:=384) (m:=576) (z:=137737) (w:=(-146048)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 7) 10945 192 (-218560) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 7) 11137 192 (-170680) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 7) 11329 192 (-179099) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 7) 11137 384 (-349779) := join (a:=11137) (n:=192) (m:=192) (z:=(-170680)) (w:=(-179099)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 7) 10945 576 (-568339) := join (a:=10945) (n:=192) (m:=384) (z:=(-218560)) (w:=(-349779)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 7) 11521 192 (-125403) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 7) 11713 192 (-108615) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 7) 11905 192 (-87490) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 7) 11713 384 (-196105) := join (a:=11713) (n:=192) (m:=192) (z:=(-108615)) (w:=(-87490)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 7) 11521 576 (-321508) := join (a:=11521) (n:=192) (m:=384) (z:=(-125403)) (w:=(-196105)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 7) 10945 1152 (-889847) := join (a:=10945) (n:=576) (m:=576) (z:=(-568339)) (w:=(-321508)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 7) 9985 2112 (-898158) := join (a:=9985) (n:=960) (m:=1152) (z:=(-8311)) (w:=(-889847)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 7) 8065 4032 (-137006) := join (a:=8065) (n:=1920) (m:=2112) (z:=761152) (w:=(-898158)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 7) 12097 192 (-120174) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 7) 12289 192 (-42979) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 7) 12097 384 (-163153) := join (a:=12097) (n:=192) (m:=192) (z:=(-120174)) (w:=(-42979)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 7) 12481 192 (-19735) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 7) 12673 192 (-15140) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 7) 12865 192 30070 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 7) 12673 384 14930 := join (a:=12673) (n:=192) (m:=192) (z:=(-15140)) (w:=30070) s66_67 s67_68
private theorem s65_68 : Sum (candidate 7) 12481 576 (-4805) := join (a:=12481) (n:=192) (m:=384) (z:=(-19735)) (w:=14930) s65_66 s66_68
private theorem s63_68 : Sum (candidate 7) 12097 960 (-167958) := join (a:=12097) (n:=384) (m:=576) (z:=(-163153)) (w:=(-4805)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 7) 13057 192 84164 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 7) 13249 192 84792 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 7) 13441 192 148822 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 7) 13249 384 233614 := join (a:=13249) (n:=192) (m:=192) (z:=84792) (w:=148822) s69_70 s70_71
private theorem s68_71 : Sum (candidate 7) 13057 576 317778 := join (a:=13057) (n:=192) (m:=384) (z:=84164) (w:=233614) s68_69 s69_71
private theorem s71_72 : Sum (candidate 7) 13633 192 195736 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 7) 13825 192 206720 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 7) 14017 192 177743 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 7) 13825 384 384463 := join (a:=13825) (n:=192) (m:=192) (z:=206720) (w:=177743) s72_73 s73_74
private theorem s71_74 : Sum (candidate 7) 13633 576 580199 := join (a:=13633) (n:=192) (m:=384) (z:=195736) (w:=384463) s71_72 s72_74
private theorem s68_74 : Sum (candidate 7) 13057 1152 897977 := join (a:=13057) (n:=576) (m:=576) (z:=317778) (w:=580199) s68_71 s71_74
private theorem s63_74 : Sum (candidate 7) 12097 2112 730019 := join (a:=12097) (n:=960) (m:=1152) (z:=(-167958)) (w:=897977) s63_68 s68_74
private theorem s74_75 : Sum (candidate 7) 14209 192 181691 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 7) 14401 192 127557 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 7) 14209 384 309248 := join (a:=14209) (n:=192) (m:=192) (z:=181691) (w:=127557) s74_75 s75_76
private theorem s76_77 : Sum (candidate 7) 14593 192 55852 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 7) 14785 192 19983 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 7) 14977 192 1118 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 7) 14785 384 21101 := join (a:=14785) (n:=192) (m:=192) (z:=19983) (w:=1118) s77_78 s78_79
private theorem s76_79 : Sum (candidate 7) 14593 576 76953 := join (a:=14593) (n:=192) (m:=384) (z:=55852) (w:=21101) s76_77 s77_79
private theorem s74_79 : Sum (candidate 7) 14209 960 386201 := join (a:=14209) (n:=384) (m:=576) (z:=309248) (w:=76953) s74_76 s76_79
private theorem s79_80 : Sum (candidate 7) 15169 192 (-61997) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 7) 15361 192 (-67454) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 7) 15553 192 (-65035) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 7) 15361 384 (-132489) := join (a:=15361) (n:=192) (m:=192) (z:=(-67454)) (w:=(-65035)) s80_81 s81_82
private theorem s79_82 : Sum (candidate 7) 15169 576 (-194486) := join (a:=15169) (n:=192) (m:=384) (z:=(-61997)) (w:=(-132489)) s79_80 s80_82
private theorem s82_83 : Sum (candidate 7) 15745 192 (-61092) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 7) 15937 192 (-90894) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 7) 16129 192 (-141809) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 7) 15937 384 (-232703) := join (a:=15937) (n:=192) (m:=192) (z:=(-90894)) (w:=(-141809)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 7) 15745 576 (-293795) := join (a:=15745) (n:=192) (m:=384) (z:=(-61092)) (w:=(-232703)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 7) 15169 1152 (-488281) := join (a:=15169) (n:=576) (m:=576) (z:=(-194486)) (w:=(-293795)) s79_82 s82_85
private theorem s74_85 : Sum (candidate 7) 14209 2112 (-102080) := join (a:=14209) (n:=960) (m:=1152) (z:=386201) (w:=(-488281)) s74_79 s79_85
private theorem s63_85 : Sum (candidate 7) 12097 4224 627939 := join (a:=12097) (n:=2112) (m:=2112) (z:=730019) (w:=(-102080)) s63_74 s74_85
private theorem s42_85 : Sum (candidate 7) 8065 8256 490933 := join (a:=8065) (n:=4032) (m:=4224) (z:=(-137006)) (w:=627939) s42_63 s63_85
private theorem s0_85 : Sum (candidate 7) 1 16320 129019 := join (a:=1) (n:=8064) (m:=8256) (z:=(-361914)) (w:=490933) s0_42 s42_85
private theorem s85_86 : Sum (candidate 7) 16321 192 (-121287) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 7) 16513 192 (-27843) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 7) 16321 384 (-149130) := join (a:=16321) (n:=192) (m:=192) (z:=(-121287)) (w:=(-27843)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 7) 16705 192 38304 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 7) 16897 192 7826 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 7) 17089 192 (-8271) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 7) 16897 384 (-445) := join (a:=16897) (n:=192) (m:=192) (z:=7826) (w:=(-8271)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 7) 16705 576 37859 := join (a:=16705) (n:=192) (m:=384) (z:=38304) (w:=(-445)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 7) 16321 960 (-111271) := join (a:=16321) (n:=384) (m:=576) (z:=(-149130)) (w:=37859) s85_87 s87_90
private theorem s90_91 : Sum (candidate 7) 17281 192 5168 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 7) 17473 192 34919 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 7) 17281 384 40087 := join (a:=17281) (n:=192) (m:=192) (z:=5168) (w:=34919) s90_91 s91_92
private theorem s92_93 : Sum (candidate 7) 17665 192 (-28219) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 7) 17857 192 (-34932) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 7) 18049 192 (-27773) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 7) 17857 384 (-62705) := join (a:=17857) (n:=192) (m:=192) (z:=(-34932)) (w:=(-27773)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 7) 17665 576 (-90924) := join (a:=17665) (n:=192) (m:=384) (z:=(-28219)) (w:=(-62705)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 7) 17281 960 (-50837) := join (a:=17281) (n:=384) (m:=576) (z:=40087) (w:=(-90924)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 7) 16321 1920 (-162108) := join (a:=16321) (n:=960) (m:=960) (z:=(-111271)) (w:=(-50837)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 7) 18241 192 (-2552) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 7) 18433 192 (-46367) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 7) 18241 384 (-48919) := join (a:=18241) (n:=192) (m:=192) (z:=(-2552)) (w:=(-46367)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 7) 18625 192 (-50582) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 7) 18817 192 (-32208) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 7) 19009 192 (-38804) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 7) 18817 384 (-71012) := join (a:=18817) (n:=192) (m:=192) (z:=(-32208)) (w:=(-38804)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 7) 18625 576 (-121594) := join (a:=18625) (n:=192) (m:=384) (z:=(-50582)) (w:=(-71012)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 7) 18241 960 (-170513) := join (a:=18241) (n:=384) (m:=576) (z:=(-48919)) (w:=(-121594)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 7) 19201 192 (-97963) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 7) 19393 192 (-129073) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 7) 19585 192 (-108581) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 7) 19393 384 (-237654) := join (a:=19393) (n:=192) (m:=192) (z:=(-129073)) (w:=(-108581)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 7) 19201 576 (-335617) := join (a:=19201) (n:=192) (m:=384) (z:=(-97963)) (w:=(-237654)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 7) 19777 192 (-131621) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 7) 19969 192 (-170542) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 7) 20161 192 (-107725) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 7) 19969 384 (-278267) := join (a:=19969) (n:=192) (m:=192) (z:=(-170542)) (w:=(-107725)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 7) 19777 576 (-409888) := join (a:=19777) (n:=192) (m:=384) (z:=(-131621)) (w:=(-278267)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 7) 19201 1152 (-745505) := join (a:=19201) (n:=576) (m:=576) (z:=(-335617)) (w:=(-409888)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 7) 18241 2112 (-916018) := join (a:=18241) (n:=960) (m:=1152) (z:=(-170513)) (w:=(-745505)) s95_100 s100_106
private theorem s85_106 : Sum (candidate 7) 16321 4032 (-1078126) := join (a:=16321) (n:=1920) (m:=2112) (z:=(-162108)) (w:=(-916018)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 7) 20353 192 (-39872) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 7) 20545 192 37561 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 7) 20353 384 (-2311) := join (a:=20353) (n:=192) (m:=192) (z:=(-39872)) (w:=37561) s106_107 s107_108
private theorem s108_109 : Sum (candidate 7) 20737 192 82038 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 7) 20929 192 90504 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 7) 21121 192 84782 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 7) 20929 384 175286 := join (a:=20929) (n:=192) (m:=192) (z:=90504) (w:=84782) s109_110 s110_111
private theorem s108_111 : Sum (candidate 7) 20737 576 257324 := join (a:=20737) (n:=192) (m:=384) (z:=82038) (w:=175286) s108_109 s109_111
private theorem s106_111 : Sum (candidate 7) 20353 960 255013 := join (a:=20353) (n:=384) (m:=576) (z:=(-2311)) (w:=257324) s106_108 s108_111
private theorem s111_112 : Sum (candidate 7) 21313 192 106853 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 7) 21505 192 135340 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 7) 21697 192 172344 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 7) 21505 384 307684 := join (a:=21505) (n:=192) (m:=192) (z:=135340) (w:=172344) s112_113 s113_114
private theorem s111_114 : Sum (candidate 7) 21313 576 414537 := join (a:=21313) (n:=192) (m:=384) (z:=106853) (w:=307684) s111_112 s112_114
private theorem s114_115 : Sum (candidate 7) 21889 192 180499 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 7) 22081 192 166349 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 7) 22273 192 106189 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 7) 22081 384 272538 := join (a:=22081) (n:=192) (m:=192) (z:=166349) (w:=106189) s115_116 s116_117
private theorem s114_117 : Sum (candidate 7) 21889 576 453037 := join (a:=21889) (n:=192) (m:=384) (z:=180499) (w:=272538) s114_115 s115_117
private theorem s111_117 : Sum (candidate 7) 21313 1152 867574 := join (a:=21313) (n:=576) (m:=576) (z:=414537) (w:=453037) s111_114 s114_117
private theorem s106_117 : Sum (candidate 7) 20353 2112 1122587 := join (a:=20353) (n:=960) (m:=1152) (z:=255013) (w:=867574) s106_111 s111_117
private theorem s117_118 : Sum (candidate 7) 22465 192 47649 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 7) 22657 192 59372 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 7) 22465 384 107021 := join (a:=22465) (n:=192) (m:=192) (z:=47649) (w:=59372) s117_118 s118_119
private theorem s119_120 : Sum (candidate 7) 22849 192 50497 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 7) 23041 192 37585 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 7) 23233 192 29636 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 7) 23041 384 67221 := join (a:=23041) (n:=192) (m:=192) (z:=37585) (w:=29636) s120_121 s121_122
private theorem s119_122 : Sum (candidate 7) 22849 576 117718 := join (a:=22849) (n:=192) (m:=384) (z:=50497) (w:=67221) s119_120 s120_122
private theorem s117_122 : Sum (candidate 7) 22465 960 224739 := join (a:=22465) (n:=384) (m:=576) (z:=107021) (w:=117718) s117_119 s119_122
private theorem s122_123 : Sum (candidate 7) 23425 192 45232 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 7) 23617 192 34872 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 7) 23809 192 44197 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 7) 23617 384 79069 := join (a:=23617) (n:=192) (m:=192) (z:=34872) (w:=44197) s123_124 s124_125
private theorem s122_125 : Sum (candidate 7) 23425 576 124301 := join (a:=23425) (n:=192) (m:=384) (z:=45232) (w:=79069) s122_123 s123_125
private theorem s125_126 : Sum (candidate 7) 24001 192 41618 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 7) 24193 192 84202 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 7) 24385 192 98312 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 7) 24193 384 182514 := join (a:=24193) (n:=192) (m:=192) (z:=84202) (w:=98312) s126_127 s127_128
private theorem s125_128 : Sum (candidate 7) 24001 576 224132 := join (a:=24001) (n:=192) (m:=384) (z:=41618) (w:=182514) s125_126 s126_128
private theorem s122_128 : Sum (candidate 7) 23425 1152 348433 := join (a:=23425) (n:=576) (m:=576) (z:=124301) (w:=224132) s122_125 s125_128
private theorem s117_128 : Sum (candidate 7) 22465 2112 573172 := join (a:=22465) (n:=960) (m:=1152) (z:=224739) (w:=348433) s117_122 s122_128
private theorem s106_128 : Sum (candidate 7) 20353 4224 1695759 := join (a:=20353) (n:=2112) (m:=2112) (z:=1122587) (w:=573172) s106_117 s117_128
private theorem s85_128 : Sum (candidate 7) 16321 8256 617633 := join (a:=16321) (n:=4032) (m:=4224) (z:=(-1078126)) (w:=1695759) s85_106 s106_128
private theorem s128_129 : Sum (candidate 7) 24577 192 89815 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 7) 24769 192 64145 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 7) 24577 384 153960 := join (a:=24577) (n:=192) (m:=192) (z:=89815) (w:=64145) s128_129 s129_130
private theorem s130_131 : Sum (candidate 7) 24961 192 65503 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 7) 25153 192 43670 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 7) 25345 192 (-9086) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 7) 25153 384 34584 := join (a:=25153) (n:=192) (m:=192) (z:=43670) (w:=(-9086)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 7) 24961 576 100087 := join (a:=24961) (n:=192) (m:=384) (z:=65503) (w:=34584) s130_131 s131_133
private theorem s128_133 : Sum (candidate 7) 24577 960 254047 := join (a:=24577) (n:=384) (m:=576) (z:=153960) (w:=100087) s128_130 s130_133
private theorem s133_134 : Sum (candidate 7) 25537 192 (-29168) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 7) 25729 192 (-75233) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 7) 25537 384 (-104401) := join (a:=25537) (n:=192) (m:=192) (z:=(-29168)) (w:=(-75233)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 7) 25921 192 (-91729) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 7) 26113 192 (-101121) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 7) 26305 192 (-107082) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 7) 26113 384 (-208203) := join (a:=26113) (n:=192) (m:=192) (z:=(-101121)) (w:=(-107082)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 7) 25921 576 (-299932) := join (a:=25921) (n:=192) (m:=384) (z:=(-91729)) (w:=(-208203)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 7) 25537 960 (-404333) := join (a:=25537) (n:=384) (m:=576) (z:=(-104401)) (w:=(-299932)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 7) 24577 1920 (-150286) := join (a:=24577) (n:=960) (m:=960) (z:=254047) (w:=(-404333)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 7) 26497 192 (-138237) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 7) 26689 192 (-134314) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 7) 26497 384 (-272551) := join (a:=26497) (n:=192) (m:=192) (z:=(-138237)) (w:=(-134314)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 7) 26881 192 (-134157) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 7) 27073 192 (-125710) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 7) 27265 192 (-111815) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 7) 27073 384 (-237525) := join (a:=27073) (n:=192) (m:=192) (z:=(-125710)) (w:=(-111815)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 7) 26881 576 (-371682) := join (a:=26881) (n:=192) (m:=384) (z:=(-134157)) (w:=(-237525)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 7) 26497 960 (-644233) := join (a:=26497) (n:=384) (m:=576) (z:=(-272551)) (w:=(-371682)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 7) 27457 192 (-74705) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 7) 27649 192 (-76739) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 7) 27841 192 (-89670) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 7) 27649 384 (-166409) := join (a:=27649) (n:=192) (m:=192) (z:=(-76739)) (w:=(-89670)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 7) 27457 576 (-241114) := join (a:=27457) (n:=192) (m:=384) (z:=(-74705)) (w:=(-166409)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 7) 28033 192 (-117592) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 7) 28225 192 (-113478) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 7) 28417 192 (-125493) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 7) 28225 384 (-238971) := join (a:=28225) (n:=192) (m:=192) (z:=(-113478)) (w:=(-125493)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 7) 28033 576 (-356563) := join (a:=28033) (n:=192) (m:=384) (z:=(-117592)) (w:=(-238971)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 7) 27457 1152 (-597677) := join (a:=27457) (n:=576) (m:=576) (z:=(-241114)) (w:=(-356563)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 7) 26497 2112 (-1241910) := join (a:=26497) (n:=960) (m:=1152) (z:=(-644233)) (w:=(-597677)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 7) 24577 4032 (-1392196) := join (a:=24577) (n:=1920) (m:=2112) (z:=(-150286)) (w:=(-1241910)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 7) 28609 192 (-132098) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 7) 28801 192 (-111268) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 7) 28609 384 (-243366) := join (a:=28609) (n:=192) (m:=192) (z:=(-132098)) (w:=(-111268)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 7) 28993 192 (-83125) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 7) 29185 192 (-50569) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 7) 29377 192 (-37447) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 7) 29185 384 (-88016) := join (a:=29185) (n:=192) (m:=192) (z:=(-50569)) (w:=(-37447)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 7) 28993 576 (-171141) := join (a:=28993) (n:=192) (m:=384) (z:=(-83125)) (w:=(-88016)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 7) 28609 960 (-414507) := join (a:=28609) (n:=384) (m:=576) (z:=(-243366)) (w:=(-171141)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 7) 29569 192 (-21650) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 7) 29761 192 (-14499) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 7) 29953 192 (-21485) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 7) 29761 384 (-35984) := join (a:=29761) (n:=192) (m:=192) (z:=(-14499)) (w:=(-21485)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 7) 29569 576 (-57634) := join (a:=29569) (n:=192) (m:=384) (z:=(-21650)) (w:=(-35984)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 7) 30145 192 (-7223) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 7) 30337 192 (-4492) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 7) 30529 192 38672 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 7) 30337 384 34180 := join (a:=30337) (n:=192) (m:=192) (z:=(-4492)) (w:=38672) s158_159 s159_160
private theorem s157_160 : Sum (candidate 7) 30145 576 26957 := join (a:=30145) (n:=192) (m:=384) (z:=(-7223)) (w:=34180) s157_158 s158_160
private theorem s154_160 : Sum (candidate 7) 29569 1152 (-30677) := join (a:=29569) (n:=576) (m:=576) (z:=(-57634)) (w:=26957) s154_157 s157_160
private theorem s149_160 : Sum (candidate 7) 28609 2112 (-445184) := join (a:=28609) (n:=960) (m:=1152) (z:=(-414507)) (w:=(-30677)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 7) 30721 192 40134 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 7) 30913 192 49585 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 7) 30721 384 89719 := join (a:=30721) (n:=192) (m:=192) (z:=40134) (w:=49585) s160_161 s161_162
private theorem s162_163 : Sum (candidate 7) 31105 192 66016 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 7) 31297 192 97808 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 7) 31489 192 59937 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 7) 31297 384 157745 := join (a:=31297) (n:=192) (m:=192) (z:=97808) (w:=59937) s163_164 s164_165
private theorem s162_165 : Sum (candidate 7) 31105 576 223761 := join (a:=31105) (n:=192) (m:=384) (z:=66016) (w:=157745) s162_163 s163_165
private theorem s160_165 : Sum (candidate 7) 30721 960 313480 := join (a:=30721) (n:=384) (m:=576) (z:=89719) (w:=223761) s160_162 s162_165
private theorem s165_166 : Sum (candidate 7) 31681 192 47123 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 7) 31873 192 48502 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 7) 32065 192 45047 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 7) 31873 384 93549 := join (a:=31873) (n:=192) (m:=192) (z:=48502) (w:=45047) s166_167 s167_168
private theorem s165_168 : Sum (candidate 7) 31681 576 140672 := join (a:=31681) (n:=192) (m:=384) (z:=47123) (w:=93549) s165_166 s166_168
private theorem s168_169 : Sum (candidate 7) 32257 192 85955 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 7) 32449 192 106205 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 7) 32641 128 70887 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 7) 32449 320 177092 := join (a:=32449) (n:=192) (m:=128) (z:=106205) (w:=70887) s169_170 s170_171
private theorem s168_171 : Sum (candidate 7) 32257 512 263047 := join (a:=32257) (n:=192) (m:=320) (z:=85955) (w:=177092) s168_169 s169_171
private theorem s165_171 : Sum (candidate 7) 31681 1088 403719 := join (a:=31681) (n:=576) (m:=512) (z:=140672) (w:=263047) s165_168 s168_171
private theorem s160_171 : Sum (candidate 7) 30721 2048 717199 := join (a:=30721) (n:=960) (m:=1088) (z:=313480) (w:=403719) s160_165 s165_171
private theorem s149_171 : Sum (candidate 7) 28609 4160 272015 := join (a:=28609) (n:=2112) (m:=2048) (z:=(-445184)) (w:=717199) s149_160 s160_171
private theorem s128_171 : Sum (candidate 7) 24577 8192 (-1120181) := join (a:=24577) (n:=4032) (m:=4160) (z:=(-1392196)) (w:=272015) s128_149 s149_171
private theorem s85_171 : Sum (candidate 7) 16321 16448 (-502548) := join (a:=16321) (n:=8256) (m:=8192) (z:=617633) (w:=(-1120181)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 7) 1 32768 (-373529) := join (a:=1) (n:=16320) (m:=16448) (z:=129019) (w:=(-502548)) s0_85 s85_171
public theorem bound : Sum (candidate 7) 1 32768 (-373529) := s0_171
end ButheNumeric.Rect.RectHead7Part00
