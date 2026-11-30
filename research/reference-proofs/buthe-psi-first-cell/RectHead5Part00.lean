module
public import RectOps
namespace ButheNumeric.Rect.RectHead5Part00
private theorem s0_1 : Sum (candidate 5) 1 192 (-80068) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 5) 193 192 193595 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 5) 1 384 113527 := join (a:=1) (n:=192) (m:=192) (z:=(-80068)) (w:=193595) s0_1 s1_2
private theorem s2_3 : Sum (candidate 5) 385 192 (-54421) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 5) 577 192 (-143842) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 5) 769 192 296877 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 5) 577 384 153035 := join (a:=577) (n:=192) (m:=192) (z:=(-143842)) (w:=296877) s3_4 s4_5
private theorem s2_5 : Sum (candidate 5) 385 576 98614 := join (a:=385) (n:=192) (m:=384) (z:=(-54421)) (w:=153035) s2_3 s3_5
private theorem s0_5 : Sum (candidate 5) 1 960 212141 := join (a:=1) (n:=384) (m:=576) (z:=113527) (w:=98614) s0_2 s2_5
private theorem s5_6 : Sum (candidate 5) 961 192 (-422363) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 5) 1153 192 221110 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 5) 961 384 (-201253) := join (a:=961) (n:=192) (m:=192) (z:=(-422363)) (w:=221110) s5_6 s6_7
private theorem s7_8 : Sum (candidate 5) 1345 192 113274 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 5) 1537 192 (-5348) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 5) 1729 192 (-449439) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 5) 1537 384 (-454787) := join (a:=1537) (n:=192) (m:=192) (z:=(-5348)) (w:=(-449439)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 5) 1345 576 (-341513) := join (a:=1345) (n:=192) (m:=384) (z:=113274) (w:=(-454787)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 5) 961 960 (-542766) := join (a:=961) (n:=384) (m:=576) (z:=(-201253)) (w:=(-341513)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 5) 1 1920 (-330625) := join (a:=1) (n:=960) (m:=960) (z:=212141) (w:=(-542766)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 5) 1921 192 225309 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 5) 2113 192 311670 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 5) 1921 384 536979 := join (a:=1921) (n:=192) (m:=192) (z:=225309) (w:=311670) s10_11 s11_12
private theorem s12_13 : Sum (candidate 5) 2305 192 58993 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 5) 2497 192 (-239673) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 5) 2689 192 (-414873) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 5) 2497 384 (-654546) := join (a:=2497) (n:=192) (m:=192) (z:=(-239673)) (w:=(-414873)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 5) 2305 576 (-595553) := join (a:=2305) (n:=192) (m:=384) (z:=58993) (w:=(-654546)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 5) 1921 960 (-58574) := join (a:=1921) (n:=384) (m:=576) (z:=536979) (w:=(-595553)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 5) 2881 192 84937 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 5) 3073 192 320362 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 5) 3265 192 152213 := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 5) 3073 384 472575 := join (a:=3073) (n:=192) (m:=192) (z:=320362) (w:=152213) s16_17 s17_18
private theorem s15_18 : Sum (candidate 5) 2881 576 557512 := join (a:=2881) (n:=192) (m:=384) (z:=84937) (w:=472575) s15_16 s16_18
private theorem s18_19 : Sum (candidate 5) 3457 192 99840 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 5) 3649 192 (-32593) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 5) 3841 192 (-161741) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 5) 3649 384 (-194334) := join (a:=3649) (n:=192) (m:=192) (z:=(-32593)) (w:=(-161741)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 5) 3457 576 (-94494) := join (a:=3457) (n:=192) (m:=384) (z:=99840) (w:=(-194334)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 5) 2881 1152 463018 := join (a:=2881) (n:=576) (m:=576) (z:=557512) (w:=(-94494)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 5) 1921 2112 404444 := join (a:=1921) (n:=960) (m:=1152) (z:=(-58574)) (w:=463018) s10_15 s15_21
private theorem s0_21 : Sum (candidate 5) 1 4032 73819 := join (a:=1) (n:=1920) (m:=2112) (z:=(-330625)) (w:=404444) s0_10 s10_21
private theorem s21_22 : Sum (candidate 5) 4033 192 (-88544) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 5) 4225 192 (-216271) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 5) 4033 384 (-304815) := join (a:=4033) (n:=192) (m:=192) (z:=(-88544)) (w:=(-216271)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 5) 4417 192 50799 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 5) 4609 192 (-63918) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 5) 4801 192 (-143953) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 5) 4609 384 (-207871) := join (a:=4609) (n:=192) (m:=192) (z:=(-63918)) (w:=(-143953)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 5) 4417 576 (-157072) := join (a:=4417) (n:=192) (m:=384) (z:=50799) (w:=(-207871)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 5) 4033 960 (-461887) := join (a:=4033) (n:=384) (m:=576) (z:=(-304815)) (w:=(-157072)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 5) 4993 192 21365 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 5) 5185 192 338119 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 5) 4993 384 359484 := join (a:=4993) (n:=192) (m:=192) (z:=21365) (w:=338119) s26_27 s27_28
private theorem s28_29 : Sum (candidate 5) 5377 192 366615 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 5) 5569 192 374268 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 5) 5761 192 (-42664) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 5) 5569 384 331604 := join (a:=5569) (n:=192) (m:=192) (z:=374268) (w:=(-42664)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 5) 5377 576 698219 := join (a:=5377) (n:=192) (m:=384) (z:=366615) (w:=331604) s28_29 s29_31
private theorem s26_31 : Sum (candidate 5) 4993 960 1057703 := join (a:=4993) (n:=384) (m:=576) (z:=359484) (w:=698219) s26_28 s28_31
private theorem s21_31 : Sum (candidate 5) 4033 1920 595816 := join (a:=4033) (n:=960) (m:=960) (z:=(-461887)) (w:=1057703) s21_26 s26_31
private theorem s31_32 : Sum (candidate 5) 5953 192 (-268723) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 5) 6145 192 (-238865) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 5) 5953 384 (-507588) := join (a:=5953) (n:=192) (m:=192) (z:=(-268723)) (w:=(-238865)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 5) 6337 192 (-333448) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 5) 6529 192 (-253837) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 5) 6721 192 (-19853) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 5) 6529 384 (-273690) := join (a:=6529) (n:=192) (m:=192) (z:=(-253837)) (w:=(-19853)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 5) 6337 576 (-607138) := join (a:=6337) (n:=192) (m:=384) (z:=(-333448)) (w:=(-273690)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 5) 5953 960 (-1114726) := join (a:=5953) (n:=384) (m:=576) (z:=(-507588)) (w:=(-607138)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 5) 6913 192 (-65158) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 5) 7105 192 27899 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 5) 7297 192 37492 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 5) 7105 384 65391 := join (a:=7105) (n:=192) (m:=192) (z:=27899) (w:=37492) s37_38 s38_39
private theorem s36_39 : Sum (candidate 5) 6913 576 233 := join (a:=6913) (n:=192) (m:=384) (z:=(-65158)) (w:=65391) s36_37 s37_39
private theorem s39_40 : Sum (candidate 5) 7489 192 169898 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 5) 7681 192 215926 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 5) 7873 192 124340 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 5) 7681 384 340266 := join (a:=7681) (n:=192) (m:=192) (z:=215926) (w:=124340) s40_41 s41_42
private theorem s39_42 : Sum (candidate 5) 7489 576 510164 := join (a:=7489) (n:=192) (m:=384) (z:=169898) (w:=340266) s39_40 s40_42
private theorem s36_42 : Sum (candidate 5) 6913 1152 510397 := join (a:=6913) (n:=576) (m:=576) (z:=233) (w:=510164) s36_39 s39_42
private theorem s31_42 : Sum (candidate 5) 5953 2112 (-604329) := join (a:=5953) (n:=960) (m:=1152) (z:=(-1114726)) (w:=510397) s31_36 s36_42
private theorem s21_42 : Sum (candidate 5) 4033 4032 (-8513) := join (a:=4033) (n:=1920) (m:=2112) (z:=595816) (w:=(-604329)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 5) 1 8064 65306 := join (a:=1) (n:=4032) (m:=4032) (z:=73819) (w:=(-8513)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 5) 8065 192 42622 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 5) 8257 192 127391 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 5) 8065 384 170013 := join (a:=8065) (n:=192) (m:=192) (z:=42622) (w:=127391) s42_43 s43_44
private theorem s44_45 : Sum (candidate 5) 8449 192 55850 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 5) 8641 192 33572 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 5) 8833 192 98482 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 5) 8641 384 132054 := join (a:=8641) (n:=192) (m:=192) (z:=33572) (w:=98482) s45_46 s46_47
private theorem s44_47 : Sum (candidate 5) 8449 576 187904 := join (a:=8449) (n:=192) (m:=384) (z:=55850) (w:=132054) s44_45 s45_47
private theorem s42_47 : Sum (candidate 5) 8065 960 357917 := join (a:=8065) (n:=384) (m:=576) (z:=170013) (w:=187904) s42_44 s44_47
private theorem s47_48 : Sum (candidate 5) 9025 192 (-33847) := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 5) 9217 192 40427 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 5) 9025 384 6580 := join (a:=9025) (n:=192) (m:=192) (z:=(-33847)) (w:=40427) s47_48 s48_49
private theorem s49_50 : Sum (candidate 5) 9409 192 (-27825) := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 5) 9601 192 (-136418) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 5) 9793 192 (-167417) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 5) 9601 384 (-303835) := join (a:=9601) (n:=192) (m:=192) (z:=(-136418)) (w:=(-167417)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 5) 9409 576 (-331660) := join (a:=9409) (n:=192) (m:=384) (z:=(-27825)) (w:=(-303835)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 5) 9025 960 (-325080) := join (a:=9025) (n:=384) (m:=576) (z:=6580) (w:=(-331660)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 5) 8065 1920 32837 := join (a:=8065) (n:=960) (m:=960) (z:=357917) (w:=(-325080)) s42_47 s47_52
private theorem s52_53 : Sum (candidate 5) 9985 192 (-121085) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 5) 10177 192 (-124032) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 5) 9985 384 (-245117) := join (a:=9985) (n:=192) (m:=192) (z:=(-121085)) (w:=(-124032)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 5) 10369 192 (-71214) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 5) 10561 192 (-50915) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 5) 10753 192 (-73533) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 5) 10561 384 (-124448) := join (a:=10561) (n:=192) (m:=192) (z:=(-50915)) (w:=(-73533)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 5) 10369 576 (-195662) := join (a:=10369) (n:=192) (m:=384) (z:=(-71214)) (w:=(-124448)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 5) 9985 960 (-440779) := join (a:=9985) (n:=384) (m:=576) (z:=(-245117)) (w:=(-195662)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 5) 10945 192 (-92002) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 5) 11137 192 (-92157) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 5) 11329 192 (-80583) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 5) 11137 384 (-172740) := join (a:=11137) (n:=192) (m:=192) (z:=(-92157)) (w:=(-80583)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 5) 10945 576 (-264742) := join (a:=10945) (n:=192) (m:=384) (z:=(-92002)) (w:=(-172740)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 5) 11521 192 (-5214) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 5) 11713 192 (-35910) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 5) 11905 192 98786 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 5) 11713 384 62876 := join (a:=11713) (n:=192) (m:=192) (z:=(-35910)) (w:=98786) s61_62 s62_63
private theorem s60_63 : Sum (candidate 5) 11521 576 57662 := join (a:=11521) (n:=192) (m:=384) (z:=(-5214)) (w:=62876) s60_61 s61_63
private theorem s57_63 : Sum (candidate 5) 10945 1152 (-207080) := join (a:=10945) (n:=576) (m:=576) (z:=(-264742)) (w:=57662) s57_60 s60_63
private theorem s52_63 : Sum (candidate 5) 9985 2112 (-647859) := join (a:=9985) (n:=960) (m:=1152) (z:=(-440779)) (w:=(-207080)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 5) 8065 4032 (-615022) := join (a:=8065) (n:=1920) (m:=2112) (z:=32837) (w:=(-647859)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 5) 12097 192 144853 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 5) 12289 192 151446 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 5) 12097 384 296299 := join (a:=12097) (n:=192) (m:=192) (z:=144853) (w:=151446) s63_64 s64_65
private theorem s65_66 : Sum (candidate 5) 12481 192 139754 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 5) 12673 192 88142 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 5) 12865 192 136285 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 5) 12673 384 224427 := join (a:=12673) (n:=192) (m:=192) (z:=88142) (w:=136285) s66_67 s67_68
private theorem s65_68 : Sum (candidate 5) 12481 576 364181 := join (a:=12481) (n:=192) (m:=384) (z:=139754) (w:=224427) s65_66 s66_68
private theorem s63_68 : Sum (candidate 5) 12097 960 660480 := join (a:=12097) (n:=384) (m:=576) (z:=296299) (w:=364181) s63_65 s65_68
private theorem s68_69 : Sum (candidate 5) 13057 192 112329 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 5) 13249 192 112933 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 5) 13441 192 99960 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 5) 13249 384 212893 := join (a:=13249) (n:=192) (m:=192) (z:=112933) (w:=99960) s69_70 s70_71
private theorem s68_71 : Sum (candidate 5) 13057 576 325222 := join (a:=13057) (n:=192) (m:=384) (z:=112329) (w:=212893) s68_69 s69_71
private theorem s71_72 : Sum (candidate 5) 13633 192 73449 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 5) 13825 192 72698 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 5) 14017 192 145050 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 5) 13825 384 217748 := join (a:=13825) (n:=192) (m:=192) (z:=72698) (w:=145050) s72_73 s73_74
private theorem s71_74 : Sum (candidate 5) 13633 576 291197 := join (a:=13633) (n:=192) (m:=384) (z:=73449) (w:=217748) s71_72 s72_74
private theorem s68_74 : Sum (candidate 5) 13057 1152 616419 := join (a:=13057) (n:=576) (m:=576) (z:=325222) (w:=291197) s68_71 s71_74
private theorem s63_74 : Sum (candidate 5) 12097 2112 1276899 := join (a:=12097) (n:=960) (m:=1152) (z:=660480) (w:=616419) s63_68 s68_74
private theorem s74_75 : Sum (candidate 5) 14209 192 26453 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 5) 14401 192 (-2586) := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 5) 14209 384 23867 := join (a:=14209) (n:=192) (m:=192) (z:=26453) (w:=(-2586)) s74_75 s75_76
private theorem s76_77 : Sum (candidate 5) 14593 192 (-1715) := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 5) 14785 192 (-19104) := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 5) 14977 192 (-79034) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 5) 14785 384 (-98138) := join (a:=14785) (n:=192) (m:=192) (z:=(-19104)) (w:=(-79034)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 5) 14593 576 (-99853) := join (a:=14593) (n:=192) (m:=384) (z:=(-1715)) (w:=(-98138)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 5) 14209 960 (-75986) := join (a:=14209) (n:=384) (m:=576) (z:=23867) (w:=(-99853)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 5) 15169 192 (-141019) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 5) 15361 192 (-225263) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 5) 15553 192 (-207684) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 5) 15361 384 (-432947) := join (a:=15361) (n:=192) (m:=192) (z:=(-225263)) (w:=(-207684)) s80_81 s81_82
private theorem s79_82 : Sum (candidate 5) 15169 576 (-573966) := join (a:=15169) (n:=192) (m:=384) (z:=(-141019)) (w:=(-432947)) s79_80 s80_82
private theorem s82_83 : Sum (candidate 5) 15745 192 (-133901) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 5) 15937 192 (-192075) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 5) 16129 192 (-128350) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 5) 15937 384 (-320425) := join (a:=15937) (n:=192) (m:=192) (z:=(-192075)) (w:=(-128350)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 5) 15745 576 (-454326) := join (a:=15745) (n:=192) (m:=384) (z:=(-133901)) (w:=(-320425)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 5) 15169 1152 (-1028292) := join (a:=15169) (n:=576) (m:=576) (z:=(-573966)) (w:=(-454326)) s79_82 s82_85
private theorem s74_85 : Sum (candidate 5) 14209 2112 (-1104278) := join (a:=14209) (n:=960) (m:=1152) (z:=(-75986)) (w:=(-1028292)) s74_79 s79_85
private theorem s63_85 : Sum (candidate 5) 12097 4224 172621 := join (a:=12097) (n:=2112) (m:=2112) (z:=1276899) (w:=(-1104278)) s63_74 s74_85
private theorem s42_85 : Sum (candidate 5) 8065 8256 (-442401) := join (a:=8065) (n:=4032) (m:=4224) (z:=(-615022)) (w:=172621) s42_63 s63_85
private theorem s0_85 : Sum (candidate 5) 1 16320 (-377095) := join (a:=1) (n:=8064) (m:=8256) (z:=65306) (w:=(-442401)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 5) 16321 192 (-114462) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 5) 16513 192 (-110375) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 5) 16321 384 (-224837) := join (a:=16321) (n:=192) (m:=192) (z:=(-114462)) (w:=(-110375)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 5) 16705 192 (-78031) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 5) 16897 192 (-115459) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 5) 17089 192 (-109700) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 5) 16897 384 (-225159) := join (a:=16897) (n:=192) (m:=192) (z:=(-115459)) (w:=(-109700)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 5) 16705 576 (-303190) := join (a:=16705) (n:=192) (m:=384) (z:=(-78031)) (w:=(-225159)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 5) 16321 960 (-528027) := join (a:=16321) (n:=384) (m:=576) (z:=(-224837)) (w:=(-303190)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 5) 17281 192 (-22380) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 5) 17473 192 (-16799) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 5) 17281 384 (-39179) := join (a:=17281) (n:=192) (m:=192) (z:=(-22380)) (w:=(-16799)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 5) 17665 192 (-14253) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 5) 17857 192 (-17882) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 5) 18049 192 35955 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 5) 17857 384 18073 := join (a:=17857) (n:=192) (m:=192) (z:=(-17882)) (w:=35955) s93_94 s94_95
private theorem s92_95 : Sum (candidate 5) 17665 576 3820 := join (a:=17665) (n:=192) (m:=384) (z:=(-14253)) (w:=18073) s92_93 s93_95
private theorem s90_95 : Sum (candidate 5) 17281 960 (-35359) := join (a:=17281) (n:=384) (m:=576) (z:=(-39179)) (w:=3820) s90_92 s92_95
private theorem s85_95 : Sum (candidate 5) 16321 1920 (-563386) := join (a:=16321) (n:=960) (m:=960) (z:=(-528027)) (w:=(-35359)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 5) 18241 192 70593 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 5) 18433 192 85193 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 5) 18241 384 155786 := join (a:=18241) (n:=192) (m:=192) (z:=70593) (w:=85193) s95_96 s96_97
private theorem s97_98 : Sum (candidate 5) 18625 192 87316 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 5) 18817 192 143511 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 5) 19009 192 174831 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 5) 18817 384 318342 := join (a:=18817) (n:=192) (m:=192) (z:=143511) (w:=174831) s98_99 s99_100
private theorem s97_100 : Sum (candidate 5) 18625 576 405658 := join (a:=18625) (n:=192) (m:=384) (z:=87316) (w:=318342) s97_98 s98_100
private theorem s95_100 : Sum (candidate 5) 18241 960 561444 := join (a:=18241) (n:=384) (m:=576) (z:=155786) (w:=405658) s95_97 s97_100
private theorem s100_101 : Sum (candidate 5) 19201 192 206455 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 5) 19393 192 202842 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 5) 19585 192 191672 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 5) 19393 384 394514 := join (a:=19393) (n:=192) (m:=192) (z:=202842) (w:=191672) s101_102 s102_103
private theorem s100_103 : Sum (candidate 5) 19201 576 600969 := join (a:=19201) (n:=192) (m:=384) (z:=206455) (w:=394514) s100_101 s101_103
private theorem s103_104 : Sum (candidate 5) 19777 192 179947 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 5) 19969 192 175547 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 5) 20161 192 135382 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 5) 19969 384 310929 := join (a:=19969) (n:=192) (m:=192) (z:=175547) (w:=135382) s104_105 s105_106
private theorem s103_106 : Sum (candidate 5) 19777 576 490876 := join (a:=19777) (n:=192) (m:=384) (z:=179947) (w:=310929) s103_104 s104_106
private theorem s100_106 : Sum (candidate 5) 19201 1152 1091845 := join (a:=19201) (n:=576) (m:=576) (z:=600969) (w:=490876) s100_103 s103_106
private theorem s95_106 : Sum (candidate 5) 18241 2112 1653289 := join (a:=18241) (n:=960) (m:=1152) (z:=561444) (w:=1091845) s95_100 s100_106
private theorem s85_106 : Sum (candidate 5) 16321 4032 1089903 := join (a:=16321) (n:=1920) (m:=2112) (z:=(-563386)) (w:=1653289) s85_95 s95_106
private theorem s106_107 : Sum (candidate 5) 20353 192 84260 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 5) 20545 192 46452 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 5) 20353 384 130712 := join (a:=20353) (n:=192) (m:=192) (z:=84260) (w:=46452) s106_107 s107_108
private theorem s108_109 : Sum (candidate 5) 20737 192 17411 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 5) 20929 192 8988 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 5) 21121 192 (-19746) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 5) 20929 384 (-10758) := join (a:=20929) (n:=192) (m:=192) (z:=8988) (w:=(-19746)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 5) 20737 576 6653 := join (a:=20737) (n:=192) (m:=384) (z:=17411) (w:=(-10758)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 5) 20353 960 137365 := join (a:=20353) (n:=384) (m:=576) (z:=130712) (w:=6653) s106_108 s108_111
private theorem s111_112 : Sum (candidate 5) 21313 192 (-73308) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 5) 21505 192 (-66703) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 5) 21697 192 (-64166) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 5) 21505 384 (-130869) := join (a:=21505) (n:=192) (m:=192) (z:=(-66703)) (w:=(-64166)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 5) 21313 576 (-204177) := join (a:=21313) (n:=192) (m:=384) (z:=(-73308)) (w:=(-130869)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 5) 21889 192 (-65622) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 5) 22081 192 (-57513) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 5) 22273 192 (-89814) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 5) 22081 384 (-147327) := join (a:=22081) (n:=192) (m:=192) (z:=(-57513)) (w:=(-89814)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 5) 21889 576 (-212949) := join (a:=21889) (n:=192) (m:=384) (z:=(-65622)) (w:=(-147327)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 5) 21313 1152 (-417126) := join (a:=21313) (n:=576) (m:=576) (z:=(-204177)) (w:=(-212949)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 5) 20353 2112 (-279761) := join (a:=20353) (n:=960) (m:=1152) (z:=137365) (w:=(-417126)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 5) 22465 192 (-105454) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 5) 22657 192 (-147489) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 5) 22465 384 (-252943) := join (a:=22465) (n:=192) (m:=192) (z:=(-105454)) (w:=(-147489)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 5) 22849 192 (-131705) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 5) 23041 192 (-70678) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 5) 23233 192 688 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 5) 23041 384 (-69990) := join (a:=23041) (n:=192) (m:=192) (z:=(-70678)) (w:=688) s120_121 s121_122
private theorem s119_122 : Sum (candidate 5) 22849 576 (-201695) := join (a:=22849) (n:=192) (m:=384) (z:=(-131705)) (w:=(-69990)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 5) 22465 960 (-454638) := join (a:=22465) (n:=384) (m:=576) (z:=(-252943)) (w:=(-201695)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 5) 23425 192 39646 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 5) 23617 192 21416 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 5) 23809 192 (-5872) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 5) 23617 384 15544 := join (a:=23617) (n:=192) (m:=192) (z:=21416) (w:=(-5872)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 5) 23425 576 55190 := join (a:=23425) (n:=192) (m:=384) (z:=39646) (w:=15544) s122_123 s123_125
private theorem s125_126 : Sum (candidate 5) 24001 192 (-9113) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 5) 24193 192 (-11363) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 5) 24385 192 50185 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 5) 24193 384 38822 := join (a:=24193) (n:=192) (m:=192) (z:=(-11363)) (w:=50185) s126_127 s127_128
private theorem s125_128 : Sum (candidate 5) 24001 576 29709 := join (a:=24001) (n:=192) (m:=384) (z:=(-9113)) (w:=38822) s125_126 s126_128
private theorem s122_128 : Sum (candidate 5) 23425 1152 84899 := join (a:=23425) (n:=576) (m:=576) (z:=55190) (w:=29709) s122_125 s125_128
private theorem s117_128 : Sum (candidate 5) 22465 2112 (-369739) := join (a:=22465) (n:=960) (m:=1152) (z:=(-454638)) (w:=84899) s117_122 s122_128
private theorem s106_128 : Sum (candidate 5) 20353 4224 (-649500) := join (a:=20353) (n:=2112) (m:=2112) (z:=(-279761)) (w:=(-369739)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 5) 16321 8256 440403 := join (a:=16321) (n:=4032) (m:=4224) (z:=1089903) (w:=(-649500)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 5) 24577 192 15042 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 5) 24769 192 (-29628) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 5) 24577 384 (-14586) := join (a:=24577) (n:=192) (m:=192) (z:=15042) (w:=(-29628)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 5) 24961 192 (-32731) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 5) 25153 192 (-38633) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 5) 25345 192 (-24035) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 5) 25153 384 (-62668) := join (a:=25153) (n:=192) (m:=192) (z:=(-38633)) (w:=(-24035)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 5) 24961 576 (-95399) := join (a:=24961) (n:=192) (m:=384) (z:=(-32731)) (w:=(-62668)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 5) 24577 960 (-109985) := join (a:=24577) (n:=384) (m:=576) (z:=(-14586)) (w:=(-95399)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 5) 25537 192 3345 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 5) 25729 192 (-32255) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 5) 25537 384 (-28910) := join (a:=25537) (n:=192) (m:=192) (z:=3345) (w:=(-32255)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 5) 25921 192 (-47597) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 5) 26113 192 (-54875) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 5) 26305 192 (-36743) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 5) 26113 384 (-91618) := join (a:=26113) (n:=192) (m:=192) (z:=(-54875)) (w:=(-36743)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 5) 25921 576 (-139215) := join (a:=25921) (n:=192) (m:=384) (z:=(-47597)) (w:=(-91618)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 5) 25537 960 (-168125) := join (a:=25537) (n:=384) (m:=576) (z:=(-28910)) (w:=(-139215)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 5) 24577 1920 (-278110) := join (a:=24577) (n:=960) (m:=960) (z:=(-109985)) (w:=(-168125)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 5) 26497 192 (-23219) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 5) 26689 192 (-46997) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 5) 26497 384 (-70216) := join (a:=26497) (n:=192) (m:=192) (z:=(-23219)) (w:=(-46997)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 5) 26881 192 (-87129) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 5) 27073 192 (-122620) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 5) 27265 192 (-130379) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 5) 27073 384 (-252999) := join (a:=27073) (n:=192) (m:=192) (z:=(-122620)) (w:=(-130379)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 5) 26881 576 (-340128) := join (a:=26881) (n:=192) (m:=384) (z:=(-87129)) (w:=(-252999)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 5) 26497 960 (-410344) := join (a:=26497) (n:=384) (m:=576) (z:=(-70216)) (w:=(-340128)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 5) 27457 192 (-107387) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 5) 27649 192 (-119672) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 5) 27841 192 (-146181) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 5) 27649 384 (-265853) := join (a:=27649) (n:=192) (m:=192) (z:=(-119672)) (w:=(-146181)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 5) 27457 576 (-373240) := join (a:=27457) (n:=192) (m:=384) (z:=(-107387)) (w:=(-265853)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 5) 28033 192 (-179252) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 5) 28225 192 (-124267) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 5) 28417 192 (-51838) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 5) 28225 384 (-176105) := join (a:=28225) (n:=192) (m:=192) (z:=(-124267)) (w:=(-51838)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 5) 28033 576 (-355357) := join (a:=28033) (n:=192) (m:=384) (z:=(-179252)) (w:=(-176105)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 5) 27457 1152 (-728597) := join (a:=27457) (n:=576) (m:=576) (z:=(-373240)) (w:=(-355357)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 5) 26497 2112 (-1138941) := join (a:=26497) (n:=960) (m:=1152) (z:=(-410344)) (w:=(-728597)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 5) 24577 4032 (-1417051) := join (a:=24577) (n:=1920) (m:=2112) (z:=(-278110)) (w:=(-1138941)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 5) 28609 192 (-28931) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 5) 28801 192 40111 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 5) 28609 384 11180 := join (a:=28609) (n:=192) (m:=192) (z:=(-28931)) (w:=40111) s149_150 s150_151
private theorem s151_152 : Sum (candidate 5) 28993 192 64827 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 5) 29185 192 103777 := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 5) 29377 192 83863 := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 5) 29185 384 187640 := join (a:=29185) (n:=192) (m:=192) (z:=103777) (w:=83863) s152_153 s153_154
private theorem s151_154 : Sum (candidate 5) 28993 576 252467 := join (a:=28993) (n:=192) (m:=384) (z:=64827) (w:=187640) s151_152 s152_154
private theorem s149_154 : Sum (candidate 5) 28609 960 263647 := join (a:=28609) (n:=384) (m:=576) (z:=11180) (w:=252467) s149_151 s151_154
private theorem s154_155 : Sum (candidate 5) 29569 192 79634 := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 5) 29761 192 106930 := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 5) 29953 192 106674 := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 5) 29761 384 213604 := join (a:=29761) (n:=192) (m:=192) (z:=106930) (w:=106674) s155_156 s156_157
private theorem s154_157 : Sum (candidate 5) 29569 576 293238 := join (a:=29569) (n:=192) (m:=384) (z:=79634) (w:=213604) s154_155 s155_157
private theorem s157_158 : Sum (candidate 5) 30145 192 132254 := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 5) 30337 192 167570 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 5) 30529 192 173982 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 5) 30337 384 341552 := join (a:=30337) (n:=192) (m:=192) (z:=167570) (w:=173982) s158_159 s159_160
private theorem s157_160 : Sum (candidate 5) 30145 576 473806 := join (a:=30145) (n:=192) (m:=384) (z:=132254) (w:=341552) s157_158 s158_160
private theorem s154_160 : Sum (candidate 5) 29569 1152 767044 := join (a:=29569) (n:=576) (m:=576) (z:=293238) (w:=473806) s154_157 s157_160
private theorem s149_160 : Sum (candidate 5) 28609 2112 1030691 := join (a:=28609) (n:=960) (m:=1152) (z:=263647) (w:=767044) s149_154 s154_160
private theorem s160_161 : Sum (candidate 5) 30721 192 184697 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 5) 30913 192 175205 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 5) 30721 384 359902 := join (a:=30721) (n:=192) (m:=192) (z:=184697) (w:=175205) s160_161 s161_162
private theorem s162_163 : Sum (candidate 5) 31105 192 136426 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 5) 31297 192 84004 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 5) 31489 192 43725 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 5) 31297 384 127729 := join (a:=31297) (n:=192) (m:=192) (z:=84004) (w:=43725) s163_164 s164_165
private theorem s162_165 : Sum (candidate 5) 31105 576 264155 := join (a:=31105) (n:=192) (m:=384) (z:=136426) (w:=127729) s162_163 s163_165
private theorem s160_165 : Sum (candidate 5) 30721 960 624057 := join (a:=30721) (n:=384) (m:=576) (z:=359902) (w:=264155) s160_162 s162_165
private theorem s165_166 : Sum (candidate 5) 31681 192 52795 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 5) 31873 192 65673 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 5) 32065 192 44224 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 5) 31873 384 109897 := join (a:=31873) (n:=192) (m:=192) (z:=65673) (w:=44224) s166_167 s167_168
private theorem s165_168 : Sum (candidate 5) 31681 576 162692 := join (a:=31681) (n:=192) (m:=384) (z:=52795) (w:=109897) s165_166 s166_168
private theorem s168_169 : Sum (candidate 5) 32257 192 37351 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 5) 32449 192 31426 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 5) 32641 128 18587 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 5) 32449 320 50013 := join (a:=32449) (n:=192) (m:=128) (z:=31426) (w:=18587) s169_170 s170_171
private theorem s168_171 : Sum (candidate 5) 32257 512 87364 := join (a:=32257) (n:=192) (m:=320) (z:=37351) (w:=50013) s168_169 s169_171
private theorem s165_171 : Sum (candidate 5) 31681 1088 250056 := join (a:=31681) (n:=576) (m:=512) (z:=162692) (w:=87364) s165_168 s168_171
private theorem s160_171 : Sum (candidate 5) 30721 2048 874113 := join (a:=30721) (n:=960) (m:=1088) (z:=624057) (w:=250056) s160_165 s165_171
private theorem s149_171 : Sum (candidate 5) 28609 4160 1904804 := join (a:=28609) (n:=2112) (m:=2048) (z:=1030691) (w:=874113) s149_160 s160_171
private theorem s128_171 : Sum (candidate 5) 24577 8192 487753 := join (a:=24577) (n:=4032) (m:=4160) (z:=(-1417051)) (w:=1904804) s128_149 s149_171
private theorem s85_171 : Sum (candidate 5) 16321 16448 928156 := join (a:=16321) (n:=8256) (m:=8192) (z:=440403) (w:=487753) s85_128 s128_171
private theorem s0_171 : Sum (candidate 5) 1 32768 551061 := join (a:=1) (n:=16320) (m:=16448) (z:=(-377095)) (w:=928156) s0_85 s85_171
public theorem bound : Sum (candidate 5) 1 32768 551061 := s0_171
end ButheNumeric.Rect.RectHead5Part00
