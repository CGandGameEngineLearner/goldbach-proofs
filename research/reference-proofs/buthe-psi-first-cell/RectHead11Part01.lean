module
public import RectOps
namespace ButheNumeric.Rect.RectHead11Part01
private theorem s0_1 : Sum (candidate 11) 32769 192 29662 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 11) 32961 192 17988 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 11) 32769 384 47650 := join (a:=32769) (n:=192) (m:=192) (z:=29662) (w:=17988) s0_1 s1_2
private theorem s2_3 : Sum (candidate 11) 33153 192 9391 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 11) 33345 192 (-10843) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 11) 33537 192 6217 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 11) 33345 384 (-4626) := join (a:=33345) (n:=192) (m:=192) (z:=(-10843)) (w:=6217) s3_4 s4_5
private theorem s2_5 : Sum (candidate 11) 33153 576 4765 := join (a:=33153) (n:=192) (m:=384) (z:=9391) (w:=(-4626)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 11) 32769 960 52415 := join (a:=32769) (n:=384) (m:=576) (z:=47650) (w:=4765) s0_2 s2_5
private theorem s5_6 : Sum (candidate 11) 33729 192 24597 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 11) 33921 192 10693 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 11) 33729 384 35290 := join (a:=33729) (n:=192) (m:=192) (z:=24597) (w:=10693) s5_6 s6_7
private theorem s7_8 : Sum (candidate 11) 34113 192 11393 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 11) 34305 192 36511 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 11) 34497 192 38932 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 11) 34305 384 75443 := join (a:=34305) (n:=192) (m:=192) (z:=36511) (w:=38932) s8_9 s9_10
private theorem s7_10 : Sum (candidate 11) 34113 576 86836 := join (a:=34113) (n:=192) (m:=384) (z:=11393) (w:=75443) s7_8 s8_10
private theorem s5_10 : Sum (candidate 11) 33729 960 122126 := join (a:=33729) (n:=384) (m:=576) (z:=35290) (w:=86836) s5_7 s7_10
private theorem s0_10 : Sum (candidate 11) 32769 1920 174541 := join (a:=32769) (n:=960) (m:=960) (z:=52415) (w:=122126) s0_5 s5_10
private theorem s10_11 : Sum (candidate 11) 34689 192 36477 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 11) 34881 192 34238 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 11) 34689 384 70715 := join (a:=34689) (n:=192) (m:=192) (z:=36477) (w:=34238) s10_11 s11_12
private theorem s12_13 : Sum (candidate 11) 35073 192 42024 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 11) 35265 192 52552 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 11) 35457 192 62854 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 11) 35265 384 115406 := join (a:=35265) (n:=192) (m:=192) (z:=52552) (w:=62854) s13_14 s14_15
private theorem s12_15 : Sum (candidate 11) 35073 576 157430 := join (a:=35073) (n:=192) (m:=384) (z:=42024) (w:=115406) s12_13 s13_15
private theorem s10_15 : Sum (candidate 11) 34689 960 228145 := join (a:=34689) (n:=384) (m:=576) (z:=70715) (w:=157430) s10_12 s12_15
private theorem s15_16 : Sum (candidate 11) 35649 192 78502 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 11) 35841 192 70714 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 11) 36033 192 63357 := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 11) 35841 384 134071 := join (a:=35841) (n:=192) (m:=192) (z:=70714) (w:=63357) s16_17 s17_18
private theorem s15_18 : Sum (candidate 11) 35649 576 212573 := join (a:=35649) (n:=192) (m:=384) (z:=78502) (w:=134071) s15_16 s16_18
private theorem s18_19 : Sum (candidate 11) 36225 192 66847 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 11) 36417 192 59044 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 11) 36609 192 62721 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 11) 36417 384 121765 := join (a:=36417) (n:=192) (m:=192) (z:=59044) (w:=62721) s19_20 s20_21
private theorem s18_21 : Sum (candidate 11) 36225 576 188612 := join (a:=36225) (n:=192) (m:=384) (z:=66847) (w:=121765) s18_19 s19_21
private theorem s15_21 : Sum (candidate 11) 35649 1152 401185 := join (a:=35649) (n:=576) (m:=576) (z:=212573) (w:=188612) s15_18 s18_21
private theorem s10_21 : Sum (candidate 11) 34689 2112 629330 := join (a:=34689) (n:=960) (m:=1152) (z:=228145) (w:=401185) s10_15 s15_21
private theorem s0_21 : Sum (candidate 11) 32769 4032 803871 := join (a:=32769) (n:=1920) (m:=2112) (z:=174541) (w:=629330) s0_10 s10_21
private theorem s21_22 : Sum (candidate 11) 36801 192 60207 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 11) 36993 192 64368 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 11) 36801 384 124575 := join (a:=36801) (n:=192) (m:=192) (z:=60207) (w:=64368) s21_22 s22_23
private theorem s23_24 : Sum (candidate 11) 37185 192 69563 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 11) 37377 192 50535 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 11) 37569 192 59569 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 11) 37377 384 110104 := join (a:=37377) (n:=192) (m:=192) (z:=50535) (w:=59569) s24_25 s25_26
private theorem s23_26 : Sum (candidate 11) 37185 576 179667 := join (a:=37185) (n:=192) (m:=384) (z:=69563) (w:=110104) s23_24 s24_26
private theorem s21_26 : Sum (candidate 11) 36801 960 304242 := join (a:=36801) (n:=384) (m:=576) (z:=124575) (w:=179667) s21_23 s23_26
private theorem s26_27 : Sum (candidate 11) 37761 192 56980 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 11) 37953 192 61845 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 11) 37761 384 118825 := join (a:=37761) (n:=192) (m:=192) (z:=56980) (w:=61845) s26_27 s27_28
private theorem s28_29 : Sum (candidate 11) 38145 192 55644 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 11) 38337 192 43762 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 11) 38529 192 30149 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 11) 38337 384 73911 := join (a:=38337) (n:=192) (m:=192) (z:=43762) (w:=30149) s29_30 s30_31
private theorem s28_31 : Sum (candidate 11) 38145 576 129555 := join (a:=38145) (n:=192) (m:=384) (z:=55644) (w:=73911) s28_29 s29_31
private theorem s26_31 : Sum (candidate 11) 37761 960 248380 := join (a:=37761) (n:=384) (m:=576) (z:=118825) (w:=129555) s26_28 s28_31
private theorem s21_31 : Sum (candidate 11) 36801 1920 552622 := join (a:=36801) (n:=960) (m:=960) (z:=304242) (w:=248380) s21_26 s26_31
private theorem s31_32 : Sum (candidate 11) 38721 192 16783 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 11) 38913 192 5070 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 11) 38721 384 21853 := join (a:=38721) (n:=192) (m:=192) (z:=16783) (w:=5070) s31_32 s32_33
private theorem s33_34 : Sum (candidate 11) 39105 192 (-23435) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 11) 39297 192 (-41719) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 11) 39489 192 (-38204) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 11) 39297 384 (-79923) := join (a:=39297) (n:=192) (m:=192) (z:=(-41719)) (w:=(-38204)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 11) 39105 576 (-103358) := join (a:=39105) (n:=192) (m:=384) (z:=(-23435)) (w:=(-79923)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 11) 38721 960 (-81505) := join (a:=38721) (n:=384) (m:=576) (z:=21853) (w:=(-103358)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 11) 39681 192 (-39957) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 11) 39873 192 (-48258) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 11) 40065 192 (-32555) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 11) 39873 384 (-80813) := join (a:=39873) (n:=192) (m:=192) (z:=(-48258)) (w:=(-32555)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 11) 39681 576 (-120770) := join (a:=39681) (n:=192) (m:=384) (z:=(-39957)) (w:=(-80813)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 11) 40257 192 (-38803) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 11) 40449 192 (-37380) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 11) 40641 192 (-16362) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 11) 40449 384 (-53742) := join (a:=40449) (n:=192) (m:=192) (z:=(-37380)) (w:=(-16362)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 11) 40257 576 (-92545) := join (a:=40257) (n:=192) (m:=384) (z:=(-38803)) (w:=(-53742)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 11) 39681 1152 (-213315) := join (a:=39681) (n:=576) (m:=576) (z:=(-120770)) (w:=(-92545)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 11) 38721 2112 (-294820) := join (a:=38721) (n:=960) (m:=1152) (z:=(-81505)) (w:=(-213315)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 11) 36801 4032 257802 := join (a:=36801) (n:=1920) (m:=2112) (z:=552622) (w:=(-294820)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 11) 32769 8064 1061673 := join (a:=32769) (n:=4032) (m:=4032) (z:=803871) (w:=257802) s0_21 s21_42
private theorem s42_43 : Sum (candidate 11) 40833 192 (-12739) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 11) 41025 192 (-43321) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 11) 40833 384 (-56060) := join (a:=40833) (n:=192) (m:=192) (z:=(-12739)) (w:=(-43321)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 11) 41217 192 (-50455) := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 11) 41409 192 (-54916) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 11) 41601 192 (-61785) := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 11) 41409 384 (-116701) := join (a:=41409) (n:=192) (m:=192) (z:=(-54916)) (w:=(-61785)) s45_46 s46_47
private theorem s44_47 : Sum (candidate 11) 41217 576 (-167156) := join (a:=41217) (n:=192) (m:=384) (z:=(-50455)) (w:=(-116701)) s44_45 s45_47
private theorem s42_47 : Sum (candidate 11) 40833 960 (-223216) := join (a:=40833) (n:=384) (m:=576) (z:=(-56060)) (w:=(-167156)) s42_44 s44_47
private theorem s47_48 : Sum (candidate 11) 41793 192 (-66836) := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 11) 41985 192 (-85981) := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 11) 41793 384 (-152817) := join (a:=41793) (n:=192) (m:=192) (z:=(-66836)) (w:=(-85981)) s47_48 s48_49
private theorem s49_50 : Sum (candidate 11) 42177 192 (-78458) := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 11) 42369 192 (-74422) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 11) 42561 192 (-83158) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 11) 42369 384 (-157580) := join (a:=42369) (n:=192) (m:=192) (z:=(-74422)) (w:=(-83158)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 11) 42177 576 (-236038) := join (a:=42177) (n:=192) (m:=384) (z:=(-78458)) (w:=(-157580)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 11) 41793 960 (-388855) := join (a:=41793) (n:=384) (m:=576) (z:=(-152817)) (w:=(-236038)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 11) 40833 1920 (-612071) := join (a:=40833) (n:=960) (m:=960) (z:=(-223216)) (w:=(-388855)) s42_47 s47_52
private theorem s52_53 : Sum (candidate 11) 42753 192 (-78089) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 11) 42945 192 (-85702) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 11) 42753 384 (-163791) := join (a:=42753) (n:=192) (m:=192) (z:=(-78089)) (w:=(-85702)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 11) 43137 192 (-77994) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 11) 43329 192 (-67215) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 11) 43521 192 (-65234) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 11) 43329 384 (-132449) := join (a:=43329) (n:=192) (m:=192) (z:=(-67215)) (w:=(-65234)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 11) 43137 576 (-210443) := join (a:=43137) (n:=192) (m:=384) (z:=(-77994)) (w:=(-132449)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 11) 42753 960 (-374234) := join (a:=42753) (n:=384) (m:=576) (z:=(-163791)) (w:=(-210443)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 11) 43713 192 (-58551) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 11) 43905 192 (-58095) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 11) 44097 192 (-53150) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 11) 43905 384 (-111245) := join (a:=43905) (n:=192) (m:=192) (z:=(-58095)) (w:=(-53150)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 11) 43713 576 (-169796) := join (a:=43713) (n:=192) (m:=384) (z:=(-58551)) (w:=(-111245)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 11) 44289 192 (-52947) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 11) 44481 192 (-66799) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 11) 44673 192 (-68832) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 11) 44481 384 (-135631) := join (a:=44481) (n:=192) (m:=192) (z:=(-66799)) (w:=(-68832)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 11) 44289 576 (-188578) := join (a:=44289) (n:=192) (m:=384) (z:=(-52947)) (w:=(-135631)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 11) 43713 1152 (-358374) := join (a:=43713) (n:=576) (m:=576) (z:=(-169796)) (w:=(-188578)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 11) 42753 2112 (-732608) := join (a:=42753) (n:=960) (m:=1152) (z:=(-374234)) (w:=(-358374)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 11) 40833 4032 (-1344679) := join (a:=40833) (n:=1920) (m:=2112) (z:=(-612071)) (w:=(-732608)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 11) 44865 192 (-64230) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 11) 45057 192 (-64935) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 11) 44865 384 (-129165) := join (a:=44865) (n:=192) (m:=192) (z:=(-64230)) (w:=(-64935)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 11) 45249 192 (-52408) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 11) 45441 192 (-45676) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 11) 45633 192 (-52653) := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 11) 45441 384 (-98329) := join (a:=45441) (n:=192) (m:=192) (z:=(-45676)) (w:=(-52653)) s66_67 s67_68
private theorem s65_68 : Sum (candidate 11) 45249 576 (-150737) := join (a:=45249) (n:=192) (m:=384) (z:=(-52408)) (w:=(-98329)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 11) 44865 960 (-279902) := join (a:=44865) (n:=384) (m:=576) (z:=(-129165)) (w:=(-150737)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 11) 45825 192 (-36333) := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 11) 46017 192 (-43315) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 11) 46209 192 (-56192) := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 11) 46017 384 (-99507) := join (a:=46017) (n:=192) (m:=192) (z:=(-43315)) (w:=(-56192)) s69_70 s70_71
private theorem s68_71 : Sum (candidate 11) 45825 576 (-135840) := join (a:=45825) (n:=192) (m:=384) (z:=(-36333)) (w:=(-99507)) s68_69 s69_71
private theorem s71_72 : Sum (candidate 11) 46401 192 (-49952) := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 11) 46593 192 (-41151) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 11) 46785 192 (-42954) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 11) 46593 384 (-84105) := join (a:=46593) (n:=192) (m:=192) (z:=(-41151)) (w:=(-42954)) s72_73 s73_74
private theorem s71_74 : Sum (candidate 11) 46401 576 (-134057) := join (a:=46401) (n:=192) (m:=384) (z:=(-49952)) (w:=(-84105)) s71_72 s72_74
private theorem s68_74 : Sum (candidate 11) 45825 1152 (-269897) := join (a:=45825) (n:=576) (m:=576) (z:=(-135840)) (w:=(-134057)) s68_71 s71_74
private theorem s63_74 : Sum (candidate 11) 44865 2112 (-549799) := join (a:=44865) (n:=960) (m:=1152) (z:=(-279902)) (w:=(-269897)) s63_68 s68_74
private theorem s74_75 : Sum (candidate 11) 46977 192 (-43208) := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 11) 47169 192 (-29563) := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 11) 46977 384 (-72771) := join (a:=46977) (n:=192) (m:=192) (z:=(-43208)) (w:=(-29563)) s74_75 s75_76
private theorem s76_77 : Sum (candidate 11) 47361 192 (-20192) := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 11) 47553 192 5149 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 11) 47745 192 3241 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 11) 47553 384 8390 := join (a:=47553) (n:=192) (m:=192) (z:=5149) (w:=3241) s77_78 s78_79
private theorem s76_79 : Sum (candidate 11) 47361 576 (-11802) := join (a:=47361) (n:=192) (m:=384) (z:=(-20192)) (w:=8390) s76_77 s77_79
private theorem s74_79 : Sum (candidate 11) 46977 960 (-84573) := join (a:=46977) (n:=384) (m:=576) (z:=(-72771)) (w:=(-11802)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 11) 47937 192 11037 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 11) 48129 192 16933 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 11) 48321 192 27170 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 11) 48129 384 44103 := join (a:=48129) (n:=192) (m:=192) (z:=16933) (w:=27170) s80_81 s81_82
private theorem s79_82 : Sum (candidate 11) 47937 576 55140 := join (a:=47937) (n:=192) (m:=384) (z:=11037) (w:=44103) s79_80 s80_82
private theorem s82_83 : Sum (candidate 11) 48513 192 25653 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 11) 48705 192 34166 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 11) 48897 192 54797 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 11) 48705 384 88963 := join (a:=48705) (n:=192) (m:=192) (z:=34166) (w:=54797) s83_84 s84_85
private theorem s82_85 : Sum (candidate 11) 48513 576 114616 := join (a:=48513) (n:=192) (m:=384) (z:=25653) (w:=88963) s82_83 s83_85
private theorem s79_85 : Sum (candidate 11) 47937 1152 169756 := join (a:=47937) (n:=576) (m:=576) (z:=55140) (w:=114616) s79_82 s82_85
private theorem s74_85 : Sum (candidate 11) 46977 2112 85183 := join (a:=46977) (n:=960) (m:=1152) (z:=(-84573)) (w:=169756) s74_79 s79_85
private theorem s63_85 : Sum (candidate 11) 44865 4224 (-464616) := join (a:=44865) (n:=2112) (m:=2112) (z:=(-549799)) (w:=85183) s63_74 s74_85
private theorem s42_85 : Sum (candidate 11) 40833 8256 (-1809295) := join (a:=40833) (n:=4032) (m:=4224) (z:=(-1344679)) (w:=(-464616)) s42_63 s63_85
private theorem s0_85 : Sum (candidate 11) 32769 16320 (-747622) := join (a:=32769) (n:=8064) (m:=8256) (z:=1061673) (w:=(-1809295)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 11) 49089 192 66425 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 11) 49281 192 65250 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 11) 49089 384 131675 := join (a:=49089) (n:=192) (m:=192) (z:=66425) (w:=65250) s85_86 s86_87
private theorem s87_88 : Sum (candidate 11) 49473 192 51536 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 11) 49665 192 60216 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 11) 49857 192 74283 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 11) 49665 384 134499 := join (a:=49665) (n:=192) (m:=192) (z:=60216) (w:=74283) s88_89 s89_90
private theorem s87_90 : Sum (candidate 11) 49473 576 186035 := join (a:=49473) (n:=192) (m:=384) (z:=51536) (w:=134499) s87_88 s88_90
private theorem s85_90 : Sum (candidate 11) 49089 960 317710 := join (a:=49089) (n:=384) (m:=576) (z:=131675) (w:=186035) s85_87 s87_90
private theorem s90_91 : Sum (candidate 11) 50049 192 71264 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 11) 50241 192 75822 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 11) 50049 384 147086 := join (a:=50049) (n:=192) (m:=192) (z:=71264) (w:=75822) s90_91 s91_92
private theorem s92_93 : Sum (candidate 11) 50433 192 88311 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 11) 50625 192 100079 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 11) 50817 192 88484 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 11) 50625 384 188563 := join (a:=50625) (n:=192) (m:=192) (z:=100079) (w:=88484) s93_94 s94_95
private theorem s92_95 : Sum (candidate 11) 50433 576 276874 := join (a:=50433) (n:=192) (m:=384) (z:=88311) (w:=188563) s92_93 s93_95
private theorem s90_95 : Sum (candidate 11) 50049 960 423960 := join (a:=50049) (n:=384) (m:=576) (z:=147086) (w:=276874) s90_92 s92_95
private theorem s85_95 : Sum (candidate 11) 49089 1920 741670 := join (a:=49089) (n:=960) (m:=960) (z:=317710) (w:=423960) s85_90 s90_95
private theorem s95_96 : Sum (candidate 11) 51009 192 86985 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 11) 51201 192 86841 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 11) 51009 384 173826 := join (a:=51009) (n:=192) (m:=192) (z:=86985) (w:=86841) s95_96 s96_97
private theorem s97_98 : Sum (candidate 11) 51393 192 84986 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 11) 51585 192 66763 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 11) 51777 192 53618 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 11) 51585 384 120381 := join (a:=51585) (n:=192) (m:=192) (z:=66763) (w:=53618) s98_99 s99_100
private theorem s97_100 : Sum (candidate 11) 51393 576 205367 := join (a:=51393) (n:=192) (m:=384) (z:=84986) (w:=120381) s97_98 s98_100
private theorem s95_100 : Sum (candidate 11) 51009 960 379193 := join (a:=51009) (n:=384) (m:=576) (z:=173826) (w:=205367) s95_97 s97_100
private theorem s100_101 : Sum (candidate 11) 51969 192 62625 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 11) 52161 192 65389 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 11) 52353 192 56596 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 11) 52161 384 121985 := join (a:=52161) (n:=192) (m:=192) (z:=65389) (w:=56596) s101_102 s102_103
private theorem s100_103 : Sum (candidate 11) 51969 576 184610 := join (a:=51969) (n:=192) (m:=384) (z:=62625) (w:=121985) s100_101 s101_103
private theorem s103_104 : Sum (candidate 11) 52545 192 41037 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 11) 52737 192 27326 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 11) 52929 192 20615 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 11) 52737 384 47941 := join (a:=52737) (n:=192) (m:=192) (z:=27326) (w:=20615) s104_105 s105_106
private theorem s103_106 : Sum (candidate 11) 52545 576 88978 := join (a:=52545) (n:=192) (m:=384) (z:=41037) (w:=47941) s103_104 s104_106
private theorem s100_106 : Sum (candidate 11) 51969 1152 273588 := join (a:=51969) (n:=576) (m:=576) (z:=184610) (w:=88978) s100_103 s103_106
private theorem s95_106 : Sum (candidate 11) 51009 2112 652781 := join (a:=51009) (n:=960) (m:=1152) (z:=379193) (w:=273588) s95_100 s100_106
private theorem s85_106 : Sum (candidate 11) 49089 4032 1394451 := join (a:=49089) (n:=1920) (m:=2112) (z:=741670) (w:=652781) s85_95 s95_106
private theorem s106_107 : Sum (candidate 11) 53121 192 10524 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 11) 53313 192 16781 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 11) 53121 384 27305 := join (a:=53121) (n:=192) (m:=192) (z:=10524) (w:=16781) s106_107 s107_108
private theorem s108_109 : Sum (candidate 11) 53505 192 35449 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 11) 53697 192 39713 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 11) 53889 192 28625 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 11) 53697 384 68338 := join (a:=53697) (n:=192) (m:=192) (z:=39713) (w:=28625) s109_110 s110_111
private theorem s108_111 : Sum (candidate 11) 53505 576 103787 := join (a:=53505) (n:=192) (m:=384) (z:=35449) (w:=68338) s108_109 s109_111
private theorem s106_111 : Sum (candidate 11) 53121 960 131092 := join (a:=53121) (n:=384) (m:=576) (z:=27305) (w:=103787) s106_108 s108_111
private theorem s111_112 : Sum (candidate 11) 54081 192 19356 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 11) 54273 192 25593 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 11) 54465 192 30750 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 11) 54273 384 56343 := join (a:=54273) (n:=192) (m:=192) (z:=25593) (w:=30750) s112_113 s113_114
private theorem s111_114 : Sum (candidate 11) 54081 576 75699 := join (a:=54081) (n:=192) (m:=384) (z:=19356) (w:=56343) s111_112 s112_114
private theorem s114_115 : Sum (candidate 11) 54657 192 29861 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 11) 54849 192 39556 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 11) 55041 192 38733 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 11) 54849 384 78289 := join (a:=54849) (n:=192) (m:=192) (z:=39556) (w:=38733) s115_116 s116_117
private theorem s114_117 : Sum (candidate 11) 54657 576 108150 := join (a:=54657) (n:=192) (m:=384) (z:=29861) (w:=78289) s114_115 s115_117
private theorem s111_117 : Sum (candidate 11) 54081 1152 183849 := join (a:=54081) (n:=576) (m:=576) (z:=75699) (w:=108150) s111_114 s114_117
private theorem s106_117 : Sum (candidate 11) 53121 2112 314941 := join (a:=53121) (n:=960) (m:=1152) (z:=131092) (w:=183849) s106_111 s111_117
private theorem s117_118 : Sum (candidate 11) 55233 192 32727 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 11) 55425 192 13674 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 11) 55233 384 46401 := join (a:=55233) (n:=192) (m:=192) (z:=32727) (w:=13674) s117_118 s118_119
private theorem s119_120 : Sum (candidate 11) 55617 192 22836 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 11) 55809 192 35181 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 11) 56001 192 35808 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 11) 55809 384 70989 := join (a:=55809) (n:=192) (m:=192) (z:=35181) (w:=35808) s120_121 s121_122
private theorem s119_122 : Sum (candidate 11) 55617 576 93825 := join (a:=55617) (n:=192) (m:=384) (z:=22836) (w:=70989) s119_120 s120_122
private theorem s117_122 : Sum (candidate 11) 55233 960 140226 := join (a:=55233) (n:=384) (m:=576) (z:=46401) (w:=93825) s117_119 s119_122
private theorem s122_123 : Sum (candidate 11) 56193 192 38029 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 11) 56385 192 28149 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 11) 56577 192 29165 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 11) 56385 384 57314 := join (a:=56385) (n:=192) (m:=192) (z:=28149) (w:=29165) s123_124 s124_125
private theorem s122_125 : Sum (candidate 11) 56193 576 95343 := join (a:=56193) (n:=192) (m:=384) (z:=38029) (w:=57314) s122_123 s123_125
private theorem s125_126 : Sum (candidate 11) 56769 192 30865 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 11) 56961 192 33271 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 11) 57153 192 22508 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 11) 56961 384 55779 := join (a:=56961) (n:=192) (m:=192) (z:=33271) (w:=22508) s126_127 s127_128
private theorem s125_128 : Sum (candidate 11) 56769 576 86644 := join (a:=56769) (n:=192) (m:=384) (z:=30865) (w:=55779) s125_126 s126_128
private theorem s122_128 : Sum (candidate 11) 56193 1152 181987 := join (a:=56193) (n:=576) (m:=576) (z:=95343) (w:=86644) s122_125 s125_128
private theorem s117_128 : Sum (candidate 11) 55233 2112 322213 := join (a:=55233) (n:=960) (m:=1152) (z:=140226) (w:=181987) s117_122 s122_128
private theorem s106_128 : Sum (candidate 11) 53121 4224 637154 := join (a:=53121) (n:=2112) (m:=2112) (z:=314941) (w:=322213) s106_117 s117_128
private theorem s85_128 : Sum (candidate 11) 49089 8256 2031605 := join (a:=49089) (n:=4032) (m:=4224) (z:=1394451) (w:=637154) s85_106 s106_128
private theorem s128_129 : Sum (candidate 11) 57345 192 15711 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 11) 57537 192 4873 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 11) 57345 384 20584 := join (a:=57345) (n:=192) (m:=192) (z:=15711) (w:=4873) s128_129 s129_130
private theorem s130_131 : Sum (candidate 11) 57729 192 1272 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 11) 57921 192 (-32) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 11) 58113 192 (-5586) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 11) 57921 384 (-5618) := join (a:=57921) (n:=192) (m:=192) (z:=(-32)) (w:=(-5586)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 11) 57729 576 (-4346) := join (a:=57729) (n:=192) (m:=384) (z:=1272) (w:=(-5618)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 11) 57345 960 16238 := join (a:=57345) (n:=384) (m:=576) (z:=20584) (w:=(-4346)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 11) 58305 192 (-11776) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 11) 58497 192 (-17934) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 11) 58305 384 (-29710) := join (a:=58305) (n:=192) (m:=192) (z:=(-11776)) (w:=(-17934)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 11) 58689 192 (-23096) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 11) 58881 192 (-28074) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 11) 59073 192 (-33698) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 11) 58881 384 (-61772) := join (a:=58881) (n:=192) (m:=192) (z:=(-28074)) (w:=(-33698)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 11) 58689 576 (-84868) := join (a:=58689) (n:=192) (m:=384) (z:=(-23096)) (w:=(-61772)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 11) 58305 960 (-114578) := join (a:=58305) (n:=384) (m:=576) (z:=(-29710)) (w:=(-84868)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 11) 57345 1920 (-98340) := join (a:=57345) (n:=960) (m:=960) (z:=16238) (w:=(-114578)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 11) 59265 192 (-38450) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 11) 59457 192 (-49625) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 11) 59265 384 (-88075) := join (a:=59265) (n:=192) (m:=192) (z:=(-38450)) (w:=(-49625)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 11) 59649 192 (-51234) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 11) 59841 192 (-62020) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 11) 60033 192 (-63019) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 11) 59841 384 (-125039) := join (a:=59841) (n:=192) (m:=192) (z:=(-62020)) (w:=(-63019)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 11) 59649 576 (-176273) := join (a:=59649) (n:=192) (m:=384) (z:=(-51234)) (w:=(-125039)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 11) 59265 960 (-264348) := join (a:=59265) (n:=384) (m:=576) (z:=(-88075)) (w:=(-176273)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 11) 60225 192 (-58942) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 11) 60417 192 (-60199) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 11) 60609 192 (-66044) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 11) 60417 384 (-126243) := join (a:=60417) (n:=192) (m:=192) (z:=(-60199)) (w:=(-66044)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 11) 60225 576 (-185185) := join (a:=60225) (n:=192) (m:=384) (z:=(-58942)) (w:=(-126243)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 11) 60801 192 (-54998) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 11) 60993 192 (-32202) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 11) 61185 192 (-23687) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 11) 60993 384 (-55889) := join (a:=60993) (n:=192) (m:=192) (z:=(-32202)) (w:=(-23687)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 11) 60801 576 (-110887) := join (a:=60801) (n:=192) (m:=384) (z:=(-54998)) (w:=(-55889)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 11) 60225 1152 (-296072) := join (a:=60225) (n:=576) (m:=576) (z:=(-185185)) (w:=(-110887)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 11) 59265 2112 (-560420) := join (a:=59265) (n:=960) (m:=1152) (z:=(-264348)) (w:=(-296072)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 11) 57345 4032 (-658760) := join (a:=57345) (n:=1920) (m:=2112) (z:=(-98340)) (w:=(-560420)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 11) 61377 192 (-14178) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 11) 61569 192 (-8365) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 11) 61377 384 (-22543) := join (a:=61377) (n:=192) (m:=192) (z:=(-14178)) (w:=(-8365)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 11) 61761 192 (-9541) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 11) 61953 192 (-14803) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 11) 62145 192 (-14640) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 11) 61953 384 (-29443) := join (a:=61953) (n:=192) (m:=192) (z:=(-14803)) (w:=(-14640)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 11) 61761 576 (-38984) := join (a:=61761) (n:=192) (m:=384) (z:=(-9541)) (w:=(-29443)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 11) 61377 960 (-61527) := join (a:=61377) (n:=384) (m:=576) (z:=(-22543)) (w:=(-38984)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 11) 62337 192 (-16694) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 11) 62529 192 (-3013) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 11) 62721 192 (-8752) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 11) 62529 384 (-11765) := join (a:=62529) (n:=192) (m:=192) (z:=(-3013)) (w:=(-8752)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 11) 62337 576 (-28459) := join (a:=62337) (n:=192) (m:=384) (z:=(-16694)) (w:=(-11765)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 11) 62913 192 (-14105) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 11) 63105 192 (-15335) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 11) 63297 192 (-8462) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 11) 63105 384 (-23797) := join (a:=63105) (n:=192) (m:=192) (z:=(-15335)) (w:=(-8462)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 11) 62913 576 (-37902) := join (a:=62913) (n:=192) (m:=384) (z:=(-14105)) (w:=(-23797)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 11) 62337 1152 (-66361) := join (a:=62337) (n:=576) (m:=576) (z:=(-28459)) (w:=(-37902)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 11) 61377 2112 (-127888) := join (a:=61377) (n:=960) (m:=1152) (z:=(-61527)) (w:=(-66361)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 11) 63489 192 5069 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 11) 63681 192 10838 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 11) 63489 384 15907 := join (a:=63489) (n:=192) (m:=192) (z:=5069) (w:=10838) s160_161 s161_162
private theorem s162_163 : Sum (candidate 11) 63873 192 3032 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 11) 64065 192 (-5840) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 11) 64257 192 (-21014) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 11) 64065 384 (-26854) := join (a:=64065) (n:=192) (m:=192) (z:=(-5840)) (w:=(-21014)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 11) 63873 576 (-23822) := join (a:=63873) (n:=192) (m:=384) (z:=3032) (w:=(-26854)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 11) 63489 960 (-7915) := join (a:=63489) (n:=384) (m:=576) (z:=15907) (w:=(-23822)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 11) 64449 192 (-30618) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 11) 64641 192 (-36038) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 11) 64833 192 (-40930) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 11) 64641 384 (-76968) := join (a:=64641) (n:=192) (m:=192) (z:=(-36038)) (w:=(-40930)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 11) 64449 576 (-107586) := join (a:=64449) (n:=192) (m:=384) (z:=(-30618)) (w:=(-76968)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 11) 65025 192 (-22063) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 11) 65217 192 (-18621) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 11) 65409 128 (-14415) := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 11) 65217 320 (-33036) := join (a:=65217) (n:=192) (m:=128) (z:=(-18621)) (w:=(-14415)) s169_170 s170_171
private theorem s168_171 : Sum (candidate 11) 65025 512 (-55099) := join (a:=65025) (n:=192) (m:=320) (z:=(-22063)) (w:=(-33036)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 11) 64449 1088 (-162685) := join (a:=64449) (n:=576) (m:=512) (z:=(-107586)) (w:=(-55099)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 11) 63489 2048 (-170600) := join (a:=63489) (n:=960) (m:=1088) (z:=(-7915)) (w:=(-162685)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 11) 61377 4160 (-298488) := join (a:=61377) (n:=2112) (m:=2048) (z:=(-127888)) (w:=(-170600)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 11) 57345 8192 (-957248) := join (a:=57345) (n:=4032) (m:=4160) (z:=(-658760)) (w:=(-298488)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 11) 49089 16448 1074357 := join (a:=49089) (n:=8256) (m:=8192) (z:=2031605) (w:=(-957248)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 11) 32769 32768 326735 := join (a:=32769) (n:=16320) (m:=16448) (z:=(-747622)) (w:=1074357) s0_85 s85_171
public theorem bound : Sum (candidate 11) 32769 32768 326735 := s0_171
end ButheNumeric.Rect.RectHead11Part01
