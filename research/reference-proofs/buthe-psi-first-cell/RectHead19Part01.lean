module
public import RectOps
namespace ButheNumeric.Rect.RectHead19Part01
private theorem s0_1 : Sum (candidate 19) 32769 192 30561 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 19) 32961 192 30741 := checked (by decide +kernel)
private theorem s2_3 : Sum (candidate 19) 33153 192 15586 := checked (by decide +kernel)
private theorem s1_3 : Sum (candidate 19) 32961 384 46327 := join (a:=32961) (n:=192) (m:=192) (z:=30741) (w:=15586) s1_2 s2_3
private theorem s0_3 : Sum (candidate 19) 32769 576 76888 := join (a:=32769) (n:=192) (m:=384) (z:=30561) (w:=46327) s0_1 s1_3
private theorem s3_4 : Sum (candidate 19) 33345 192 1360 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 19) 33537 192 (-1873) := checked (by decide +kernel)
private theorem s5_6 : Sum (candidate 19) 33729 192 (-12667) := checked (by decide +kernel)
private theorem s4_6 : Sum (candidate 19) 33537 384 (-14540) := join (a:=33537) (n:=192) (m:=192) (z:=(-1873)) (w:=(-12667)) s4_5 s5_6
private theorem s3_6 : Sum (candidate 19) 33345 576 (-13180) := join (a:=33345) (n:=192) (m:=384) (z:=1360) (w:=(-14540)) s3_4 s4_6
private theorem s0_6 : Sum (candidate 19) 32769 1152 63708 := join (a:=32769) (n:=576) (m:=576) (z:=76888) (w:=(-13180)) s0_3 s3_6
private theorem s6_7 : Sum (candidate 19) 33921 192 (-22409) := checked (by decide +kernel)
private theorem s7_8 : Sum (candidate 19) 34113 192 (-31751) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 19) 34305 192 (-42007) := checked (by decide +kernel)
private theorem s7_9 : Sum (candidate 19) 34113 384 (-73758) := join (a:=34113) (n:=192) (m:=192) (z:=(-31751)) (w:=(-42007)) s7_8 s8_9
private theorem s6_9 : Sum (candidate 19) 33921 576 (-96167) := join (a:=33921) (n:=192) (m:=384) (z:=(-22409)) (w:=(-73758)) s6_7 s7_9
private theorem s9_10 : Sum (candidate 19) 34497 192 (-54014) := checked (by decide +kernel)
private theorem s10_11 : Sum (candidate 19) 34689 192 (-62643) := checked (by decide +kernel)
private theorem s9_11 : Sum (candidate 19) 34497 384 (-116657) := join (a:=34497) (n:=192) (m:=192) (z:=(-54014)) (w:=(-62643)) s9_10 s10_11
private theorem s11_12 : Sum (candidate 19) 34881 192 (-59229) := checked (by decide +kernel)
private theorem s12_13 : Sum (candidate 19) 35073 192 (-62269) := checked (by decide +kernel)
private theorem s11_13 : Sum (candidate 19) 34881 384 (-121498) := join (a:=34881) (n:=192) (m:=192) (z:=(-59229)) (w:=(-62269)) s11_12 s12_13
private theorem s9_13 : Sum (candidate 19) 34497 768 (-238155) := join (a:=34497) (n:=384) (m:=384) (z:=(-116657)) (w:=(-121498)) s9_11 s11_13
private theorem s6_13 : Sum (candidate 19) 33921 1344 (-334322) := join (a:=33921) (n:=576) (m:=768) (z:=(-96167)) (w:=(-238155)) s6_9 s9_13
private theorem s0_13 : Sum (candidate 19) 32769 2496 (-270614) := join (a:=32769) (n:=1152) (m:=1344) (z:=63708) (w:=(-334322)) s0_6 s6_13
private theorem s13_14 : Sum (candidate 19) 35265 192 (-35754) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 19) 35457 192 (-17701) := checked (by decide +kernel)
private theorem s15_16 : Sum (candidate 19) 35649 192 (-8349) := checked (by decide +kernel)
private theorem s14_16 : Sum (candidate 19) 35457 384 (-26050) := join (a:=35457) (n:=192) (m:=192) (z:=(-17701)) (w:=(-8349)) s14_15 s15_16
private theorem s13_16 : Sum (candidate 19) 35265 576 (-61804) := join (a:=35265) (n:=192) (m:=384) (z:=(-35754)) (w:=(-26050)) s13_14 s14_16
private theorem s16_17 : Sum (candidate 19) 35841 192 (-15008) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 19) 36033 192 (-14239) := checked (by decide +kernel)
private theorem s18_19 : Sum (candidate 19) 36225 192 (-5920) := checked (by decide +kernel)
private theorem s17_19 : Sum (candidate 19) 36033 384 (-20159) := join (a:=36033) (n:=192) (m:=192) (z:=(-14239)) (w:=(-5920)) s17_18 s18_19
private theorem s16_19 : Sum (candidate 19) 35841 576 (-35167) := join (a:=35841) (n:=192) (m:=384) (z:=(-15008)) (w:=(-20159)) s16_17 s17_19
private theorem s13_19 : Sum (candidate 19) 35265 1152 (-96971) := join (a:=35265) (n:=576) (m:=576) (z:=(-61804)) (w:=(-35167)) s13_16 s16_19
private theorem s19_20 : Sum (candidate 19) 36417 192 (-15038) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 19) 36609 192 (-6882) := checked (by decide +kernel)
private theorem s21_22 : Sum (candidate 19) 36801 192 9519 := checked (by decide +kernel)
private theorem s20_22 : Sum (candidate 19) 36609 384 2637 := join (a:=36609) (n:=192) (m:=192) (z:=(-6882)) (w:=9519) s20_21 s21_22
private theorem s19_22 : Sum (candidate 19) 36417 576 (-12401) := join (a:=36417) (n:=192) (m:=384) (z:=(-15038)) (w:=2637) s19_20 s20_22
private theorem s22_23 : Sum (candidate 19) 36993 192 (-1569) := checked (by decide +kernel)
private theorem s23_24 : Sum (candidate 19) 37185 192 (-22892) := checked (by decide +kernel)
private theorem s22_24 : Sum (candidate 19) 36993 384 (-24461) := join (a:=36993) (n:=192) (m:=192) (z:=(-1569)) (w:=(-22892)) s22_23 s23_24
private theorem s24_25 : Sum (candidate 19) 37377 192 (-35828) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 19) 37569 192 (-29688) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 19) 37377 384 (-65516) := join (a:=37377) (n:=192) (m:=192) (z:=(-35828)) (w:=(-29688)) s24_25 s25_26
private theorem s22_26 : Sum (candidate 19) 36993 768 (-89977) := join (a:=36993) (n:=384) (m:=384) (z:=(-24461)) (w:=(-65516)) s22_24 s24_26
private theorem s19_26 : Sum (candidate 19) 36417 1344 (-102378) := join (a:=36417) (n:=576) (m:=768) (z:=(-12401)) (w:=(-89977)) s19_22 s22_26
private theorem s13_26 : Sum (candidate 19) 35265 2496 (-199349) := join (a:=35265) (n:=1152) (m:=1344) (z:=(-96971)) (w:=(-102378)) s13_19 s19_26
private theorem s0_26 : Sum (candidate 19) 32769 4992 (-469963) := join (a:=32769) (n:=2496) (m:=2496) (z:=(-270614)) (w:=(-199349)) s0_13 s13_26
private theorem s26_27 : Sum (candidate 19) 37761 192 (-20170) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 19) 37953 192 (-20433) := checked (by decide +kernel)
private theorem s28_29 : Sum (candidate 19) 38145 192 (-8793) := checked (by decide +kernel)
private theorem s27_29 : Sum (candidate 19) 37953 384 (-29226) := join (a:=37953) (n:=192) (m:=192) (z:=(-20433)) (w:=(-8793)) s27_28 s28_29
private theorem s26_29 : Sum (candidate 19) 37761 576 (-49396) := join (a:=37761) (n:=192) (m:=384) (z:=(-20170)) (w:=(-29226)) s26_27 s27_29
private theorem s29_30 : Sum (candidate 19) 38337 192 (-813) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 19) 38529 192 978 := checked (by decide +kernel)
private theorem s31_32 : Sum (candidate 19) 38721 192 (-2196) := checked (by decide +kernel)
private theorem s30_32 : Sum (candidate 19) 38529 384 (-1218) := join (a:=38529) (n:=192) (m:=192) (z:=978) (w:=(-2196)) s30_31 s31_32
private theorem s29_32 : Sum (candidate 19) 38337 576 (-2031) := join (a:=38337) (n:=192) (m:=384) (z:=(-813)) (w:=(-1218)) s29_30 s30_32
private theorem s26_32 : Sum (candidate 19) 37761 1152 (-51427) := join (a:=37761) (n:=576) (m:=576) (z:=(-49396)) (w:=(-2031)) s26_29 s29_32
private theorem s32_33 : Sum (candidate 19) 38913 192 (-10912) := checked (by decide +kernel)
private theorem s33_34 : Sum (candidate 19) 39105 192 (-18027) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 19) 39297 192 (-5516) := checked (by decide +kernel)
private theorem s33_35 : Sum (candidate 19) 39105 384 (-23543) := join (a:=39105) (n:=192) (m:=192) (z:=(-18027)) (w:=(-5516)) s33_34 s34_35
private theorem s32_35 : Sum (candidate 19) 38913 576 (-34455) := join (a:=38913) (n:=192) (m:=384) (z:=(-10912)) (w:=(-23543)) s32_33 s33_35
private theorem s35_36 : Sum (candidate 19) 39489 192 (-9748) := checked (by decide +kernel)
private theorem s36_37 : Sum (candidate 19) 39681 192 (-22648) := checked (by decide +kernel)
private theorem s35_37 : Sum (candidate 19) 39489 384 (-32396) := join (a:=39489) (n:=192) (m:=192) (z:=(-9748)) (w:=(-22648)) s35_36 s36_37
private theorem s37_38 : Sum (candidate 19) 39873 192 (-23064) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 19) 40065 192 (-16171) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 19) 39873 384 (-39235) := join (a:=39873) (n:=192) (m:=192) (z:=(-23064)) (w:=(-16171)) s37_38 s38_39
private theorem s35_39 : Sum (candidate 19) 39489 768 (-71631) := join (a:=39489) (n:=384) (m:=384) (z:=(-32396)) (w:=(-39235)) s35_37 s37_39
private theorem s32_39 : Sum (candidate 19) 38913 1344 (-106086) := join (a:=38913) (n:=576) (m:=768) (z:=(-34455)) (w:=(-71631)) s32_35 s35_39
private theorem s26_39 : Sum (candidate 19) 37761 2496 (-157513) := join (a:=37761) (n:=1152) (m:=1344) (z:=(-51427)) (w:=(-106086)) s26_32 s32_39
private theorem s39_40 : Sum (candidate 19) 40257 192 (-20920) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 19) 40449 192 (-21657) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 19) 40641 192 (-31909) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 19) 40449 384 (-53566) := join (a:=40449) (n:=192) (m:=192) (z:=(-21657)) (w:=(-31909)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 19) 40257 576 (-74486) := join (a:=40257) (n:=192) (m:=384) (z:=(-20920)) (w:=(-53566)) s39_40 s40_42
private theorem s42_43 : Sum (candidate 19) 40833 192 (-36838) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 19) 41025 192 (-28665) := checked (by decide +kernel)
private theorem s44_45 : Sum (candidate 19) 41217 192 (-27847) := checked (by decide +kernel)
private theorem s43_45 : Sum (candidate 19) 41025 384 (-56512) := join (a:=41025) (n:=192) (m:=192) (z:=(-28665)) (w:=(-27847)) s43_44 s44_45
private theorem s42_45 : Sum (candidate 19) 40833 576 (-93350) := join (a:=40833) (n:=192) (m:=384) (z:=(-36838)) (w:=(-56512)) s42_43 s43_45
private theorem s39_45 : Sum (candidate 19) 40257 1152 (-167836) := join (a:=40257) (n:=576) (m:=576) (z:=(-74486)) (w:=(-93350)) s39_42 s42_45
private theorem s45_46 : Sum (candidate 19) 41409 192 (-36949) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 19) 41601 192 (-25748) := checked (by decide +kernel)
private theorem s47_48 : Sum (candidate 19) 41793 192 (-13659) := checked (by decide +kernel)
private theorem s46_48 : Sum (candidate 19) 41601 384 (-39407) := join (a:=41601) (n:=192) (m:=192) (z:=(-25748)) (w:=(-13659)) s46_47 s47_48
private theorem s45_48 : Sum (candidate 19) 41409 576 (-76356) := join (a:=41409) (n:=192) (m:=384) (z:=(-36949)) (w:=(-39407)) s45_46 s46_48
private theorem s48_49 : Sum (candidate 19) 41985 192 (-4297) := checked (by decide +kernel)
private theorem s49_50 : Sum (candidate 19) 42177 192 7035 := checked (by decide +kernel)
private theorem s48_50 : Sum (candidate 19) 41985 384 2738 := join (a:=41985) (n:=192) (m:=192) (z:=(-4297)) (w:=7035) s48_49 s49_50
private theorem s50_51 : Sum (candidate 19) 42369 192 10080 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 19) 42561 192 (-3318) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 19) 42369 384 6762 := join (a:=42369) (n:=192) (m:=192) (z:=10080) (w:=(-3318)) s50_51 s51_52
private theorem s48_52 : Sum (candidate 19) 41985 768 9500 := join (a:=41985) (n:=384) (m:=384) (z:=2738) (w:=6762) s48_50 s50_52
private theorem s45_52 : Sum (candidate 19) 41409 1344 (-66856) := join (a:=41409) (n:=576) (m:=768) (z:=(-76356)) (w:=9500) s45_48 s48_52
private theorem s39_52 : Sum (candidate 19) 40257 2496 (-234692) := join (a:=40257) (n:=1152) (m:=1344) (z:=(-167836)) (w:=(-66856)) s39_45 s45_52
private theorem s26_52 : Sum (candidate 19) 37761 4992 (-392205) := join (a:=37761) (n:=2496) (m:=2496) (z:=(-157513)) (w:=(-234692)) s26_39 s39_52
private theorem s0_52 : Sum (candidate 19) 32769 9984 (-862168) := join (a:=32769) (n:=4992) (m:=4992) (z:=(-469963)) (w:=(-392205)) s0_26 s26_52
private theorem s52_53 : Sum (candidate 19) 42753 192 (-13762) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 19) 42945 192 (-14216) := checked (by decide +kernel)
private theorem s54_55 : Sum (candidate 19) 43137 192 (-19346) := checked (by decide +kernel)
private theorem s53_55 : Sum (candidate 19) 42945 384 (-33562) := join (a:=42945) (n:=192) (m:=192) (z:=(-14216)) (w:=(-19346)) s53_54 s54_55
private theorem s52_55 : Sum (candidate 19) 42753 576 (-47324) := join (a:=42753) (n:=192) (m:=384) (z:=(-13762)) (w:=(-33562)) s52_53 s53_55
private theorem s55_56 : Sum (candidate 19) 43329 192 (-8246) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 19) 43521 192 (-9024) := checked (by decide +kernel)
private theorem s57_58 : Sum (candidate 19) 43713 192 (-24727) := checked (by decide +kernel)
private theorem s56_58 : Sum (candidate 19) 43521 384 (-33751) := join (a:=43521) (n:=192) (m:=192) (z:=(-9024)) (w:=(-24727)) s56_57 s57_58
private theorem s55_58 : Sum (candidate 19) 43329 576 (-41997) := join (a:=43329) (n:=192) (m:=384) (z:=(-8246)) (w:=(-33751)) s55_56 s56_58
private theorem s52_58 : Sum (candidate 19) 42753 1152 (-89321) := join (a:=42753) (n:=576) (m:=576) (z:=(-47324)) (w:=(-41997)) s52_55 s55_58
private theorem s58_59 : Sum (candidate 19) 43905 192 (-29125) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 19) 44097 192 (-31159) := checked (by decide +kernel)
private theorem s60_61 : Sum (candidate 19) 44289 192 (-29295) := checked (by decide +kernel)
private theorem s59_61 : Sum (candidate 19) 44097 384 (-60454) := join (a:=44097) (n:=192) (m:=192) (z:=(-31159)) (w:=(-29295)) s59_60 s60_61
private theorem s58_61 : Sum (candidate 19) 43905 576 (-89579) := join (a:=43905) (n:=192) (m:=384) (z:=(-29125)) (w:=(-60454)) s58_59 s59_61
private theorem s61_62 : Sum (candidate 19) 44481 192 (-14052) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 19) 44673 192 2010 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 19) 44481 384 (-12042) := join (a:=44481) (n:=192) (m:=192) (z:=(-14052)) (w:=2010) s61_62 s62_63
private theorem s63_64 : Sum (candidate 19) 44865 192 (-9163) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 19) 45057 192 (-10623) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 19) 44865 384 (-19786) := join (a:=44865) (n:=192) (m:=192) (z:=(-9163)) (w:=(-10623)) s63_64 s64_65
private theorem s61_65 : Sum (candidate 19) 44481 768 (-31828) := join (a:=44481) (n:=384) (m:=384) (z:=(-12042)) (w:=(-19786)) s61_63 s63_65
private theorem s58_65 : Sum (candidate 19) 43905 1344 (-121407) := join (a:=43905) (n:=576) (m:=768) (z:=(-89579)) (w:=(-31828)) s58_61 s61_65
private theorem s52_65 : Sum (candidate 19) 42753 2496 (-210728) := join (a:=42753) (n:=1152) (m:=1344) (z:=(-89321)) (w:=(-121407)) s52_58 s58_65
private theorem s65_66 : Sum (candidate 19) 45249 192 4373 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 19) 45441 192 14459 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 19) 45633 192 11966 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 19) 45441 384 26425 := join (a:=45441) (n:=192) (m:=192) (z:=14459) (w:=11966) s66_67 s67_68
private theorem s65_68 : Sum (candidate 19) 45249 576 30798 := join (a:=45249) (n:=192) (m:=384) (z:=4373) (w:=26425) s65_66 s66_68
private theorem s68_69 : Sum (candidate 19) 45825 192 6973 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 19) 46017 192 (-2567) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 19) 46209 192 (-7724) := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 19) 46017 384 (-10291) := join (a:=46017) (n:=192) (m:=192) (z:=(-2567)) (w:=(-7724)) s69_70 s70_71
private theorem s68_71 : Sum (candidate 19) 45825 576 (-3318) := join (a:=45825) (n:=192) (m:=384) (z:=6973) (w:=(-10291)) s68_69 s69_71
private theorem s65_71 : Sum (candidate 19) 45249 1152 27480 := join (a:=45249) (n:=576) (m:=576) (z:=30798) (w:=(-3318)) s65_68 s68_71
private theorem s71_72 : Sum (candidate 19) 46401 192 4813 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 19) 46593 192 12674 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 19) 46785 192 7814 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 19) 46593 384 20488 := join (a:=46593) (n:=192) (m:=192) (z:=12674) (w:=7814) s72_73 s73_74
private theorem s71_74 : Sum (candidate 19) 46401 576 25301 := join (a:=46401) (n:=192) (m:=384) (z:=4813) (w:=20488) s71_72 s72_74
private theorem s74_75 : Sum (candidate 19) 46977 192 436 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 19) 47169 192 2534 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 19) 46977 384 2970 := join (a:=46977) (n:=192) (m:=192) (z:=436) (w:=2534) s74_75 s75_76
private theorem s76_77 : Sum (candidate 19) 47361 192 21965 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 19) 47553 192 32591 := checked (by decide +kernel)
private theorem s76_78 : Sum (candidate 19) 47361 384 54556 := join (a:=47361) (n:=192) (m:=192) (z:=21965) (w:=32591) s76_77 s77_78
private theorem s74_78 : Sum (candidate 19) 46977 768 57526 := join (a:=46977) (n:=384) (m:=384) (z:=2970) (w:=54556) s74_76 s76_78
private theorem s71_78 : Sum (candidate 19) 46401 1344 82827 := join (a:=46401) (n:=576) (m:=768) (z:=25301) (w:=57526) s71_74 s74_78
private theorem s65_78 : Sum (candidate 19) 45249 2496 110307 := join (a:=45249) (n:=1152) (m:=1344) (z:=27480) (w:=82827) s65_71 s71_78
private theorem s52_78 : Sum (candidate 19) 42753 4992 (-100421) := join (a:=42753) (n:=2496) (m:=2496) (z:=(-210728)) (w:=110307) s52_65 s65_78
private theorem s78_79 : Sum (candidate 19) 47745 192 39444 := checked (by decide +kernel)
private theorem s79_80 : Sum (candidate 19) 47937 192 29085 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 19) 48129 192 46761 := checked (by decide +kernel)
private theorem s79_81 : Sum (candidate 19) 47937 384 75846 := join (a:=47937) (n:=192) (m:=192) (z:=29085) (w:=46761) s79_80 s80_81
private theorem s78_81 : Sum (candidate 19) 47745 576 115290 := join (a:=47745) (n:=192) (m:=384) (z:=39444) (w:=75846) s78_79 s79_81
private theorem s81_82 : Sum (candidate 19) 48321 192 53911 := checked (by decide +kernel)
private theorem s82_83 : Sum (candidate 19) 48513 192 49281 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 19) 48705 192 64070 := checked (by decide +kernel)
private theorem s82_84 : Sum (candidate 19) 48513 384 113351 := join (a:=48513) (n:=192) (m:=192) (z:=49281) (w:=64070) s82_83 s83_84
private theorem s81_84 : Sum (candidate 19) 48321 576 167262 := join (a:=48321) (n:=192) (m:=384) (z:=53911) (w:=113351) s81_82 s82_84
private theorem s78_84 : Sum (candidate 19) 47745 1152 282552 := join (a:=47745) (n:=576) (m:=576) (z:=115290) (w:=167262) s78_81 s81_84
private theorem s84_85 : Sum (candidate 19) 48897 192 66846 := checked (by decide +kernel)
private theorem s85_86 : Sum (candidate 19) 49089 192 68893 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 19) 49281 192 76926 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 19) 49089 384 145819 := join (a:=49089) (n:=192) (m:=192) (z:=68893) (w:=76926) s85_86 s86_87
private theorem s84_87 : Sum (candidate 19) 48897 576 212665 := join (a:=48897) (n:=192) (m:=384) (z:=66846) (w:=145819) s84_85 s85_87
private theorem s87_88 : Sum (candidate 19) 49473 192 71701 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 19) 49665 192 67346 := checked (by decide +kernel)
private theorem s87_89 : Sum (candidate 19) 49473 384 139047 := join (a:=49473) (n:=192) (m:=192) (z:=71701) (w:=67346) s87_88 s88_89
private theorem s89_90 : Sum (candidate 19) 49857 192 68670 := checked (by decide +kernel)
private theorem s90_91 : Sum (candidate 19) 50049 192 53800 := checked (by decide +kernel)
private theorem s89_91 : Sum (candidate 19) 49857 384 122470 := join (a:=49857) (n:=192) (m:=192) (z:=68670) (w:=53800) s89_90 s90_91
private theorem s87_91 : Sum (candidate 19) 49473 768 261517 := join (a:=49473) (n:=384) (m:=384) (z:=139047) (w:=122470) s87_89 s89_91
private theorem s84_91 : Sum (candidate 19) 48897 1344 474182 := join (a:=48897) (n:=576) (m:=768) (z:=212665) (w:=261517) s84_87 s87_91
private theorem s78_91 : Sum (candidate 19) 47745 2496 756734 := join (a:=47745) (n:=1152) (m:=1344) (z:=282552) (w:=474182) s78_84 s84_91
private theorem s91_92 : Sum (candidate 19) 50241 192 49969 := checked (by decide +kernel)
private theorem s92_93 : Sum (candidate 19) 50433 192 46053 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 19) 50625 192 38213 := checked (by decide +kernel)
private theorem s92_94 : Sum (candidate 19) 50433 384 84266 := join (a:=50433) (n:=192) (m:=192) (z:=46053) (w:=38213) s92_93 s93_94
private theorem s91_94 : Sum (candidate 19) 50241 576 134235 := join (a:=50241) (n:=192) (m:=384) (z:=49969) (w:=84266) s91_92 s92_94
private theorem s94_95 : Sum (candidate 19) 50817 192 26312 := checked (by decide +kernel)
private theorem s95_96 : Sum (candidate 19) 51009 192 13157 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 19) 51201 192 13551 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 19) 51009 384 26708 := join (a:=51009) (n:=192) (m:=192) (z:=13157) (w:=13551) s95_96 s96_97
private theorem s94_97 : Sum (candidate 19) 50817 576 53020 := join (a:=50817) (n:=192) (m:=384) (z:=26312) (w:=26708) s94_95 s95_97
private theorem s91_97 : Sum (candidate 19) 50241 1152 187255 := join (a:=50241) (n:=576) (m:=576) (z:=134235) (w:=53020) s91_94 s94_97
private theorem s97_98 : Sum (candidate 19) 51393 192 13002 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 19) 51585 192 24597 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 19) 51777 192 32909 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 19) 51585 384 57506 := join (a:=51585) (n:=192) (m:=192) (z:=24597) (w:=32909) s98_99 s99_100
private theorem s97_100 : Sum (candidate 19) 51393 576 70508 := join (a:=51393) (n:=192) (m:=384) (z:=13002) (w:=57506) s97_98 s98_100
private theorem s100_101 : Sum (candidate 19) 51969 192 31945 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 19) 52161 192 28185 := checked (by decide +kernel)
private theorem s100_102 : Sum (candidate 19) 51969 384 60130 := join (a:=51969) (n:=192) (m:=192) (z:=31945) (w:=28185) s100_101 s101_102
private theorem s102_103 : Sum (candidate 19) 52353 192 38359 := checked (by decide +kernel)
private theorem s103_104 : Sum (candidate 19) 52545 117 25199 := checked (by decide +kernel)
private theorem s102_104 : Sum (candidate 19) 52353 309 63558 := join (a:=52353) (n:=192) (m:=117) (z:=38359) (w:=25199) s102_103 s103_104
private theorem s100_104 : Sum (candidate 19) 51969 693 123688 := join (a:=51969) (n:=384) (m:=309) (z:=60130) (w:=63558) s100_102 s102_104
private theorem s97_104 : Sum (candidate 19) 51393 1269 194196 := join (a:=51393) (n:=576) (m:=693) (z:=70508) (w:=123688) s97_100 s100_104
private theorem s91_104 : Sum (candidate 19) 50241 2421 381451 := join (a:=50241) (n:=1152) (m:=1269) (z:=187255) (w:=194196) s91_97 s97_104
private theorem s78_104 : Sum (candidate 19) 47745 4917 1138185 := join (a:=47745) (n:=2496) (m:=2421) (z:=756734) (w:=381451) s78_91 s91_104
private theorem s52_104 : Sum (candidate 19) 42753 9909 1037764 := join (a:=42753) (n:=4992) (m:=4917) (z:=(-100421)) (w:=1138185) s52_78 s78_104
private theorem s0_104 : Sum (candidate 19) 32769 19893 175596 := join (a:=32769) (n:=9984) (m:=9909) (z:=(-862168)) (w:=1037764) s0_52 s52_104
public theorem bound : Sum (candidate 19) 32769 19893 175596 := s0_104
end ButheNumeric.Rect.RectHead19Part01
