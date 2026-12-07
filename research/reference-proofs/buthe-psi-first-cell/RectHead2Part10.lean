module
public import RectOps
namespace ButheNumeric.Rect.RectHead2Part10
private theorem s0_1 : Sum (candidate 2) 327681 192 (-53278) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 2) 327873 192 (-51077) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 2) 327681 384 (-104355) := join (a:=327681) (n:=192) (m:=192) (z:=(-53278)) (w:=(-51077)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 2) 328065 192 (-50257) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 2) 328257 192 (-46580) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 2) 328449 192 (-47654) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 2) 328257 384 (-94234) := join (a:=328257) (n:=192) (m:=192) (z:=(-46580)) (w:=(-47654)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 2) 328065 576 (-144491) := join (a:=328065) (n:=192) (m:=384) (z:=(-50257)) (w:=(-94234)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 2) 327681 960 (-248846) := join (a:=327681) (n:=384) (m:=576) (z:=(-104355)) (w:=(-144491)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 2) 328641 192 (-54197) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 2) 328833 192 (-55216) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 2) 328641 384 (-109413) := join (a:=328641) (n:=192) (m:=192) (z:=(-54197)) (w:=(-55216)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 2) 329025 192 (-57385) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 2) 329217 192 (-63823) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 2) 329409 192 (-63215) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 2) 329217 384 (-127038) := join (a:=329217) (n:=192) (m:=192) (z:=(-63823)) (w:=(-63215)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 2) 329025 576 (-184423) := join (a:=329025) (n:=192) (m:=384) (z:=(-57385)) (w:=(-127038)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 2) 328641 960 (-293836) := join (a:=328641) (n:=384) (m:=576) (z:=(-109413)) (w:=(-184423)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 2) 327681 1920 (-542682) := join (a:=327681) (n:=960) (m:=960) (z:=(-248846)) (w:=(-293836)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 2) 329601 192 (-63655) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 2) 329793 192 (-58619) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 2) 329601 384 (-122274) := join (a:=329601) (n:=192) (m:=192) (z:=(-63655)) (w:=(-58619)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 2) 329985 192 (-62232) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 2) 330177 192 (-63176) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 2) 330369 192 (-59725) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 2) 330177 384 (-122901) := join (a:=330177) (n:=192) (m:=192) (z:=(-63176)) (w:=(-59725)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 2) 329985 576 (-185133) := join (a:=329985) (n:=192) (m:=384) (z:=(-62232)) (w:=(-122901)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 2) 329601 960 (-307407) := join (a:=329601) (n:=384) (m:=576) (z:=(-122274)) (w:=(-185133)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 2) 330561 192 (-59991) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 2) 330753 192 (-64834) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 2) 330945 192 (-65930) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 2) 330753 384 (-130764) := join (a:=330753) (n:=192) (m:=192) (z:=(-64834)) (w:=(-65930)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 2) 330561 576 (-190755) := join (a:=330561) (n:=192) (m:=384) (z:=(-59991)) (w:=(-130764)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 2) 331137 192 (-65785) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 2) 331329 192 (-59513) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 2) 331521 192 (-59682) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 2) 331329 384 (-119195) := join (a:=331329) (n:=192) (m:=192) (z:=(-59513)) (w:=(-59682)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 2) 331137 576 (-184980) := join (a:=331137) (n:=192) (m:=384) (z:=(-65785)) (w:=(-119195)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 2) 330561 1152 (-375735) := join (a:=330561) (n:=576) (m:=576) (z:=(-190755)) (w:=(-184980)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 2) 329601 2112 (-683142) := join (a:=329601) (n:=960) (m:=1152) (z:=(-307407)) (w:=(-375735)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 2) 327681 4032 (-1225824) := join (a:=327681) (n:=1920) (m:=2112) (z:=(-542682)) (w:=(-683142)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 2) 331713 192 (-59171) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 2) 331905 192 (-57400) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 2) 331713 384 (-116571) := join (a:=331713) (n:=192) (m:=192) (z:=(-59171)) (w:=(-57400)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 2) 332097 192 (-55647) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 2) 332289 192 (-52311) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 2) 332481 192 (-57516) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 2) 332289 384 (-109827) := join (a:=332289) (n:=192) (m:=192) (z:=(-52311)) (w:=(-57516)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 2) 332097 576 (-165474) := join (a:=332097) (n:=192) (m:=384) (z:=(-55647)) (w:=(-109827)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 2) 331713 960 (-282045) := join (a:=331713) (n:=384) (m:=576) (z:=(-116571)) (w:=(-165474)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 2) 332673 192 (-62123) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 2) 332865 192 (-66679) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 2) 332673 384 (-128802) := join (a:=332673) (n:=192) (m:=192) (z:=(-62123)) (w:=(-66679)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 2) 333057 192 (-63380) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 2) 333249 192 (-58567) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 2) 333441 192 (-60226) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 2) 333249 384 (-118793) := join (a:=333249) (n:=192) (m:=192) (z:=(-58567)) (w:=(-60226)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 2) 333057 576 (-182173) := join (a:=333057) (n:=192) (m:=384) (z:=(-63380)) (w:=(-118793)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 2) 332673 960 (-310975) := join (a:=332673) (n:=384) (m:=576) (z:=(-128802)) (w:=(-182173)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 2) 331713 1920 (-593020) := join (a:=331713) (n:=960) (m:=960) (z:=(-282045)) (w:=(-310975)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 2) 333633 192 (-63802) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 2) 333825 192 (-71799) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 2) 333633 384 (-135601) := join (a:=333633) (n:=192) (m:=192) (z:=(-63802)) (w:=(-71799)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 2) 334017 192 (-70765) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 2) 334209 192 (-66977) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 2) 334401 192 (-64692) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 2) 334209 384 (-131669) := join (a:=334209) (n:=192) (m:=192) (z:=(-66977)) (w:=(-64692)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 2) 334017 576 (-202434) := join (a:=334017) (n:=192) (m:=384) (z:=(-70765)) (w:=(-131669)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 2) 333633 960 (-338035) := join (a:=333633) (n:=384) (m:=576) (z:=(-135601)) (w:=(-202434)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 2) 334593 192 (-56572) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 2) 334785 192 (-50305) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 2) 334977 192 (-51689) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 2) 334785 384 (-101994) := join (a:=334785) (n:=192) (m:=192) (z:=(-50305)) (w:=(-51689)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 2) 334593 576 (-158566) := join (a:=334593) (n:=192) (m:=384) (z:=(-56572)) (w:=(-101994)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 2) 335169 192 (-54990) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 2) 335361 192 (-47650) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 2) 335553 192 (-45755) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 2) 335361 384 (-93405) := join (a:=335361) (n:=192) (m:=192) (z:=(-47650)) (w:=(-45755)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 2) 335169 576 (-148395) := join (a:=335169) (n:=192) (m:=384) (z:=(-54990)) (w:=(-93405)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 2) 334593 1152 (-306961) := join (a:=334593) (n:=576) (m:=576) (z:=(-158566)) (w:=(-148395)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 2) 333633 2112 (-644996) := join (a:=333633) (n:=960) (m:=1152) (z:=(-338035)) (w:=(-306961)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 2) 331713 4032 (-1238016) := join (a:=331713) (n:=1920) (m:=2112) (z:=(-593020)) (w:=(-644996)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 2) 327681 8064 (-2463840) := join (a:=327681) (n:=4032) (m:=4032) (z:=(-1225824)) (w:=(-1238016)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 2) 335745 192 (-34585) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 2) 335937 192 (-27431) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 2) 335745 384 (-62016) := join (a:=335745) (n:=192) (m:=192) (z:=(-34585)) (w:=(-27431)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 2) 336129 192 (-23723) := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 2) 336321 192 (-22520) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 2) 336513 192 (-23654) := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 2) 336321 384 (-46174) := join (a:=336321) (n:=192) (m:=192) (z:=(-22520)) (w:=(-23654)) s45_46 s46_47
private theorem s44_47 : Sum (candidate 2) 336129 576 (-69897) := join (a:=336129) (n:=192) (m:=384) (z:=(-23723)) (w:=(-46174)) s44_45 s45_47
private theorem s42_47 : Sum (candidate 2) 335745 960 (-131913) := join (a:=335745) (n:=384) (m:=576) (z:=(-62016)) (w:=(-69897)) s42_44 s44_47
private theorem s47_48 : Sum (candidate 2) 336705 192 (-24677) := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 2) 336897 192 (-23078) := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 2) 336705 384 (-47755) := join (a:=336705) (n:=192) (m:=192) (z:=(-24677)) (w:=(-23078)) s47_48 s48_49
private theorem s49_50 : Sum (candidate 2) 337089 192 (-23471) := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 2) 337281 192 (-25013) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 2) 337473 192 (-22675) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 2) 337281 384 (-47688) := join (a:=337281) (n:=192) (m:=192) (z:=(-25013)) (w:=(-22675)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 2) 337089 576 (-71159) := join (a:=337089) (n:=192) (m:=384) (z:=(-23471)) (w:=(-47688)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 2) 336705 960 (-118914) := join (a:=336705) (n:=384) (m:=576) (z:=(-47755)) (w:=(-71159)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 2) 335745 1920 (-250827) := join (a:=335745) (n:=960) (m:=960) (z:=(-131913)) (w:=(-118914)) s42_47 s47_52
private theorem s52_53 : Sum (candidate 2) 337665 192 (-16837) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 2) 337857 192 (-14405) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 2) 337665 384 (-31242) := join (a:=337665) (n:=192) (m:=192) (z:=(-16837)) (w:=(-14405)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 2) 338049 192 (-13230) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 2) 338241 192 (-13923) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 2) 338433 192 (-7519) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 2) 338241 384 (-21442) := join (a:=338241) (n:=192) (m:=192) (z:=(-13923)) (w:=(-7519)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 2) 338049 576 (-34672) := join (a:=338049) (n:=192) (m:=384) (z:=(-13230)) (w:=(-21442)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 2) 337665 960 (-65914) := join (a:=337665) (n:=384) (m:=576) (z:=(-31242)) (w:=(-34672)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 2) 338625 192 (-4708) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 2) 338817 192 (-9622) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 2) 339009 192 (-13023) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 2) 338817 384 (-22645) := join (a:=338817) (n:=192) (m:=192) (z:=(-9622)) (w:=(-13023)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 2) 338625 576 (-27353) := join (a:=338625) (n:=192) (m:=384) (z:=(-4708)) (w:=(-22645)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 2) 339201 192 (-13345) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 2) 339393 192 (-5685) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 2) 339585 192 307 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 2) 339393 384 (-5378) := join (a:=339393) (n:=192) (m:=192) (z:=(-5685)) (w:=307) s61_62 s62_63
private theorem s60_63 : Sum (candidate 2) 339201 576 (-18723) := join (a:=339201) (n:=192) (m:=384) (z:=(-13345)) (w:=(-5378)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 2) 338625 1152 (-46076) := join (a:=338625) (n:=576) (m:=576) (z:=(-27353)) (w:=(-18723)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 2) 337665 2112 (-111990) := join (a:=337665) (n:=960) (m:=1152) (z:=(-65914)) (w:=(-46076)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 2) 335745 4032 (-362817) := join (a:=335745) (n:=1920) (m:=2112) (z:=(-250827)) (w:=(-111990)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 2) 339777 192 (-767) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 2) 339969 192 (-8857) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 2) 339777 384 (-9624) := join (a:=339777) (n:=192) (m:=192) (z:=(-767)) (w:=(-8857)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 2) 340161 192 (-13768) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 2) 340353 192 (-13318) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 2) 340545 192 (-15528) := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 2) 340353 384 (-28846) := join (a:=340353) (n:=192) (m:=192) (z:=(-13318)) (w:=(-15528)) s66_67 s67_68
private theorem s65_68 : Sum (candidate 2) 340161 576 (-42614) := join (a:=340161) (n:=192) (m:=384) (z:=(-13768)) (w:=(-28846)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 2) 339777 960 (-52238) := join (a:=339777) (n:=384) (m:=576) (z:=(-9624)) (w:=(-42614)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 2) 340737 192 (-17355) := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 2) 340929 192 (-14651) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 2) 341121 192 (-13603) := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 2) 340929 384 (-28254) := join (a:=340929) (n:=192) (m:=192) (z:=(-14651)) (w:=(-13603)) s69_70 s70_71
private theorem s68_71 : Sum (candidate 2) 340737 576 (-45609) := join (a:=340737) (n:=192) (m:=384) (z:=(-17355)) (w:=(-28254)) s68_69 s69_71
private theorem s71_72 : Sum (candidate 2) 341313 192 (-13155) := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 2) 341505 192 (-13667) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 2) 341697 192 (-17172) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 2) 341505 384 (-30839) := join (a:=341505) (n:=192) (m:=192) (z:=(-13667)) (w:=(-17172)) s72_73 s73_74
private theorem s71_74 : Sum (candidate 2) 341313 576 (-43994) := join (a:=341313) (n:=192) (m:=384) (z:=(-13155)) (w:=(-30839)) s71_72 s72_74
private theorem s68_74 : Sum (candidate 2) 340737 1152 (-89603) := join (a:=340737) (n:=576) (m:=576) (z:=(-45609)) (w:=(-43994)) s68_71 s71_74
private theorem s63_74 : Sum (candidate 2) 339777 2112 (-141841) := join (a:=339777) (n:=960) (m:=1152) (z:=(-52238)) (w:=(-89603)) s63_68 s68_74
private theorem s74_75 : Sum (candidate 2) 341889 192 (-17739) := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 2) 342081 192 (-13728) := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 2) 341889 384 (-31467) := join (a:=341889) (n:=192) (m:=192) (z:=(-17739)) (w:=(-13728)) s74_75 s75_76
private theorem s76_77 : Sum (candidate 2) 342273 192 (-10104) := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 2) 342465 192 (-12190) := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 2) 342657 192 (-18618) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 2) 342465 384 (-30808) := join (a:=342465) (n:=192) (m:=192) (z:=(-12190)) (w:=(-18618)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 2) 342273 576 (-40912) := join (a:=342273) (n:=192) (m:=384) (z:=(-10104)) (w:=(-30808)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 2) 341889 960 (-72379) := join (a:=341889) (n:=384) (m:=576) (z:=(-31467)) (w:=(-40912)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 2) 342849 192 (-18699) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 2) 343041 192 (-23645) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 2) 343233 192 (-22748) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 2) 343041 384 (-46393) := join (a:=343041) (n:=192) (m:=192) (z:=(-23645)) (w:=(-22748)) s80_81 s81_82
private theorem s79_82 : Sum (candidate 2) 342849 576 (-65092) := join (a:=342849) (n:=192) (m:=384) (z:=(-18699)) (w:=(-46393)) s79_80 s80_82
private theorem s82_83 : Sum (candidate 2) 343425 192 (-15991) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 2) 343617 192 (-8804) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 2) 343809 192 (-4682) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 2) 343617 384 (-13486) := join (a:=343617) (n:=192) (m:=192) (z:=(-8804)) (w:=(-4682)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 2) 343425 576 (-29477) := join (a:=343425) (n:=192) (m:=384) (z:=(-15991)) (w:=(-13486)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 2) 342849 1152 (-94569) := join (a:=342849) (n:=576) (m:=576) (z:=(-65092)) (w:=(-29477)) s79_82 s82_85
private theorem s74_85 : Sum (candidate 2) 341889 2112 (-166948) := join (a:=341889) (n:=960) (m:=1152) (z:=(-72379)) (w:=(-94569)) s74_79 s79_85
private theorem s63_85 : Sum (candidate 2) 339777 4224 (-308789) := join (a:=339777) (n:=2112) (m:=2112) (z:=(-141841)) (w:=(-166948)) s63_74 s74_85
private theorem s42_85 : Sum (candidate 2) 335745 8256 (-671606) := join (a:=335745) (n:=4032) (m:=4224) (z:=(-362817)) (w:=(-308789)) s42_63 s63_85
private theorem s0_85 : Sum (candidate 2) 327681 16320 (-3135446) := join (a:=327681) (n:=8064) (m:=8256) (z:=(-2463840)) (w:=(-671606)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 2) 344001 192 (-2930) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 2) 344193 192 (-4974) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 2) 344001 384 (-7904) := join (a:=344001) (n:=192) (m:=192) (z:=(-2930)) (w:=(-4974)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 2) 344385 192 (-3636) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 2) 344577 192 (-2632) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 2) 344769 192 133 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 2) 344577 384 (-2499) := join (a:=344577) (n:=192) (m:=192) (z:=(-2632)) (w:=133) s88_89 s89_90
private theorem s87_90 : Sum (candidate 2) 344385 576 (-6135) := join (a:=344385) (n:=192) (m:=384) (z:=(-3636)) (w:=(-2499)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 2) 344001 960 (-14039) := join (a:=344001) (n:=384) (m:=576) (z:=(-7904)) (w:=(-6135)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 2) 344961 192 (-4167) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 2) 345153 192 (-6263) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 2) 344961 384 (-10430) := join (a:=344961) (n:=192) (m:=192) (z:=(-4167)) (w:=(-6263)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 2) 345345 192 (-9299) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 2) 345537 192 (-9041) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 2) 345729 192 (-12848) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 2) 345537 384 (-21889) := join (a:=345537) (n:=192) (m:=192) (z:=(-9041)) (w:=(-12848)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 2) 345345 576 (-31188) := join (a:=345345) (n:=192) (m:=384) (z:=(-9299)) (w:=(-21889)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 2) 344961 960 (-41618) := join (a:=344961) (n:=384) (m:=576) (z:=(-10430)) (w:=(-31188)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 2) 344001 1920 (-55657) := join (a:=344001) (n:=960) (m:=960) (z:=(-14039)) (w:=(-41618)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 2) 345921 192 (-12714) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 2) 346113 192 (-13005) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 2) 345921 384 (-25719) := join (a:=345921) (n:=192) (m:=192) (z:=(-12714)) (w:=(-13005)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 2) 346305 192 (-12054) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 2) 346497 192 (-9512) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 2) 346689 192 (-17675) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 2) 346497 384 (-27187) := join (a:=346497) (n:=192) (m:=192) (z:=(-9512)) (w:=(-17675)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 2) 346305 576 (-39241) := join (a:=346305) (n:=192) (m:=384) (z:=(-12054)) (w:=(-27187)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 2) 345921 960 (-64960) := join (a:=345921) (n:=384) (m:=576) (z:=(-25719)) (w:=(-39241)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 2) 346881 192 (-18952) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 2) 347073 192 (-19427) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 2) 347265 192 (-19244) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 2) 347073 384 (-38671) := join (a:=347073) (n:=192) (m:=192) (z:=(-19427)) (w:=(-19244)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 2) 346881 576 (-57623) := join (a:=346881) (n:=192) (m:=384) (z:=(-18952)) (w:=(-38671)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 2) 347457 192 (-13960) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 2) 347649 192 (-12658) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 2) 347841 192 (-12808) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 2) 347649 384 (-25466) := join (a:=347649) (n:=192) (m:=192) (z:=(-12658)) (w:=(-12808)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 2) 347457 576 (-39426) := join (a:=347457) (n:=192) (m:=384) (z:=(-13960)) (w:=(-25466)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 2) 346881 1152 (-97049) := join (a:=346881) (n:=576) (m:=576) (z:=(-57623)) (w:=(-39426)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 2) 345921 2112 (-162009) := join (a:=345921) (n:=960) (m:=1152) (z:=(-64960)) (w:=(-97049)) s95_100 s100_106
private theorem s85_106 : Sum (candidate 2) 344001 4032 (-217666) := join (a:=344001) (n:=1920) (m:=2112) (z:=(-55657)) (w:=(-162009)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 2) 348033 192 (-12006) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 2) 348225 192 (-10576) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 2) 348033 384 (-22582) := join (a:=348033) (n:=192) (m:=192) (z:=(-12006)) (w:=(-10576)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 2) 348417 192 (-7228) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 2) 348609 192 (-5795) := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 2) 348801 192 (-12082) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 2) 348609 384 (-17877) := join (a:=348609) (n:=192) (m:=192) (z:=(-5795)) (w:=(-12082)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 2) 348417 576 (-25105) := join (a:=348417) (n:=192) (m:=384) (z:=(-7228)) (w:=(-17877)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 2) 348033 960 (-47687) := join (a:=348033) (n:=384) (m:=576) (z:=(-22582)) (w:=(-25105)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 2) 348993 192 (-5253) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 2) 349185 192 (-758) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 2) 349377 192 5069 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 2) 349185 384 4311 := join (a:=349185) (n:=192) (m:=192) (z:=(-758)) (w:=5069) s112_113 s113_114
private theorem s111_114 : Sum (candidate 2) 348993 576 (-942) := join (a:=348993) (n:=192) (m:=384) (z:=(-5253)) (w:=4311) s111_112 s112_114
private theorem s114_115 : Sum (candidate 2) 349569 192 2241 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 2) 349761 192 6448 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 2) 349953 192 10294 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 2) 349761 384 16742 := join (a:=349761) (n:=192) (m:=192) (z:=6448) (w:=10294) s115_116 s116_117
private theorem s114_117 : Sum (candidate 2) 349569 576 18983 := join (a:=349569) (n:=192) (m:=384) (z:=2241) (w:=16742) s114_115 s115_117
private theorem s111_117 : Sum (candidate 2) 348993 1152 18041 := join (a:=348993) (n:=576) (m:=576) (z:=(-942)) (w:=18983) s111_114 s114_117
private theorem s106_117 : Sum (candidate 2) 348033 2112 (-29646) := join (a:=348033) (n:=960) (m:=1152) (z:=(-47687)) (w:=18041) s106_111 s111_117
private theorem s117_118 : Sum (candidate 2) 350145 192 9430 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 2) 350337 192 9592 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 2) 350145 384 19022 := join (a:=350145) (n:=192) (m:=192) (z:=9430) (w:=9592) s117_118 s118_119
private theorem s119_120 : Sum (candidate 2) 350529 192 11625 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 2) 350721 192 10185 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 2) 350913 192 11259 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 2) 350721 384 21444 := join (a:=350721) (n:=192) (m:=192) (z:=10185) (w:=11259) s120_121 s121_122
private theorem s119_122 : Sum (candidate 2) 350529 576 33069 := join (a:=350529) (n:=192) (m:=384) (z:=11625) (w:=21444) s119_120 s120_122
private theorem s117_122 : Sum (candidate 2) 350145 960 52091 := join (a:=350145) (n:=384) (m:=576) (z:=19022) (w:=33069) s117_119 s119_122
private theorem s122_123 : Sum (candidate 2) 351105 192 11903 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 2) 351297 192 10645 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 2) 351489 192 6766 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 2) 351297 384 17411 := join (a:=351297) (n:=192) (m:=192) (z:=10645) (w:=6766) s123_124 s124_125
private theorem s122_125 : Sum (candidate 2) 351105 576 29314 := join (a:=351105) (n:=192) (m:=384) (z:=11903) (w:=17411) s122_123 s123_125
private theorem s125_126 : Sum (candidate 2) 351681 192 2793 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 2) 351873 192 (-713) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 2) 352065 192 (-976) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 2) 351873 384 (-1689) := join (a:=351873) (n:=192) (m:=192) (z:=(-713)) (w:=(-976)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 2) 351681 576 1104 := join (a:=351681) (n:=192) (m:=384) (z:=2793) (w:=(-1689)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 2) 351105 1152 30418 := join (a:=351105) (n:=576) (m:=576) (z:=29314) (w:=1104) s122_125 s125_128
private theorem s117_128 : Sum (candidate 2) 350145 2112 82509 := join (a:=350145) (n:=960) (m:=1152) (z:=52091) (w:=30418) s117_122 s122_128
private theorem s106_128 : Sum (candidate 2) 348033 4224 52863 := join (a:=348033) (n:=2112) (m:=2112) (z:=(-29646)) (w:=82509) s106_117 s117_128
private theorem s85_128 : Sum (candidate 2) 344001 8256 (-164803) := join (a:=344001) (n:=4032) (m:=4224) (z:=(-217666)) (w:=52863) s85_106 s106_128
private theorem s128_129 : Sum (candidate 2) 352257 192 (-4403) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 2) 352449 192 (-8845) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 2) 352257 384 (-13248) := join (a:=352257) (n:=192) (m:=192) (z:=(-4403)) (w:=(-8845)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 2) 352641 192 (-6308) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 2) 352833 192 (-3007) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 2) 353025 192 (-2042) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 2) 352833 384 (-5049) := join (a:=352833) (n:=192) (m:=192) (z:=(-3007)) (w:=(-2042)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 2) 352641 576 (-11357) := join (a:=352641) (n:=192) (m:=384) (z:=(-6308)) (w:=(-5049)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 2) 352257 960 (-24605) := join (a:=352257) (n:=384) (m:=576) (z:=(-13248)) (w:=(-11357)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 2) 353217 192 (-9081) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 2) 353409 192 (-14522) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 2) 353217 384 (-23603) := join (a:=353217) (n:=192) (m:=192) (z:=(-9081)) (w:=(-14522)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 2) 353601 192 (-20833) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 2) 353793 192 (-23229) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 2) 353985 192 (-22005) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 2) 353793 384 (-45234) := join (a:=353793) (n:=192) (m:=192) (z:=(-23229)) (w:=(-22005)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 2) 353601 576 (-66067) := join (a:=353601) (n:=192) (m:=384) (z:=(-20833)) (w:=(-45234)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 2) 353217 960 (-89670) := join (a:=353217) (n:=384) (m:=576) (z:=(-23603)) (w:=(-66067)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 2) 352257 1920 (-114275) := join (a:=352257) (n:=960) (m:=960) (z:=(-24605)) (w:=(-89670)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 2) 354177 192 (-23819) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 2) 354369 192 (-24628) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 2) 354177 384 (-48447) := join (a:=354177) (n:=192) (m:=192) (z:=(-23819)) (w:=(-24628)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 2) 354561 192 (-29656) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 2) 354753 192 (-29446) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 2) 354945 192 (-31783) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 2) 354753 384 (-61229) := join (a:=354753) (n:=192) (m:=192) (z:=(-29446)) (w:=(-31783)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 2) 354561 576 (-90885) := join (a:=354561) (n:=192) (m:=384) (z:=(-29656)) (w:=(-61229)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 2) 354177 960 (-139332) := join (a:=354177) (n:=384) (m:=576) (z:=(-48447)) (w:=(-90885)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 2) 355137 192 (-34041) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 2) 355329 192 (-29628) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 2) 355521 192 (-35340) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 2) 355329 384 (-64968) := join (a:=355329) (n:=192) (m:=192) (z:=(-29628)) (w:=(-35340)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 2) 355137 576 (-99009) := join (a:=355137) (n:=192) (m:=384) (z:=(-34041)) (w:=(-64968)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 2) 355713 192 (-35050) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 2) 355905 192 (-37149) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 2) 356097 192 (-33818) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 2) 355905 384 (-70967) := join (a:=355905) (n:=192) (m:=192) (z:=(-37149)) (w:=(-33818)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 2) 355713 576 (-106017) := join (a:=355713) (n:=192) (m:=384) (z:=(-35050)) (w:=(-70967)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 2) 355137 1152 (-205026) := join (a:=355137) (n:=576) (m:=576) (z:=(-99009)) (w:=(-106017)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 2) 354177 2112 (-344358) := join (a:=354177) (n:=960) (m:=1152) (z:=(-139332)) (w:=(-205026)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 2) 352257 4032 (-458633) := join (a:=352257) (n:=1920) (m:=2112) (z:=(-114275)) (w:=(-344358)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 2) 356289 192 (-35498) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 2) 356481 192 (-41537) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 2) 356289 384 (-77035) := join (a:=356289) (n:=192) (m:=192) (z:=(-35498)) (w:=(-41537)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 2) 356673 192 (-39497) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 2) 356865 192 (-43674) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 2) 357057 192 (-46103) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 2) 356865 384 (-89777) := join (a:=356865) (n:=192) (m:=192) (z:=(-43674)) (w:=(-46103)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 2) 356673 576 (-129274) := join (a:=356673) (n:=192) (m:=384) (z:=(-39497)) (w:=(-89777)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 2) 356289 960 (-206309) := join (a:=356289) (n:=384) (m:=576) (z:=(-77035)) (w:=(-129274)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 2) 357249 192 (-38507) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 2) 357441 192 (-37023) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 2) 357633 192 (-33116) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 2) 357441 384 (-70139) := join (a:=357441) (n:=192) (m:=192) (z:=(-37023)) (w:=(-33116)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 2) 357249 576 (-108646) := join (a:=357249) (n:=192) (m:=384) (z:=(-38507)) (w:=(-70139)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 2) 357825 192 (-25980) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 2) 358017 192 (-19707) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 2) 358209 192 (-16088) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 2) 358017 384 (-35795) := join (a:=358017) (n:=192) (m:=192) (z:=(-19707)) (w:=(-16088)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 2) 357825 576 (-61775) := join (a:=357825) (n:=192) (m:=384) (z:=(-25980)) (w:=(-35795)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 2) 357249 1152 (-170421) := join (a:=357249) (n:=576) (m:=576) (z:=(-108646)) (w:=(-61775)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 2) 356289 2112 (-376730) := join (a:=356289) (n:=960) (m:=1152) (z:=(-206309)) (w:=(-170421)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 2) 358401 192 (-17012) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 2) 358593 192 (-18615) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 2) 358401 384 (-35627) := join (a:=358401) (n:=192) (m:=192) (z:=(-17012)) (w:=(-18615)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 2) 358785 192 (-17082) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 2) 358977 192 (-16460) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 2) 359169 192 (-17367) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 2) 358977 384 (-33827) := join (a:=358977) (n:=192) (m:=192) (z:=(-16460)) (w:=(-17367)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 2) 358785 576 (-50909) := join (a:=358785) (n:=192) (m:=384) (z:=(-17082)) (w:=(-33827)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 2) 358401 960 (-86536) := join (a:=358401) (n:=384) (m:=576) (z:=(-35627)) (w:=(-50909)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 2) 359361 192 (-19983) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 2) 359553 192 (-22469) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 2) 359745 192 (-23421) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 2) 359553 384 (-45890) := join (a:=359553) (n:=192) (m:=192) (z:=(-22469)) (w:=(-23421)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 2) 359361 576 (-65873) := join (a:=359361) (n:=192) (m:=384) (z:=(-19983)) (w:=(-45890)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 2) 359937 192 (-21106) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 2) 360129 192 (-19174) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 2) 360321 128 (-15576) := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 2) 360129 320 (-34750) := join (a:=360129) (n:=192) (m:=128) (z:=(-19174)) (w:=(-15576)) s169_170 s170_171
private theorem s168_171 : Sum (candidate 2) 359937 512 (-55856) := join (a:=359937) (n:=192) (m:=320) (z:=(-21106)) (w:=(-34750)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 2) 359361 1088 (-121729) := join (a:=359361) (n:=576) (m:=512) (z:=(-65873)) (w:=(-55856)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 2) 358401 2048 (-208265) := join (a:=358401) (n:=960) (m:=1088) (z:=(-86536)) (w:=(-121729)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 2) 356289 4160 (-584995) := join (a:=356289) (n:=2112) (m:=2048) (z:=(-376730)) (w:=(-208265)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 2) 352257 8192 (-1043628) := join (a:=352257) (n:=4032) (m:=4160) (z:=(-458633)) (w:=(-584995)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 2) 344001 16448 (-1208431) := join (a:=344001) (n:=8256) (m:=8192) (z:=(-164803)) (w:=(-1043628)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 2) 327681 32768 (-4343877) := join (a:=327681) (n:=16320) (m:=16448) (z:=(-3135446)) (w:=(-1208431)) s0_85 s85_171
public theorem bound : Sum (candidate 2) 327681 32768 (-4343877) := s0_171
end ButheNumeric.Rect.RectHead2Part10
