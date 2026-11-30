module
public import RectOps
namespace ButheNumeric.Rect.RectHead2Part12
private theorem s0_1 : Sum (candidate 2) 393217 192 (-36934) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 2) 393409 192 (-36255) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 2) 393217 384 (-73189) := join (a:=393217) (n:=192) (m:=192) (z:=(-36934)) (w:=(-36255)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 2) 393601 192 (-35302) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 2) 393793 192 (-37610) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 2) 393985 192 (-39477) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 2) 393793 384 (-77087) := join (a:=393793) (n:=192) (m:=192) (z:=(-37610)) (w:=(-39477)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 2) 393601 576 (-112389) := join (a:=393601) (n:=192) (m:=384) (z:=(-35302)) (w:=(-77087)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 2) 393217 960 (-185578) := join (a:=393217) (n:=384) (m:=576) (z:=(-73189)) (w:=(-112389)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 2) 394177 192 (-43467) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 2) 394369 192 (-41441) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 2) 394177 384 (-84908) := join (a:=394177) (n:=192) (m:=192) (z:=(-43467)) (w:=(-41441)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 2) 394561 192 (-36875) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 2) 394753 192 (-35684) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 2) 394945 192 (-30479) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 2) 394753 384 (-66163) := join (a:=394753) (n:=192) (m:=192) (z:=(-35684)) (w:=(-30479)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 2) 394561 576 (-103038) := join (a:=394561) (n:=192) (m:=384) (z:=(-36875)) (w:=(-66163)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 2) 394177 960 (-187946) := join (a:=394177) (n:=384) (m:=576) (z:=(-84908)) (w:=(-103038)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 2) 393217 1920 (-373524) := join (a:=393217) (n:=960) (m:=960) (z:=(-185578)) (w:=(-187946)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 2) 395137 192 (-24237) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 2) 395329 192 (-21484) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 2) 395137 384 (-45721) := join (a:=395137) (n:=192) (m:=192) (z:=(-24237)) (w:=(-21484)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 2) 395521 192 (-28553) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 2) 395713 192 (-29295) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 2) 395905 192 (-30580) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 2) 395713 384 (-59875) := join (a:=395713) (n:=192) (m:=192) (z:=(-29295)) (w:=(-30580)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 2) 395521 576 (-88428) := join (a:=395521) (n:=192) (m:=384) (z:=(-28553)) (w:=(-59875)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 2) 395137 960 (-134149) := join (a:=395137) (n:=384) (m:=576) (z:=(-45721)) (w:=(-88428)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 2) 396097 192 (-31769) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 2) 396289 192 (-26484) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 2) 396481 192 (-25442) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 2) 396289 384 (-51926) := join (a:=396289) (n:=192) (m:=192) (z:=(-26484)) (w:=(-25442)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 2) 396097 576 (-83695) := join (a:=396097) (n:=192) (m:=384) (z:=(-31769)) (w:=(-51926)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 2) 396673 192 (-21494) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 2) 396865 192 (-17226) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 2) 397057 192 (-18097) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 2) 396865 384 (-35323) := join (a:=396865) (n:=192) (m:=192) (z:=(-17226)) (w:=(-18097)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 2) 396673 576 (-56817) := join (a:=396673) (n:=192) (m:=384) (z:=(-21494)) (w:=(-35323)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 2) 396097 1152 (-140512) := join (a:=396097) (n:=576) (m:=576) (z:=(-83695)) (w:=(-56817)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 2) 395137 2112 (-274661) := join (a:=395137) (n:=960) (m:=1152) (z:=(-134149)) (w:=(-140512)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 2) 393217 4032 (-648185) := join (a:=393217) (n:=1920) (m:=2112) (z:=(-373524)) (w:=(-274661)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 2) 397249 192 (-16351) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 2) 397441 192 (-16723) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 2) 397249 384 (-33074) := join (a:=397249) (n:=192) (m:=192) (z:=(-16351)) (w:=(-16723)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 2) 397633 192 (-15757) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 2) 397825 192 (-12674) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 2) 398017 192 (-13169) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 2) 397825 384 (-25843) := join (a:=397825) (n:=192) (m:=192) (z:=(-12674)) (w:=(-13169)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 2) 397633 576 (-41600) := join (a:=397633) (n:=192) (m:=384) (z:=(-15757)) (w:=(-25843)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 2) 397249 960 (-74674) := join (a:=397249) (n:=384) (m:=576) (z:=(-33074)) (w:=(-41600)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 2) 398209 192 (-11685) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 2) 398401 192 (-10621) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 2) 398209 384 (-22306) := join (a:=398209) (n:=192) (m:=192) (z:=(-11685)) (w:=(-10621)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 2) 398593 192 (-8805) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 2) 398785 192 (-9567) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 2) 398977 192 (-10341) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 2) 398785 384 (-19908) := join (a:=398785) (n:=192) (m:=192) (z:=(-9567)) (w:=(-10341)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 2) 398593 576 (-28713) := join (a:=398593) (n:=192) (m:=384) (z:=(-8805)) (w:=(-19908)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 2) 398209 960 (-51019) := join (a:=398209) (n:=384) (m:=576) (z:=(-22306)) (w:=(-28713)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 2) 397249 1920 (-125693) := join (a:=397249) (n:=960) (m:=960) (z:=(-74674)) (w:=(-51019)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 2) 399169 192 (-7822) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 2) 399361 192 (-5685) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 2) 399169 384 (-13507) := join (a:=399169) (n:=192) (m:=192) (z:=(-7822)) (w:=(-5685)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 2) 399553 192 (-4963) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 2) 399745 192 (-3323) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 2) 399937 192 (-3336) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 2) 399745 384 (-6659) := join (a:=399745) (n:=192) (m:=192) (z:=(-3323)) (w:=(-3336)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 2) 399553 576 (-11622) := join (a:=399553) (n:=192) (m:=384) (z:=(-4963)) (w:=(-6659)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 2) 399169 960 (-25129) := join (a:=399169) (n:=384) (m:=576) (z:=(-13507)) (w:=(-11622)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 2) 400129 192 (-792) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 2) 400321 192 1421 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 2) 400513 192 315 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 2) 400321 384 1736 := join (a:=400321) (n:=192) (m:=192) (z:=1421) (w:=315) s37_38 s38_39
private theorem s36_39 : Sum (candidate 2) 400129 576 944 := join (a:=400129) (n:=192) (m:=384) (z:=(-792)) (w:=1736) s36_37 s37_39
private theorem s39_40 : Sum (candidate 2) 400705 192 691 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 2) 400897 192 (-343) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 2) 401089 192 5558 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 2) 400897 384 5215 := join (a:=400897) (n:=192) (m:=192) (z:=(-343)) (w:=5558) s40_41 s41_42
private theorem s39_42 : Sum (candidate 2) 400705 576 5906 := join (a:=400705) (n:=192) (m:=384) (z:=691) (w:=5215) s39_40 s40_42
private theorem s36_42 : Sum (candidate 2) 400129 1152 6850 := join (a:=400129) (n:=576) (m:=576) (z:=944) (w:=5906) s36_39 s39_42
private theorem s31_42 : Sum (candidate 2) 399169 2112 (-18279) := join (a:=399169) (n:=960) (m:=1152) (z:=(-25129)) (w:=6850) s31_36 s36_42
private theorem s21_42 : Sum (candidate 2) 397249 4032 (-143972) := join (a:=397249) (n:=1920) (m:=2112) (z:=(-125693)) (w:=(-18279)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 2) 393217 8064 (-792157) := join (a:=393217) (n:=4032) (m:=4032) (z:=(-648185)) (w:=(-143972)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 2) 401281 192 9752 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 2) 401473 192 7593 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 2) 401281 384 17345 := join (a:=401281) (n:=192) (m:=192) (z:=9752) (w:=7593) s42_43 s43_44
private theorem s44_45 : Sum (candidate 2) 401665 192 10060 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 2) 401857 192 7412 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 2) 402049 192 11055 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 2) 401857 384 18467 := join (a:=401857) (n:=192) (m:=192) (z:=7412) (w:=11055) s45_46 s46_47
private theorem s44_47 : Sum (candidate 2) 401665 576 28527 := join (a:=401665) (n:=192) (m:=384) (z:=10060) (w:=18467) s44_45 s45_47
private theorem s42_47 : Sum (candidate 2) 401281 960 45872 := join (a:=401281) (n:=384) (m:=576) (z:=17345) (w:=28527) s42_44 s44_47
private theorem s47_48 : Sum (candidate 2) 402241 192 11294 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 2) 402433 192 11026 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 2) 402241 384 22320 := join (a:=402241) (n:=192) (m:=192) (z:=11294) (w:=11026) s47_48 s48_49
private theorem s49_50 : Sum (candidate 2) 402625 192 8315 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 2) 402817 192 8499 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 2) 403009 192 5058 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 2) 402817 384 13557 := join (a:=402817) (n:=192) (m:=192) (z:=8499) (w:=5058) s50_51 s51_52
private theorem s49_52 : Sum (candidate 2) 402625 576 21872 := join (a:=402625) (n:=192) (m:=384) (z:=8315) (w:=13557) s49_50 s50_52
private theorem s47_52 : Sum (candidate 2) 402241 960 44192 := join (a:=402241) (n:=384) (m:=576) (z:=22320) (w:=21872) s47_49 s49_52
private theorem s42_52 : Sum (candidate 2) 401281 1920 90064 := join (a:=401281) (n:=960) (m:=960) (z:=45872) (w:=44192) s42_47 s47_52
private theorem s52_53 : Sum (candidate 2) 403201 192 4765 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 2) 403393 192 8897 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 2) 403201 384 13662 := join (a:=403201) (n:=192) (m:=192) (z:=4765) (w:=8897) s52_53 s53_54
private theorem s54_55 : Sum (candidate 2) 403585 192 13790 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 2) 403777 192 13066 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 2) 403969 192 12743 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 2) 403777 384 25809 := join (a:=403777) (n:=192) (m:=192) (z:=13066) (w:=12743) s55_56 s56_57
private theorem s54_57 : Sum (candidate 2) 403585 576 39599 := join (a:=403585) (n:=192) (m:=384) (z:=13790) (w:=25809) s54_55 s55_57
private theorem s52_57 : Sum (candidate 2) 403201 960 53261 := join (a:=403201) (n:=384) (m:=576) (z:=13662) (w:=39599) s52_54 s54_57
private theorem s57_58 : Sum (candidate 2) 404161 192 15593 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 2) 404353 192 13457 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 2) 404545 192 12217 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 2) 404353 384 25674 := join (a:=404353) (n:=192) (m:=192) (z:=13457) (w:=12217) s58_59 s59_60
private theorem s57_60 : Sum (candidate 2) 404161 576 41267 := join (a:=404161) (n:=192) (m:=384) (z:=15593) (w:=25674) s57_58 s58_60
private theorem s60_61 : Sum (candidate 2) 404737 192 8385 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 2) 404929 192 2658 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 2) 405121 192 (-5374) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 2) 404929 384 (-2716) := join (a:=404929) (n:=192) (m:=192) (z:=2658) (w:=(-5374)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 2) 404737 576 5669 := join (a:=404737) (n:=192) (m:=384) (z:=8385) (w:=(-2716)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 2) 404161 1152 46936 := join (a:=404161) (n:=576) (m:=576) (z:=41267) (w:=5669) s57_60 s60_63
private theorem s52_63 : Sum (candidate 2) 403201 2112 100197 := join (a:=403201) (n:=960) (m:=1152) (z:=53261) (w:=46936) s52_57 s57_63
private theorem s42_63 : Sum (candidate 2) 401281 4032 190261 := join (a:=401281) (n:=1920) (m:=2112) (z:=90064) (w:=100197) s42_52 s52_63
private theorem s63_64 : Sum (candidate 2) 405313 192 (-9979) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 2) 405505 192 (-16627) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 2) 405313 384 (-26606) := join (a:=405313) (n:=192) (m:=192) (z:=(-9979)) (w:=(-16627)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 2) 405697 192 (-17970) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 2) 405889 192 (-15218) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 2) 406081 192 (-14150) := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 2) 405889 384 (-29368) := join (a:=405889) (n:=192) (m:=192) (z:=(-15218)) (w:=(-14150)) s66_67 s67_68
private theorem s65_68 : Sum (candidate 2) 405697 576 (-47338) := join (a:=405697) (n:=192) (m:=384) (z:=(-17970)) (w:=(-29368)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 2) 405313 960 (-73944) := join (a:=405313) (n:=384) (m:=576) (z:=(-26606)) (w:=(-47338)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 2) 406273 192 (-13304) := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 2) 406465 192 (-13229) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 2) 406657 192 (-12641) := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 2) 406465 384 (-25870) := join (a:=406465) (n:=192) (m:=192) (z:=(-13229)) (w:=(-12641)) s69_70 s70_71
private theorem s68_71 : Sum (candidate 2) 406273 576 (-39174) := join (a:=406273) (n:=192) (m:=384) (z:=(-13304)) (w:=(-25870)) s68_69 s69_71
private theorem s71_72 : Sum (candidate 2) 406849 192 (-8144) := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 2) 407041 192 (-8976) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 2) 407233 192 (-14756) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 2) 407041 384 (-23732) := join (a:=407041) (n:=192) (m:=192) (z:=(-8976)) (w:=(-14756)) s72_73 s73_74
private theorem s71_74 : Sum (candidate 2) 406849 576 (-31876) := join (a:=406849) (n:=192) (m:=384) (z:=(-8144)) (w:=(-23732)) s71_72 s72_74
private theorem s68_74 : Sum (candidate 2) 406273 1152 (-71050) := join (a:=406273) (n:=576) (m:=576) (z:=(-39174)) (w:=(-31876)) s68_71 s71_74
private theorem s63_74 : Sum (candidate 2) 405313 2112 (-144994) := join (a:=405313) (n:=960) (m:=1152) (z:=(-73944)) (w:=(-71050)) s63_68 s68_74
private theorem s74_75 : Sum (candidate 2) 407425 192 (-15918) := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 2) 407617 192 (-20118) := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 2) 407425 384 (-36036) := join (a:=407425) (n:=192) (m:=192) (z:=(-15918)) (w:=(-20118)) s74_75 s75_76
private theorem s76_77 : Sum (candidate 2) 407809 192 (-15905) := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 2) 408001 192 (-10700) := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 2) 408193 192 (-5053) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 2) 408001 384 (-15753) := join (a:=408001) (n:=192) (m:=192) (z:=(-10700)) (w:=(-5053)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 2) 407809 576 (-31658) := join (a:=407809) (n:=192) (m:=384) (z:=(-15905)) (w:=(-15753)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 2) 407425 960 (-67694) := join (a:=407425) (n:=384) (m:=576) (z:=(-36036)) (w:=(-31658)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 2) 408385 192 (-8666) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 2) 408577 192 (-11780) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 2) 408769 192 (-12552) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 2) 408577 384 (-24332) := join (a:=408577) (n:=192) (m:=192) (z:=(-11780)) (w:=(-12552)) s80_81 s81_82
private theorem s79_82 : Sum (candidate 2) 408385 576 (-32998) := join (a:=408385) (n:=192) (m:=384) (z:=(-8666)) (w:=(-24332)) s79_80 s80_82
private theorem s82_83 : Sum (candidate 2) 408961 192 (-13260) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 2) 409153 192 (-19552) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 2) 409345 192 (-21544) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 2) 409153 384 (-41096) := join (a:=409153) (n:=192) (m:=192) (z:=(-19552)) (w:=(-21544)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 2) 408961 576 (-54356) := join (a:=408961) (n:=192) (m:=384) (z:=(-13260)) (w:=(-41096)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 2) 408385 1152 (-87354) := join (a:=408385) (n:=576) (m:=576) (z:=(-32998)) (w:=(-54356)) s79_82 s82_85
private theorem s74_85 : Sum (candidate 2) 407425 2112 (-155048) := join (a:=407425) (n:=960) (m:=1152) (z:=(-67694)) (w:=(-87354)) s74_79 s79_85
private theorem s63_85 : Sum (candidate 2) 405313 4224 (-300042) := join (a:=405313) (n:=2112) (m:=2112) (z:=(-144994)) (w:=(-155048)) s63_74 s74_85
private theorem s42_85 : Sum (candidate 2) 401281 8256 (-109781) := join (a:=401281) (n:=4032) (m:=4224) (z:=190261) (w:=(-300042)) s42_63 s63_85
private theorem s0_85 : Sum (candidate 2) 393217 16320 (-901938) := join (a:=393217) (n:=8064) (m:=8256) (z:=(-792157)) (w:=(-109781)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 2) 409537 192 (-22931) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 2) 409729 192 (-21907) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 2) 409537 384 (-44838) := join (a:=409537) (n:=192) (m:=192) (z:=(-22931)) (w:=(-21907)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 2) 409921 192 (-16506) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 2) 410113 192 (-18594) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 2) 410305 192 (-20440) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 2) 410113 384 (-39034) := join (a:=410113) (n:=192) (m:=192) (z:=(-18594)) (w:=(-20440)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 2) 409921 576 (-55540) := join (a:=409921) (n:=192) (m:=384) (z:=(-16506)) (w:=(-39034)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 2) 409537 960 (-100378) := join (a:=409537) (n:=384) (m:=576) (z:=(-44838)) (w:=(-55540)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 2) 410497 192 (-21361) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 2) 410689 192 (-19214) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 2) 410497 384 (-40575) := join (a:=410497) (n:=192) (m:=192) (z:=(-21361)) (w:=(-19214)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 2) 410881 192 (-18204) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 2) 411073 192 (-19847) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 2) 411265 192 (-20629) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 2) 411073 384 (-40476) := join (a:=411073) (n:=192) (m:=192) (z:=(-19847)) (w:=(-20629)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 2) 410881 576 (-58680) := join (a:=410881) (n:=192) (m:=384) (z:=(-18204)) (w:=(-40476)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 2) 410497 960 (-99255) := join (a:=410497) (n:=384) (m:=576) (z:=(-40575)) (w:=(-58680)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 2) 409537 1920 (-199633) := join (a:=409537) (n:=960) (m:=960) (z:=(-100378)) (w:=(-99255)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 2) 411457 192 (-16820) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 2) 411649 192 (-12662) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 2) 411457 384 (-29482) := join (a:=411457) (n:=192) (m:=192) (z:=(-16820)) (w:=(-12662)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 2) 411841 192 (-10279) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 2) 412033 192 (-10132) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 2) 412225 192 (-10160) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 2) 412033 384 (-20292) := join (a:=412033) (n:=192) (m:=192) (z:=(-10132)) (w:=(-10160)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 2) 411841 576 (-30571) := join (a:=411841) (n:=192) (m:=384) (z:=(-10279)) (w:=(-20292)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 2) 411457 960 (-60053) := join (a:=411457) (n:=384) (m:=576) (z:=(-29482)) (w:=(-30571)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 2) 412417 192 (-11661) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 2) 412609 192 (-9666) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 2) 412801 192 (-4915) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 2) 412609 384 (-14581) := join (a:=412609) (n:=192) (m:=192) (z:=(-9666)) (w:=(-4915)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 2) 412417 576 (-26242) := join (a:=412417) (n:=192) (m:=384) (z:=(-11661)) (w:=(-14581)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 2) 412993 192 (-3276) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 2) 413185 192 (-2618) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 2) 413377 192 (-2714) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 2) 413185 384 (-5332) := join (a:=413185) (n:=192) (m:=192) (z:=(-2618)) (w:=(-2714)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 2) 412993 576 (-8608) := join (a:=412993) (n:=192) (m:=384) (z:=(-3276)) (w:=(-5332)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 2) 412417 1152 (-34850) := join (a:=412417) (n:=576) (m:=576) (z:=(-26242)) (w:=(-8608)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 2) 411457 2112 (-94903) := join (a:=411457) (n:=960) (m:=1152) (z:=(-60053)) (w:=(-34850)) s95_100 s100_106
private theorem s85_106 : Sum (candidate 2) 409537 4032 (-294536) := join (a:=409537) (n:=1920) (m:=2112) (z:=(-199633)) (w:=(-94903)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 2) 413569 192 (-5) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 2) 413761 192 (-2438) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 2) 413569 384 (-2443) := join (a:=413569) (n:=192) (m:=192) (z:=(-5)) (w:=(-2438)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 2) 413953 192 (-7118) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 2) 414145 192 (-8137) := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 2) 414337 192 (-8537) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 2) 414145 384 (-16674) := join (a:=414145) (n:=192) (m:=192) (z:=(-8137)) (w:=(-8537)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 2) 413953 576 (-23792) := join (a:=413953) (n:=192) (m:=384) (z:=(-7118)) (w:=(-16674)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 2) 413569 960 (-26235) := join (a:=413569) (n:=384) (m:=576) (z:=(-2443)) (w:=(-23792)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 2) 414529 192 (-11520) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 2) 414721 192 (-12525) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 2) 414913 192 (-14709) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 2) 414721 384 (-27234) := join (a:=414721) (n:=192) (m:=192) (z:=(-12525)) (w:=(-14709)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 2) 414529 576 (-38754) := join (a:=414529) (n:=192) (m:=384) (z:=(-11520)) (w:=(-27234)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 2) 415105 192 (-22776) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 2) 415297 192 (-23234) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 2) 415489 192 (-24606) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 2) 415297 384 (-47840) := join (a:=415297) (n:=192) (m:=192) (z:=(-23234)) (w:=(-24606)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 2) 415105 576 (-70616) := join (a:=415105) (n:=192) (m:=384) (z:=(-22776)) (w:=(-47840)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 2) 414529 1152 (-109370) := join (a:=414529) (n:=576) (m:=576) (z:=(-38754)) (w:=(-70616)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 2) 413569 2112 (-135605) := join (a:=413569) (n:=960) (m:=1152) (z:=(-26235)) (w:=(-109370)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 2) 415681 192 (-22840) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 2) 415873 192 (-20929) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 2) 415681 384 (-43769) := join (a:=415681) (n:=192) (m:=192) (z:=(-22840)) (w:=(-20929)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 2) 416065 192 (-22170) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 2) 416257 192 (-21186) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 2) 416449 192 (-27040) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 2) 416257 384 (-48226) := join (a:=416257) (n:=192) (m:=192) (z:=(-21186)) (w:=(-27040)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 2) 416065 576 (-70396) := join (a:=416065) (n:=192) (m:=384) (z:=(-22170)) (w:=(-48226)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 2) 415681 960 (-114165) := join (a:=415681) (n:=384) (m:=576) (z:=(-43769)) (w:=(-70396)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 2) 416641 192 (-30215) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 2) 416833 192 (-28760) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 2) 417025 192 (-30724) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 2) 416833 384 (-59484) := join (a:=416833) (n:=192) (m:=192) (z:=(-28760)) (w:=(-30724)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 2) 416641 576 (-89699) := join (a:=416641) (n:=192) (m:=384) (z:=(-30215)) (w:=(-59484)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 2) 417217 192 (-27849) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 2) 417409 192 (-27453) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 2) 417601 192 (-26912) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 2) 417409 384 (-54365) := join (a:=417409) (n:=192) (m:=192) (z:=(-27453)) (w:=(-26912)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 2) 417217 576 (-82214) := join (a:=417217) (n:=192) (m:=384) (z:=(-27849)) (w:=(-54365)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 2) 416641 1152 (-171913) := join (a:=416641) (n:=576) (m:=576) (z:=(-89699)) (w:=(-82214)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 2) 415681 2112 (-286078) := join (a:=415681) (n:=960) (m:=1152) (z:=(-114165)) (w:=(-171913)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 2) 413569 4224 (-421683) := join (a:=413569) (n:=2112) (m:=2112) (z:=(-135605)) (w:=(-286078)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 2) 409537 8256 (-716219) := join (a:=409537) (n:=4032) (m:=4224) (z:=(-294536)) (w:=(-421683)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 2) 417793 192 (-25388) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 2) 417985 192 (-26048) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 2) 417793 384 (-51436) := join (a:=417793) (n:=192) (m:=192) (z:=(-25388)) (w:=(-26048)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 2) 418177 192 (-30202) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 2) 418369 192 (-31928) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 2) 418561 192 (-32729) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 2) 418369 384 (-64657) := join (a:=418369) (n:=192) (m:=192) (z:=(-31928)) (w:=(-32729)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 2) 418177 576 (-94859) := join (a:=418177) (n:=192) (m:=384) (z:=(-30202)) (w:=(-64657)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 2) 417793 960 (-146295) := join (a:=417793) (n:=384) (m:=576) (z:=(-51436)) (w:=(-94859)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 2) 418753 192 (-32003) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 2) 418945 192 (-32406) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 2) 418753 384 (-64409) := join (a:=418753) (n:=192) (m:=192) (z:=(-32003)) (w:=(-32406)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 2) 419137 192 (-30699) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 2) 419329 192 (-32500) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 2) 419521 192 (-31502) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 2) 419329 384 (-64002) := join (a:=419329) (n:=192) (m:=192) (z:=(-32500)) (w:=(-31502)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 2) 419137 576 (-94701) := join (a:=419137) (n:=192) (m:=384) (z:=(-30699)) (w:=(-64002)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 2) 418753 960 (-159110) := join (a:=418753) (n:=384) (m:=576) (z:=(-64409)) (w:=(-94701)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 2) 417793 1920 (-305405) := join (a:=417793) (n:=960) (m:=960) (z:=(-146295)) (w:=(-159110)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 2) 419713 192 (-28569) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 2) 419905 192 (-25574) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 2) 419713 384 (-54143) := join (a:=419713) (n:=192) (m:=192) (z:=(-28569)) (w:=(-25574)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 2) 420097 192 (-29912) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 2) 420289 192 (-33532) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 2) 420481 192 (-33935) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 2) 420289 384 (-67467) := join (a:=420289) (n:=192) (m:=192) (z:=(-33532)) (w:=(-33935)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 2) 420097 576 (-97379) := join (a:=420097) (n:=192) (m:=384) (z:=(-29912)) (w:=(-67467)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 2) 419713 960 (-151522) := join (a:=419713) (n:=384) (m:=576) (z:=(-54143)) (w:=(-97379)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 2) 420673 192 (-35443) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 2) 420865 192 (-28685) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 2) 421057 192 (-22609) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 2) 420865 384 (-51294) := join (a:=420865) (n:=192) (m:=192) (z:=(-28685)) (w:=(-22609)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 2) 420673 576 (-86737) := join (a:=420673) (n:=192) (m:=384) (z:=(-35443)) (w:=(-51294)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 2) 421249 192 (-26658) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 2) 421441 192 (-29203) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 2) 421633 192 (-26283) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 2) 421441 384 (-55486) := join (a:=421441) (n:=192) (m:=192) (z:=(-29203)) (w:=(-26283)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 2) 421249 576 (-82144) := join (a:=421249) (n:=192) (m:=384) (z:=(-26658)) (w:=(-55486)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 2) 420673 1152 (-168881) := join (a:=420673) (n:=576) (m:=576) (z:=(-86737)) (w:=(-82144)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 2) 419713 2112 (-320403) := join (a:=419713) (n:=960) (m:=1152) (z:=(-151522)) (w:=(-168881)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 2) 417793 4032 (-625808) := join (a:=417793) (n:=1920) (m:=2112) (z:=(-305405)) (w:=(-320403)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 2) 421825 192 (-28899) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 2) 422017 192 (-32601) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 2) 421825 384 (-61500) := join (a:=421825) (n:=192) (m:=192) (z:=(-28899)) (w:=(-32601)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 2) 422209 192 (-32965) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 2) 422401 192 (-31351) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 2) 422593 192 (-27208) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 2) 422401 384 (-58559) := join (a:=422401) (n:=192) (m:=192) (z:=(-31351)) (w:=(-27208)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 2) 422209 576 (-91524) := join (a:=422209) (n:=192) (m:=384) (z:=(-32965)) (w:=(-58559)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 2) 421825 960 (-153024) := join (a:=421825) (n:=384) (m:=576) (z:=(-61500)) (w:=(-91524)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 2) 422785 192 (-20063) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 2) 422977 192 (-20481) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 2) 423169 192 (-16451) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 2) 422977 384 (-36932) := join (a:=422977) (n:=192) (m:=192) (z:=(-20481)) (w:=(-16451)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 2) 422785 576 (-56995) := join (a:=422785) (n:=192) (m:=384) (z:=(-20063)) (w:=(-36932)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 2) 423361 192 (-13168) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 2) 423553 192 (-14164) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 2) 423745 192 (-9232) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 2) 423553 384 (-23396) := join (a:=423553) (n:=192) (m:=192) (z:=(-14164)) (w:=(-9232)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 2) 423361 576 (-36564) := join (a:=423361) (n:=192) (m:=384) (z:=(-13168)) (w:=(-23396)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 2) 422785 1152 (-93559) := join (a:=422785) (n:=576) (m:=576) (z:=(-56995)) (w:=(-36564)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 2) 421825 2112 (-246583) := join (a:=421825) (n:=960) (m:=1152) (z:=(-153024)) (w:=(-93559)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 2) 423937 192 (-5835) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 2) 424129 192 (-2008) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 2) 423937 384 (-7843) := join (a:=423937) (n:=192) (m:=192) (z:=(-5835)) (w:=(-2008)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 2) 424321 192 (-962) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 2) 424513 192 1794 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 2) 424705 192 1606 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 2) 424513 384 3400 := join (a:=424513) (n:=192) (m:=192) (z:=1794) (w:=1606) s163_164 s164_165
private theorem s162_165 : Sum (candidate 2) 424321 576 2438 := join (a:=424321) (n:=192) (m:=384) (z:=(-962)) (w:=3400) s162_163 s163_165
private theorem s160_165 : Sum (candidate 2) 423937 960 (-5405) := join (a:=423937) (n:=384) (m:=576) (z:=(-7843)) (w:=2438) s160_162 s162_165
private theorem s165_166 : Sum (candidate 2) 424897 192 140 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 2) 425089 192 1860 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 2) 425281 192 4066 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 2) 425089 384 5926 := join (a:=425089) (n:=192) (m:=192) (z:=1860) (w:=4066) s166_167 s167_168
private theorem s165_168 : Sum (candidate 2) 424897 576 6066 := join (a:=424897) (n:=192) (m:=384) (z:=140) (w:=5926) s165_166 s166_168
private theorem s168_169 : Sum (candidate 2) 425473 192 1186 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 2) 425665 192 5511 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 2) 425857 128 3270 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 2) 425665 320 8781 := join (a:=425665) (n:=192) (m:=128) (z:=5511) (w:=3270) s169_170 s170_171
private theorem s168_171 : Sum (candidate 2) 425473 512 9967 := join (a:=425473) (n:=192) (m:=320) (z:=1186) (w:=8781) s168_169 s169_171
private theorem s165_171 : Sum (candidate 2) 424897 1088 16033 := join (a:=424897) (n:=576) (m:=512) (z:=6066) (w:=9967) s165_168 s168_171
private theorem s160_171 : Sum (candidate 2) 423937 2048 10628 := join (a:=423937) (n:=960) (m:=1088) (z:=(-5405)) (w:=16033) s160_165 s165_171
private theorem s149_171 : Sum (candidate 2) 421825 4160 (-235955) := join (a:=421825) (n:=2112) (m:=2048) (z:=(-246583)) (w:=10628) s149_160 s160_171
private theorem s128_171 : Sum (candidate 2) 417793 8192 (-861763) := join (a:=417793) (n:=4032) (m:=4160) (z:=(-625808)) (w:=(-235955)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 2) 409537 16448 (-1577982) := join (a:=409537) (n:=8256) (m:=8192) (z:=(-716219)) (w:=(-861763)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 2) 393217 32768 (-2479920) := join (a:=393217) (n:=16320) (m:=16448) (z:=(-901938)) (w:=(-1577982)) s0_85 s85_171
public theorem bound : Sum (candidate 2) 393217 32768 (-2479920) := s0_171
end ButheNumeric.Rect.RectHead2Part12
