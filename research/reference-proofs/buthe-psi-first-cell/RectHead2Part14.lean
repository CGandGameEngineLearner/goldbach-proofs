module
public import RectOps
namespace ButheNumeric.Rect.RectHead2Part14
private theorem s0_1 : Sum (candidate 2) 458753 192 52123 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 2) 458945 192 54029 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 2) 458753 384 106152 := join (a:=458753) (n:=192) (m:=192) (z:=52123) (w:=54029) s0_1 s1_2
private theorem s2_3 : Sum (candidate 2) 459137 192 53805 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 2) 459329 192 54394 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 2) 459521 192 55647 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 2) 459329 384 110041 := join (a:=459329) (n:=192) (m:=192) (z:=54394) (w:=55647) s3_4 s4_5
private theorem s2_5 : Sum (candidate 2) 459137 576 163846 := join (a:=459137) (n:=192) (m:=384) (z:=53805) (w:=110041) s2_3 s3_5
private theorem s0_5 : Sum (candidate 2) 458753 960 269998 := join (a:=458753) (n:=384) (m:=576) (z:=106152) (w:=163846) s0_2 s2_5
private theorem s5_6 : Sum (candidate 2) 459713 192 56343 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 2) 459905 192 54591 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 2) 459713 384 110934 := join (a:=459713) (n:=192) (m:=192) (z:=56343) (w:=54591) s5_6 s6_7
private theorem s7_8 : Sum (candidate 2) 460097 192 50404 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 2) 460289 192 53022 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 2) 460481 192 53789 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 2) 460289 384 106811 := join (a:=460289) (n:=192) (m:=192) (z:=53022) (w:=53789) s8_9 s9_10
private theorem s7_10 : Sum (candidate 2) 460097 576 157215 := join (a:=460097) (n:=192) (m:=384) (z:=50404) (w:=106811) s7_8 s8_10
private theorem s5_10 : Sum (candidate 2) 459713 960 268149 := join (a:=459713) (n:=384) (m:=576) (z:=110934) (w:=157215) s5_7 s7_10
private theorem s0_10 : Sum (candidate 2) 458753 1920 538147 := join (a:=458753) (n:=960) (m:=960) (z:=269998) (w:=268149) s0_5 s5_10
private theorem s10_11 : Sum (candidate 2) 460673 192 53016 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 2) 460865 192 53837 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 2) 460673 384 106853 := join (a:=460673) (n:=192) (m:=192) (z:=53016) (w:=53837) s10_11 s11_12
private theorem s12_13 : Sum (candidate 2) 461057 192 51911 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 2) 461249 192 49041 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 2) 461441 192 46213 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 2) 461249 384 95254 := join (a:=461249) (n:=192) (m:=192) (z:=49041) (w:=46213) s13_14 s14_15
private theorem s12_15 : Sum (candidate 2) 461057 576 147165 := join (a:=461057) (n:=192) (m:=384) (z:=51911) (w:=95254) s12_13 s13_15
private theorem s10_15 : Sum (candidate 2) 460673 960 254018 := join (a:=460673) (n:=384) (m:=576) (z:=106853) (w:=147165) s10_12 s12_15
private theorem s15_16 : Sum (candidate 2) 461633 192 44354 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 2) 461825 192 45062 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 2) 462017 192 47716 := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 2) 461825 384 92778 := join (a:=461825) (n:=192) (m:=192) (z:=45062) (w:=47716) s16_17 s17_18
private theorem s15_18 : Sum (candidate 2) 461633 576 137132 := join (a:=461633) (n:=192) (m:=384) (z:=44354) (w:=92778) s15_16 s16_18
private theorem s18_19 : Sum (candidate 2) 462209 192 50842 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 2) 462401 192 52159 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 2) 462593 192 54282 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 2) 462401 384 106441 := join (a:=462401) (n:=192) (m:=192) (z:=52159) (w:=54282) s19_20 s20_21
private theorem s18_21 : Sum (candidate 2) 462209 576 157283 := join (a:=462209) (n:=192) (m:=384) (z:=50842) (w:=106441) s18_19 s19_21
private theorem s15_21 : Sum (candidate 2) 461633 1152 294415 := join (a:=461633) (n:=576) (m:=576) (z:=137132) (w:=157283) s15_18 s18_21
private theorem s10_21 : Sum (candidate 2) 460673 2112 548433 := join (a:=460673) (n:=960) (m:=1152) (z:=254018) (w:=294415) s10_15 s15_21
private theorem s0_21 : Sum (candidate 2) 458753 4032 1086580 := join (a:=458753) (n:=1920) (m:=2112) (z:=538147) (w:=548433) s0_10 s10_21
private theorem s21_22 : Sum (candidate 2) 462785 192 55865 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 2) 462977 192 60401 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 2) 462785 384 116266 := join (a:=462785) (n:=192) (m:=192) (z:=55865) (w:=60401) s21_22 s22_23
private theorem s23_24 : Sum (candidate 2) 463169 192 62640 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 2) 463361 192 66277 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 2) 463553 192 65753 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 2) 463361 384 132030 := join (a:=463361) (n:=192) (m:=192) (z:=66277) (w:=65753) s24_25 s25_26
private theorem s23_26 : Sum (candidate 2) 463169 576 194670 := join (a:=463169) (n:=192) (m:=384) (z:=62640) (w:=132030) s23_24 s24_26
private theorem s21_26 : Sum (candidate 2) 462785 960 310936 := join (a:=462785) (n:=384) (m:=576) (z:=116266) (w:=194670) s21_23 s23_26
private theorem s26_27 : Sum (candidate 2) 463745 192 67352 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 2) 463937 192 69471 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 2) 463745 384 136823 := join (a:=463745) (n:=192) (m:=192) (z:=67352) (w:=69471) s26_27 s27_28
private theorem s28_29 : Sum (candidate 2) 464129 192 68199 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 2) 464321 192 65349 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 2) 464513 192 63583 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 2) 464321 384 128932 := join (a:=464321) (n:=192) (m:=192) (z:=65349) (w:=63583) s29_30 s30_31
private theorem s28_31 : Sum (candidate 2) 464129 576 197131 := join (a:=464129) (n:=192) (m:=384) (z:=68199) (w:=128932) s28_29 s29_31
private theorem s26_31 : Sum (candidate 2) 463745 960 333954 := join (a:=463745) (n:=384) (m:=576) (z:=136823) (w:=197131) s26_28 s28_31
private theorem s21_31 : Sum (candidate 2) 462785 1920 644890 := join (a:=462785) (n:=960) (m:=960) (z:=310936) (w:=333954) s21_26 s26_31
private theorem s31_32 : Sum (candidate 2) 464705 192 62045 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 2) 464897 192 64438 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 2) 464705 384 126483 := join (a:=464705) (n:=192) (m:=192) (z:=62045) (w:=64438) s31_32 s32_33
private theorem s33_34 : Sum (candidate 2) 465089 192 71678 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 2) 465281 192 74383 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 2) 465473 192 70876 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 2) 465281 384 145259 := join (a:=465281) (n:=192) (m:=192) (z:=74383) (w:=70876) s34_35 s35_36
private theorem s33_36 : Sum (candidate 2) 465089 576 216937 := join (a:=465089) (n:=192) (m:=384) (z:=71678) (w:=145259) s33_34 s34_36
private theorem s31_36 : Sum (candidate 2) 464705 960 343420 := join (a:=464705) (n:=384) (m:=576) (z:=126483) (w:=216937) s31_33 s33_36
private theorem s36_37 : Sum (candidate 2) 465665 192 68313 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 2) 465857 192 65358 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 2) 466049 192 63576 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 2) 465857 384 128934 := join (a:=465857) (n:=192) (m:=192) (z:=65358) (w:=63576) s37_38 s38_39
private theorem s36_39 : Sum (candidate 2) 465665 576 197247 := join (a:=465665) (n:=192) (m:=384) (z:=68313) (w:=128934) s36_37 s37_39
private theorem s39_40 : Sum (candidate 2) 466241 192 62407 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 2) 466433 192 64657 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 2) 466625 192 65046 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 2) 466433 384 129703 := join (a:=466433) (n:=192) (m:=192) (z:=64657) (w:=65046) s40_41 s41_42
private theorem s39_42 : Sum (candidate 2) 466241 576 192110 := join (a:=466241) (n:=192) (m:=384) (z:=62407) (w:=129703) s39_40 s40_42
private theorem s36_42 : Sum (candidate 2) 465665 1152 389357 := join (a:=465665) (n:=576) (m:=576) (z:=197247) (w:=192110) s36_39 s39_42
private theorem s31_42 : Sum (candidate 2) 464705 2112 732777 := join (a:=464705) (n:=960) (m:=1152) (z:=343420) (w:=389357) s31_36 s36_42
private theorem s21_42 : Sum (candidate 2) 462785 4032 1377667 := join (a:=462785) (n:=1920) (m:=2112) (z:=644890) (w:=732777) s21_31 s31_42
private theorem s0_42 : Sum (candidate 2) 458753 8064 2464247 := join (a:=458753) (n:=4032) (m:=4032) (z:=1086580) (w:=1377667) s0_21 s21_42
private theorem s42_43 : Sum (candidate 2) 466817 192 65567 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 2) 467009 192 66452 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 2) 466817 384 132019 := join (a:=466817) (n:=192) (m:=192) (z:=65567) (w:=66452) s42_43 s43_44
private theorem s44_45 : Sum (candidate 2) 467201 192 69759 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 2) 467393 192 70271 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 2) 467585 192 71656 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 2) 467393 384 141927 := join (a:=467393) (n:=192) (m:=192) (z:=70271) (w:=71656) s45_46 s46_47
private theorem s44_47 : Sum (candidate 2) 467201 576 211686 := join (a:=467201) (n:=192) (m:=384) (z:=69759) (w:=141927) s44_45 s45_47
private theorem s42_47 : Sum (candidate 2) 466817 960 343705 := join (a:=466817) (n:=384) (m:=576) (z:=132019) (w:=211686) s42_44 s44_47
private theorem s47_48 : Sum (candidate 2) 467777 192 75011 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 2) 467969 192 74360 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 2) 467777 384 149371 := join (a:=467777) (n:=192) (m:=192) (z:=75011) (w:=74360) s47_48 s48_49
private theorem s49_50 : Sum (candidate 2) 468161 192 74453 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 2) 468353 192 77255 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 2) 468545 192 80961 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 2) 468353 384 158216 := join (a:=468353) (n:=192) (m:=192) (z:=77255) (w:=80961) s50_51 s51_52
private theorem s49_52 : Sum (candidate 2) 468161 576 232669 := join (a:=468161) (n:=192) (m:=384) (z:=74453) (w:=158216) s49_50 s50_52
private theorem s47_52 : Sum (candidate 2) 467777 960 382040 := join (a:=467777) (n:=384) (m:=576) (z:=149371) (w:=232669) s47_49 s49_52
private theorem s42_52 : Sum (candidate 2) 466817 1920 725745 := join (a:=466817) (n:=960) (m:=960) (z:=343705) (w:=382040) s42_47 s47_52
private theorem s52_53 : Sum (candidate 2) 468737 192 80591 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 2) 468929 192 80649 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 2) 468737 384 161240 := join (a:=468737) (n:=192) (m:=192) (z:=80591) (w:=80649) s52_53 s53_54
private theorem s54_55 : Sum (candidate 2) 469121 192 79883 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 2) 469313 192 75499 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 2) 469505 192 75109 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 2) 469313 384 150608 := join (a:=469313) (n:=192) (m:=192) (z:=75499) (w:=75109) s55_56 s56_57
private theorem s54_57 : Sum (candidate 2) 469121 576 230491 := join (a:=469121) (n:=192) (m:=384) (z:=79883) (w:=150608) s54_55 s55_57
private theorem s52_57 : Sum (candidate 2) 468737 960 391731 := join (a:=468737) (n:=384) (m:=576) (z:=161240) (w:=230491) s52_54 s54_57
private theorem s57_58 : Sum (candidate 2) 469697 192 71837 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 2) 469889 192 71049 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 2) 470081 192 75928 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 2) 469889 384 146977 := join (a:=469889) (n:=192) (m:=192) (z:=71049) (w:=75928) s58_59 s59_60
private theorem s57_60 : Sum (candidate 2) 469697 576 218814 := join (a:=469697) (n:=192) (m:=384) (z:=71837) (w:=146977) s57_58 s58_60
private theorem s60_61 : Sum (candidate 2) 470273 192 77436 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 2) 470465 192 78031 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 2) 470657 192 72893 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 2) 470465 384 150924 := join (a:=470465) (n:=192) (m:=192) (z:=78031) (w:=72893) s61_62 s62_63
private theorem s60_63 : Sum (candidate 2) 470273 576 228360 := join (a:=470273) (n:=192) (m:=384) (z:=77436) (w:=150924) s60_61 s61_63
private theorem s57_63 : Sum (candidate 2) 469697 1152 447174 := join (a:=469697) (n:=576) (m:=576) (z:=218814) (w:=228360) s57_60 s60_63
private theorem s52_63 : Sum (candidate 2) 468737 2112 838905 := join (a:=468737) (n:=960) (m:=1152) (z:=391731) (w:=447174) s52_57 s57_63
private theorem s42_63 : Sum (candidate 2) 466817 4032 1564650 := join (a:=466817) (n:=1920) (m:=2112) (z:=725745) (w:=838905) s42_52 s52_63
private theorem s63_64 : Sum (candidate 2) 470849 192 70882 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 2) 471041 192 71204 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 2) 470849 384 142086 := join (a:=470849) (n:=192) (m:=192) (z:=70882) (w:=71204) s63_64 s64_65
private theorem s65_66 : Sum (candidate 2) 471233 192 67580 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 2) 471425 192 64803 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 2) 471617 192 66131 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 2) 471425 384 130934 := join (a:=471425) (n:=192) (m:=192) (z:=64803) (w:=66131) s66_67 s67_68
private theorem s65_68 : Sum (candidate 2) 471233 576 198514 := join (a:=471233) (n:=192) (m:=384) (z:=67580) (w:=130934) s65_66 s66_68
private theorem s63_68 : Sum (candidate 2) 470849 960 340600 := join (a:=470849) (n:=384) (m:=576) (z:=142086) (w:=198514) s63_65 s65_68
private theorem s68_69 : Sum (candidate 2) 471809 192 66625 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 2) 472001 192 64887 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 2) 472193 192 67045 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 2) 472001 384 131932 := join (a:=472001) (n:=192) (m:=192) (z:=64887) (w:=67045) s69_70 s70_71
private theorem s68_71 : Sum (candidate 2) 471809 576 198557 := join (a:=471809) (n:=192) (m:=384) (z:=66625) (w:=131932) s68_69 s69_71
private theorem s71_72 : Sum (candidate 2) 472385 192 66467 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 2) 472577 192 67481 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 2) 472769 192 66629 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 2) 472577 384 134110 := join (a:=472577) (n:=192) (m:=192) (z:=67481) (w:=66629) s72_73 s73_74
private theorem s71_74 : Sum (candidate 2) 472385 576 200577 := join (a:=472385) (n:=192) (m:=384) (z:=66467) (w:=134110) s71_72 s72_74
private theorem s68_74 : Sum (candidate 2) 471809 1152 399134 := join (a:=471809) (n:=576) (m:=576) (z:=198557) (w:=200577) s68_71 s71_74
private theorem s63_74 : Sum (candidate 2) 470849 2112 739734 := join (a:=470849) (n:=960) (m:=1152) (z:=340600) (w:=399134) s63_68 s68_74
private theorem s74_75 : Sum (candidate 2) 472961 192 66712 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 2) 473153 192 68576 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 2) 472961 384 135288 := join (a:=472961) (n:=192) (m:=192) (z:=66712) (w:=68576) s74_75 s75_76
private theorem s76_77 : Sum (candidate 2) 473345 192 69611 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 2) 473537 192 70612 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 2) 473729 192 71583 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 2) 473537 384 142195 := join (a:=473537) (n:=192) (m:=192) (z:=70612) (w:=71583) s77_78 s78_79
private theorem s76_79 : Sum (candidate 2) 473345 576 211806 := join (a:=473345) (n:=192) (m:=384) (z:=69611) (w:=142195) s76_77 s77_79
private theorem s74_79 : Sum (candidate 2) 472961 960 347094 := join (a:=472961) (n:=384) (m:=576) (z:=135288) (w:=211806) s74_76 s76_79
private theorem s79_80 : Sum (candidate 2) 473921 192 71023 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 2) 474113 192 72138 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 2) 474305 192 71547 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 2) 474113 384 143685 := join (a:=474113) (n:=192) (m:=192) (z:=72138) (w:=71547) s80_81 s81_82
private theorem s79_82 : Sum (candidate 2) 473921 576 214708 := join (a:=473921) (n:=192) (m:=384) (z:=71023) (w:=143685) s79_80 s80_82
private theorem s82_83 : Sum (candidate 2) 474497 192 68702 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 2) 474689 192 66843 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 2) 474881 192 64335 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 2) 474689 384 131178 := join (a:=474689) (n:=192) (m:=192) (z:=66843) (w:=64335) s83_84 s84_85
private theorem s82_85 : Sum (candidate 2) 474497 576 199880 := join (a:=474497) (n:=192) (m:=384) (z:=68702) (w:=131178) s82_83 s83_85
private theorem s79_85 : Sum (candidate 2) 473921 1152 414588 := join (a:=473921) (n:=576) (m:=576) (z:=214708) (w:=199880) s79_82 s82_85
private theorem s74_85 : Sum (candidate 2) 472961 2112 761682 := join (a:=472961) (n:=960) (m:=1152) (z:=347094) (w:=414588) s74_79 s79_85
private theorem s63_85 : Sum (candidate 2) 470849 4224 1501416 := join (a:=470849) (n:=2112) (m:=2112) (z:=739734) (w:=761682) s63_74 s74_85
private theorem s42_85 : Sum (candidate 2) 466817 8256 3066066 := join (a:=466817) (n:=4032) (m:=4224) (z:=1564650) (w:=1501416) s42_63 s63_85
private theorem s0_85 : Sum (candidate 2) 458753 16320 5530313 := join (a:=458753) (n:=8064) (m:=8256) (z:=2464247) (w:=3066066) s0_42 s42_85
private theorem s85_86 : Sum (candidate 2) 475073 192 66843 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 2) 475265 192 64630 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 2) 475073 384 131473 := join (a:=475073) (n:=192) (m:=192) (z:=66843) (w:=64630) s85_86 s86_87
private theorem s87_88 : Sum (candidate 2) 475457 192 64026 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 2) 475649 192 59645 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 2) 475841 192 55518 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 2) 475649 384 115163 := join (a:=475649) (n:=192) (m:=192) (z:=59645) (w:=55518) s88_89 s89_90
private theorem s87_90 : Sum (candidate 2) 475457 576 179189 := join (a:=475457) (n:=192) (m:=384) (z:=64026) (w:=115163) s87_88 s88_90
private theorem s85_90 : Sum (candidate 2) 475073 960 310662 := join (a:=475073) (n:=384) (m:=576) (z:=131473) (w:=179189) s85_87 s87_90
private theorem s90_91 : Sum (candidate 2) 476033 192 53880 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 2) 476225 192 51032 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 2) 476033 384 104912 := join (a:=476033) (n:=192) (m:=192) (z:=53880) (w:=51032) s90_91 s91_92
private theorem s92_93 : Sum (candidate 2) 476417 192 50981 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 2) 476609 192 49931 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 2) 476801 192 50383 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 2) 476609 384 100314 := join (a:=476609) (n:=192) (m:=192) (z:=49931) (w:=50383) s93_94 s94_95
private theorem s92_95 : Sum (candidate 2) 476417 576 151295 := join (a:=476417) (n:=192) (m:=384) (z:=50981) (w:=100314) s92_93 s93_95
private theorem s90_95 : Sum (candidate 2) 476033 960 256207 := join (a:=476033) (n:=384) (m:=576) (z:=104912) (w:=151295) s90_92 s92_95
private theorem s85_95 : Sum (candidate 2) 475073 1920 566869 := join (a:=475073) (n:=960) (m:=960) (z:=310662) (w:=256207) s85_90 s90_95
private theorem s95_96 : Sum (candidate 2) 476993 192 50386 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 2) 477185 192 52067 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 2) 476993 384 102453 := join (a:=476993) (n:=192) (m:=192) (z:=50386) (w:=52067) s95_96 s96_97
private theorem s97_98 : Sum (candidate 2) 477377 192 52467 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 2) 477569 192 53577 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 2) 477761 192 51772 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 2) 477569 384 105349 := join (a:=477569) (n:=192) (m:=192) (z:=53577) (w:=51772) s98_99 s99_100
private theorem s97_100 : Sum (candidate 2) 477377 576 157816 := join (a:=477377) (n:=192) (m:=384) (z:=52467) (w:=105349) s97_98 s98_100
private theorem s95_100 : Sum (candidate 2) 476993 960 260269 := join (a:=476993) (n:=384) (m:=576) (z:=102453) (w:=157816) s95_97 s97_100
private theorem s100_101 : Sum (candidate 2) 477953 192 48034 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 2) 478145 192 48952 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 2) 478337 192 47046 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 2) 478145 384 95998 := join (a:=478145) (n:=192) (m:=192) (z:=48952) (w:=47046) s101_102 s102_103
private theorem s100_103 : Sum (candidate 2) 477953 576 144032 := join (a:=477953) (n:=192) (m:=384) (z:=48034) (w:=95998) s100_101 s101_103
private theorem s103_104 : Sum (candidate 2) 478529 192 49569 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 2) 478721 192 49782 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 2) 478913 192 47089 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 2) 478721 384 96871 := join (a:=478721) (n:=192) (m:=192) (z:=49782) (w:=47089) s104_105 s105_106
private theorem s103_106 : Sum (candidate 2) 478529 576 146440 := join (a:=478529) (n:=192) (m:=384) (z:=49569) (w:=96871) s103_104 s104_106
private theorem s100_106 : Sum (candidate 2) 477953 1152 290472 := join (a:=477953) (n:=576) (m:=576) (z:=144032) (w:=146440) s100_103 s103_106
private theorem s95_106 : Sum (candidate 2) 476993 2112 550741 := join (a:=476993) (n:=960) (m:=1152) (z:=260269) (w:=290472) s95_100 s100_106
private theorem s85_106 : Sum (candidate 2) 475073 4032 1117610 := join (a:=475073) (n:=1920) (m:=2112) (z:=566869) (w:=550741) s85_95 s95_106
private theorem s106_107 : Sum (candidate 2) 479105 192 48073 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 2) 479297 192 45054 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 2) 479105 384 93127 := join (a:=479105) (n:=192) (m:=192) (z:=48073) (w:=45054) s106_107 s107_108
private theorem s108_109 : Sum (candidate 2) 479489 192 41219 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 2) 479681 192 44107 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 2) 479873 192 45365 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 2) 479681 384 89472 := join (a:=479681) (n:=192) (m:=192) (z:=44107) (w:=45365) s109_110 s110_111
private theorem s108_111 : Sum (candidate 2) 479489 576 130691 := join (a:=479489) (n:=192) (m:=384) (z:=41219) (w:=89472) s108_109 s109_111
private theorem s106_111 : Sum (candidate 2) 479105 960 223818 := join (a:=479105) (n:=384) (m:=576) (z:=93127) (w:=130691) s106_108 s108_111
private theorem s111_112 : Sum (candidate 2) 480065 192 46370 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 2) 480257 192 46958 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 2) 480449 192 47217 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 2) 480257 384 94175 := join (a:=480257) (n:=192) (m:=192) (z:=46958) (w:=47217) s112_113 s113_114
private theorem s111_114 : Sum (candidate 2) 480065 576 140545 := join (a:=480065) (n:=192) (m:=384) (z:=46370) (w:=94175) s111_112 s112_114
private theorem s114_115 : Sum (candidate 2) 480641 192 49134 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 2) 480833 192 47056 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 2) 481025 192 45085 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 2) 480833 384 92141 := join (a:=480833) (n:=192) (m:=192) (z:=47056) (w:=45085) s115_116 s116_117
private theorem s114_117 : Sum (candidate 2) 480641 576 141275 := join (a:=480641) (n:=192) (m:=384) (z:=49134) (w:=92141) s114_115 s115_117
private theorem s111_117 : Sum (candidate 2) 480065 1152 281820 := join (a:=480065) (n:=576) (m:=576) (z:=140545) (w:=141275) s111_114 s114_117
private theorem s106_117 : Sum (candidate 2) 479105 2112 505638 := join (a:=479105) (n:=960) (m:=1152) (z:=223818) (w:=281820) s106_111 s111_117
private theorem s117_118 : Sum (candidate 2) 481217 192 42250 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 2) 481409 192 40676 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 2) 481217 384 82926 := join (a:=481217) (n:=192) (m:=192) (z:=42250) (w:=40676) s117_118 s118_119
private theorem s119_120 : Sum (candidate 2) 481601 192 39564 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 2) 481793 192 36614 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 2) 481985 192 33829 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 2) 481793 384 70443 := join (a:=481793) (n:=192) (m:=192) (z:=36614) (w:=33829) s120_121 s121_122
private theorem s119_122 : Sum (candidate 2) 481601 576 110007 := join (a:=481601) (n:=192) (m:=384) (z:=39564) (w:=70443) s119_120 s120_122
private theorem s117_122 : Sum (candidate 2) 481217 960 192933 := join (a:=481217) (n:=384) (m:=576) (z:=82926) (w:=110007) s117_119 s119_122
private theorem s122_123 : Sum (candidate 2) 482177 192 34524 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 2) 482369 192 32926 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 2) 482561 192 34686 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 2) 482369 384 67612 := join (a:=482369) (n:=192) (m:=192) (z:=32926) (w:=34686) s123_124 s124_125
private theorem s122_125 : Sum (candidate 2) 482177 576 102136 := join (a:=482177) (n:=192) (m:=384) (z:=34524) (w:=67612) s122_123 s123_125
private theorem s125_126 : Sum (candidate 2) 482753 192 33335 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 2) 482945 192 32843 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 2) 483137 192 28841 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 2) 482945 384 61684 := join (a:=482945) (n:=192) (m:=192) (z:=32843) (w:=28841) s126_127 s127_128
private theorem s125_128 : Sum (candidate 2) 482753 576 95019 := join (a:=482753) (n:=192) (m:=384) (z:=33335) (w:=61684) s125_126 s126_128
private theorem s122_128 : Sum (candidate 2) 482177 1152 197155 := join (a:=482177) (n:=576) (m:=576) (z:=102136) (w:=95019) s122_125 s125_128
private theorem s117_128 : Sum (candidate 2) 481217 2112 390088 := join (a:=481217) (n:=960) (m:=1152) (z:=192933) (w:=197155) s117_122 s122_128
private theorem s106_128 : Sum (candidate 2) 479105 4224 895726 := join (a:=479105) (n:=2112) (m:=2112) (z:=505638) (w:=390088) s106_117 s117_128
private theorem s85_128 : Sum (candidate 2) 475073 8256 2013336 := join (a:=475073) (n:=4032) (m:=4224) (z:=1117610) (w:=895726) s85_106 s106_128
private theorem s128_129 : Sum (candidate 2) 483329 192 26890 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 2) 483521 192 26968 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 2) 483329 384 53858 := join (a:=483329) (n:=192) (m:=192) (z:=26890) (w:=26968) s128_129 s129_130
private theorem s130_131 : Sum (candidate 2) 483713 192 27062 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 2) 483905 192 26339 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 2) 484097 192 21541 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 2) 483905 384 47880 := join (a:=483905) (n:=192) (m:=192) (z:=26339) (w:=21541) s131_132 s132_133
private theorem s130_133 : Sum (candidate 2) 483713 576 74942 := join (a:=483713) (n:=192) (m:=384) (z:=27062) (w:=47880) s130_131 s131_133
private theorem s128_133 : Sum (candidate 2) 483329 960 128800 := join (a:=483329) (n:=384) (m:=576) (z:=53858) (w:=74942) s128_130 s130_133
private theorem s133_134 : Sum (candidate 2) 484289 192 17922 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 2) 484481 192 16256 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 2) 484289 384 34178 := join (a:=484289) (n:=192) (m:=192) (z:=17922) (w:=16256) s133_134 s134_135
private theorem s135_136 : Sum (candidate 2) 484673 192 14784 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 2) 484865 192 9441 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 2) 485057 192 7766 := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 2) 484865 384 17207 := join (a:=484865) (n:=192) (m:=192) (z:=9441) (w:=7766) s136_137 s137_138
private theorem s135_138 : Sum (candidate 2) 484673 576 31991 := join (a:=484673) (n:=192) (m:=384) (z:=14784) (w:=17207) s135_136 s136_138
private theorem s133_138 : Sum (candidate 2) 484289 960 66169 := join (a:=484289) (n:=384) (m:=576) (z:=34178) (w:=31991) s133_135 s135_138
private theorem s128_138 : Sum (candidate 2) 483329 1920 194969 := join (a:=483329) (n:=960) (m:=960) (z:=128800) (w:=66169) s128_133 s133_138
private theorem s138_139 : Sum (candidate 2) 485249 192 6972 := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 2) 485441 192 12190 := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 2) 485249 384 19162 := join (a:=485249) (n:=192) (m:=192) (z:=6972) (w:=12190) s138_139 s139_140
private theorem s140_141 : Sum (candidate 2) 485633 192 12150 := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 2) 485825 192 15034 := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 2) 486017 192 18643 := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 2) 485825 384 33677 := join (a:=485825) (n:=192) (m:=192) (z:=15034) (w:=18643) s141_142 s142_143
private theorem s140_143 : Sum (candidate 2) 485633 576 45827 := join (a:=485633) (n:=192) (m:=384) (z:=12150) (w:=33677) s140_141 s141_143
private theorem s138_143 : Sum (candidate 2) 485249 960 64989 := join (a:=485249) (n:=384) (m:=576) (z:=19162) (w:=45827) s138_140 s140_143
private theorem s143_144 : Sum (candidate 2) 486209 192 20157 := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 2) 486401 192 18371 := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 2) 486593 192 15910 := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 2) 486401 384 34281 := join (a:=486401) (n:=192) (m:=192) (z:=18371) (w:=15910) s144_145 s145_146
private theorem s143_146 : Sum (candidate 2) 486209 576 54438 := join (a:=486209) (n:=192) (m:=384) (z:=20157) (w:=34281) s143_144 s144_146
private theorem s146_147 : Sum (candidate 2) 486785 192 15491 := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 2) 486977 192 12105 := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 2) 487169 192 12943 := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 2) 486977 384 25048 := join (a:=486977) (n:=192) (m:=192) (z:=12105) (w:=12943) s147_148 s148_149
private theorem s146_149 : Sum (candidate 2) 486785 576 40539 := join (a:=486785) (n:=192) (m:=384) (z:=15491) (w:=25048) s146_147 s147_149
private theorem s143_149 : Sum (candidate 2) 486209 1152 94977 := join (a:=486209) (n:=576) (m:=576) (z:=54438) (w:=40539) s143_146 s146_149
private theorem s138_149 : Sum (candidate 2) 485249 2112 159966 := join (a:=485249) (n:=960) (m:=1152) (z:=64989) (w:=94977) s138_143 s143_149
private theorem s128_149 : Sum (candidate 2) 483329 4032 354935 := join (a:=483329) (n:=1920) (m:=2112) (z:=194969) (w:=159966) s128_138 s138_149
private theorem s149_150 : Sum (candidate 2) 487361 192 12518 := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 2) 487553 192 10434 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 2) 487361 384 22952 := join (a:=487361) (n:=192) (m:=192) (z:=12518) (w:=10434) s149_150 s150_151
private theorem s151_152 : Sum (candidate 2) 487745 192 12975 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 2) 487937 192 12447 := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 2) 488129 192 11678 := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 2) 487937 384 24125 := join (a:=487937) (n:=192) (m:=192) (z:=12447) (w:=11678) s152_153 s153_154
private theorem s151_154 : Sum (candidate 2) 487745 576 37100 := join (a:=487745) (n:=192) (m:=384) (z:=12975) (w:=24125) s151_152 s152_154
private theorem s149_154 : Sum (candidate 2) 487361 960 60052 := join (a:=487361) (n:=384) (m:=576) (z:=22952) (w:=37100) s149_151 s151_154
private theorem s154_155 : Sum (candidate 2) 488321 192 7927 := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 2) 488513 192 11131 := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 2) 488705 192 14573 := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 2) 488513 384 25704 := join (a:=488513) (n:=192) (m:=192) (z:=11131) (w:=14573) s155_156 s156_157
private theorem s154_157 : Sum (candidate 2) 488321 576 33631 := join (a:=488321) (n:=192) (m:=384) (z:=7927) (w:=25704) s154_155 s155_157
private theorem s157_158 : Sum (candidate 2) 488897 192 11655 := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 2) 489089 192 10739 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 2) 489281 192 10427 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 2) 489089 384 21166 := join (a:=489089) (n:=192) (m:=192) (z:=10739) (w:=10427) s158_159 s159_160
private theorem s157_160 : Sum (candidate 2) 488897 576 32821 := join (a:=488897) (n:=192) (m:=384) (z:=11655) (w:=21166) s157_158 s158_160
private theorem s154_160 : Sum (candidate 2) 488321 1152 66452 := join (a:=488321) (n:=576) (m:=576) (z:=33631) (w:=32821) s154_157 s157_160
private theorem s149_160 : Sum (candidate 2) 487361 2112 126504 := join (a:=487361) (n:=960) (m:=1152) (z:=60052) (w:=66452) s149_154 s154_160
private theorem s160_161 : Sum (candidate 2) 489473 192 13985 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 2) 489665 192 18709 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 2) 489473 384 32694 := join (a:=489473) (n:=192) (m:=192) (z:=13985) (w:=18709) s160_161 s161_162
private theorem s162_163 : Sum (candidate 2) 489857 192 18144 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 2) 490049 192 17034 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 2) 490241 192 20010 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 2) 490049 384 37044 := join (a:=490049) (n:=192) (m:=192) (z:=17034) (w:=20010) s163_164 s164_165
private theorem s162_165 : Sum (candidate 2) 489857 576 55188 := join (a:=489857) (n:=192) (m:=384) (z:=18144) (w:=37044) s162_163 s163_165
private theorem s160_165 : Sum (candidate 2) 489473 960 87882 := join (a:=489473) (n:=384) (m:=576) (z:=32694) (w:=55188) s160_162 s162_165
private theorem s165_166 : Sum (candidate 2) 490433 192 22766 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 2) 490625 192 23484 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 2) 490817 192 27508 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 2) 490625 384 50992 := join (a:=490625) (n:=192) (m:=192) (z:=23484) (w:=27508) s166_167 s167_168
private theorem s165_168 : Sum (candidate 2) 490433 576 73758 := join (a:=490433) (n:=192) (m:=384) (z:=22766) (w:=50992) s165_166 s166_168
private theorem s168_169 : Sum (candidate 2) 491009 192 26150 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 2) 491201 192 25317 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 2) 491393 128 18232 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 2) 491201 320 43549 := join (a:=491201) (n:=192) (m:=128) (z:=25317) (w:=18232) s169_170 s170_171
private theorem s168_171 : Sum (candidate 2) 491009 512 69699 := join (a:=491009) (n:=192) (m:=320) (z:=26150) (w:=43549) s168_169 s169_171
private theorem s165_171 : Sum (candidate 2) 490433 1088 143457 := join (a:=490433) (n:=576) (m:=512) (z:=73758) (w:=69699) s165_168 s168_171
private theorem s160_171 : Sum (candidate 2) 489473 2048 231339 := join (a:=489473) (n:=960) (m:=1088) (z:=87882) (w:=143457) s160_165 s165_171
private theorem s149_171 : Sum (candidate 2) 487361 4160 357843 := join (a:=487361) (n:=2112) (m:=2048) (z:=126504) (w:=231339) s149_160 s160_171
private theorem s128_171 : Sum (candidate 2) 483329 8192 712778 := join (a:=483329) (n:=4032) (m:=4160) (z:=354935) (w:=357843) s128_149 s149_171
private theorem s85_171 : Sum (candidate 2) 475073 16448 2726114 := join (a:=475073) (n:=8256) (m:=8192) (z:=2013336) (w:=712778) s85_128 s128_171
private theorem s0_171 : Sum (candidate 2) 458753 32768 8256427 := join (a:=458753) (n:=16320) (m:=16448) (z:=5530313) (w:=2726114) s0_85 s85_171
public theorem bound : Sum (candidate 2) 458753 32768 8256427 := s0_171
end ButheNumeric.Rect.RectHead2Part14
