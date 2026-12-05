module
public import RectOps
namespace ButheNumeric.Rect.RectHead2Part08
private theorem s0_1 : Sum (candidate 2) 262145 192 10346 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 2) 262337 192 6253 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 2) 262145 384 16599 := join (a:=262145) (n:=192) (m:=192) (z:=10346) (w:=6253) s0_1 s1_2
private theorem s2_3 : Sum (candidate 2) 262529 192 4880 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 2) 262721 192 2497 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 2) 262913 192 (-208) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 2) 262721 384 2289 := join (a:=262721) (n:=192) (m:=192) (z:=2497) (w:=(-208)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 2) 262529 576 7169 := join (a:=262529) (n:=192) (m:=384) (z:=4880) (w:=2289) s2_3 s3_5
private theorem s0_5 : Sum (candidate 2) 262145 960 23768 := join (a:=262145) (n:=384) (m:=576) (z:=16599) (w:=7169) s0_2 s2_5
private theorem s5_6 : Sum (candidate 2) 263105 192 2596 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 2) 263297 192 4489 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 2) 263105 384 7085 := join (a:=263105) (n:=192) (m:=192) (z:=2596) (w:=4489) s5_6 s6_7
private theorem s7_8 : Sum (candidate 2) 263489 192 6805 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 2) 263681 192 10123 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 2) 263873 192 6138 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 2) 263681 384 16261 := join (a:=263681) (n:=192) (m:=192) (z:=10123) (w:=6138) s8_9 s9_10
private theorem s7_10 : Sum (candidate 2) 263489 576 23066 := join (a:=263489) (n:=192) (m:=384) (z:=6805) (w:=16261) s7_8 s8_10
private theorem s5_10 : Sum (candidate 2) 263105 960 30151 := join (a:=263105) (n:=384) (m:=576) (z:=7085) (w:=23066) s5_7 s7_10
private theorem s0_10 : Sum (candidate 2) 262145 1920 53919 := join (a:=262145) (n:=960) (m:=960) (z:=23768) (w:=30151) s0_5 s5_10
private theorem s10_11 : Sum (candidate 2) 264065 192 9355 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 2) 264257 192 13385 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 2) 264065 384 22740 := join (a:=264065) (n:=192) (m:=192) (z:=9355) (w:=13385) s10_11 s11_12
private theorem s12_13 : Sum (candidate 2) 264449 192 14166 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 2) 264641 192 17699 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 2) 264833 192 13696 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 2) 264641 384 31395 := join (a:=264641) (n:=192) (m:=192) (z:=17699) (w:=13696) s13_14 s14_15
private theorem s12_15 : Sum (candidate 2) 264449 576 45561 := join (a:=264449) (n:=192) (m:=384) (z:=14166) (w:=31395) s12_13 s13_15
private theorem s10_15 : Sum (candidate 2) 264065 960 68301 := join (a:=264065) (n:=384) (m:=576) (z:=22740) (w:=45561) s10_12 s12_15
private theorem s15_16 : Sum (candidate 2) 265025 192 15169 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 2) 265217 192 17883 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 2) 265409 192 18459 := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 2) 265217 384 36342 := join (a:=265217) (n:=192) (m:=192) (z:=17883) (w:=18459) s16_17 s17_18
private theorem s15_18 : Sum (candidate 2) 265025 576 51511 := join (a:=265025) (n:=192) (m:=384) (z:=15169) (w:=36342) s15_16 s16_18
private theorem s18_19 : Sum (candidate 2) 265601 192 19859 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 2) 265793 192 22598 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 2) 265985 192 21288 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 2) 265793 384 43886 := join (a:=265793) (n:=192) (m:=192) (z:=22598) (w:=21288) s19_20 s20_21
private theorem s18_21 : Sum (candidate 2) 265601 576 63745 := join (a:=265601) (n:=192) (m:=384) (z:=19859) (w:=43886) s18_19 s19_21
private theorem s15_21 : Sum (candidate 2) 265025 1152 115256 := join (a:=265025) (n:=576) (m:=576) (z:=51511) (w:=63745) s15_18 s18_21
private theorem s10_21 : Sum (candidate 2) 264065 2112 183557 := join (a:=264065) (n:=960) (m:=1152) (z:=68301) (w:=115256) s10_15 s15_21
private theorem s0_21 : Sum (candidate 2) 262145 4032 237476 := join (a:=262145) (n:=1920) (m:=2112) (z:=53919) (w:=183557) s0_10 s10_21
private theorem s21_22 : Sum (candidate 2) 266177 192 24057 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 2) 266369 192 32261 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 2) 266177 384 56318 := join (a:=266177) (n:=192) (m:=192) (z:=24057) (w:=32261) s21_22 s22_23
private theorem s23_24 : Sum (candidate 2) 266561 192 34371 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 2) 266753 192 30976 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 2) 266945 192 25646 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 2) 266753 384 56622 := join (a:=266753) (n:=192) (m:=192) (z:=30976) (w:=25646) s24_25 s25_26
private theorem s23_26 : Sum (candidate 2) 266561 576 90993 := join (a:=266561) (n:=192) (m:=384) (z:=34371) (w:=56622) s23_24 s24_26
private theorem s21_26 : Sum (candidate 2) 266177 960 147311 := join (a:=266177) (n:=384) (m:=576) (z:=56318) (w:=90993) s21_23 s23_26
private theorem s26_27 : Sum (candidate 2) 267137 192 25874 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 2) 267329 192 24370 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 2) 267137 384 50244 := join (a:=267137) (n:=192) (m:=192) (z:=25874) (w:=24370) s26_27 s27_28
private theorem s28_29 : Sum (candidate 2) 267521 192 24237 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 2) 267713 192 26127 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 2) 267905 192 31596 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 2) 267713 384 57723 := join (a:=267713) (n:=192) (m:=192) (z:=26127) (w:=31596) s29_30 s30_31
private theorem s28_31 : Sum (candidate 2) 267521 576 81960 := join (a:=267521) (n:=192) (m:=384) (z:=24237) (w:=57723) s28_29 s29_31
private theorem s26_31 : Sum (candidate 2) 267137 960 132204 := join (a:=267137) (n:=384) (m:=576) (z:=50244) (w:=81960) s26_28 s28_31
private theorem s21_31 : Sum (candidate 2) 266177 1920 279515 := join (a:=266177) (n:=960) (m:=960) (z:=147311) (w:=132204) s21_26 s26_31
private theorem s31_32 : Sum (candidate 2) 268097 192 35527 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 2) 268289 192 36297 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 2) 268097 384 71824 := join (a:=268097) (n:=192) (m:=192) (z:=35527) (w:=36297) s31_32 s32_33
private theorem s33_34 : Sum (candidate 2) 268481 192 34307 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 2) 268673 192 33480 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 2) 268865 192 36012 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 2) 268673 384 69492 := join (a:=268673) (n:=192) (m:=192) (z:=33480) (w:=36012) s34_35 s35_36
private theorem s33_36 : Sum (candidate 2) 268481 576 103799 := join (a:=268481) (n:=192) (m:=384) (z:=34307) (w:=69492) s33_34 s34_36
private theorem s31_36 : Sum (candidate 2) 268097 960 175623 := join (a:=268097) (n:=384) (m:=576) (z:=71824) (w:=103799) s31_33 s33_36
private theorem s36_37 : Sum (candidate 2) 269057 192 42533 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 2) 269249 192 48660 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 2) 269441 192 59215 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 2) 269249 384 107875 := join (a:=269249) (n:=192) (m:=192) (z:=48660) (w:=59215) s37_38 s38_39
private theorem s36_39 : Sum (candidate 2) 269057 576 150408 := join (a:=269057) (n:=192) (m:=384) (z:=42533) (w:=107875) s36_37 s37_39
private theorem s39_40 : Sum (candidate 2) 269633 192 68478 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 2) 269825 192 69835 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 2) 270017 192 71671 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 2) 269825 384 141506 := join (a:=269825) (n:=192) (m:=192) (z:=69835) (w:=71671) s40_41 s41_42
private theorem s39_42 : Sum (candidate 2) 269633 576 209984 := join (a:=269633) (n:=192) (m:=384) (z:=68478) (w:=141506) s39_40 s40_42
private theorem s36_42 : Sum (candidate 2) 269057 1152 360392 := join (a:=269057) (n:=576) (m:=576) (z:=150408) (w:=209984) s36_39 s39_42
private theorem s31_42 : Sum (candidate 2) 268097 2112 536015 := join (a:=268097) (n:=960) (m:=1152) (z:=175623) (w:=360392) s31_36 s36_42
private theorem s21_42 : Sum (candidate 2) 266177 4032 815530 := join (a:=266177) (n:=1920) (m:=2112) (z:=279515) (w:=536015) s21_31 s31_42
private theorem s0_42 : Sum (candidate 2) 262145 8064 1053006 := join (a:=262145) (n:=4032) (m:=4032) (z:=237476) (w:=815530) s0_21 s21_42
private theorem s42_43 : Sum (candidate 2) 270209 192 65628 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 2) 270401 192 64228 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 2) 270209 384 129856 := join (a:=270209) (n:=192) (m:=192) (z:=65628) (w:=64228) s42_43 s43_44
private theorem s44_45 : Sum (candidate 2) 270593 192 63905 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 2) 270785 192 65369 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 2) 270977 192 68269 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 2) 270785 384 133638 := join (a:=270785) (n:=192) (m:=192) (z:=65369) (w:=68269) s45_46 s46_47
private theorem s44_47 : Sum (candidate 2) 270593 576 197543 := join (a:=270593) (n:=192) (m:=384) (z:=63905) (w:=133638) s44_45 s45_47
private theorem s42_47 : Sum (candidate 2) 270209 960 327399 := join (a:=270209) (n:=384) (m:=576) (z:=129856) (w:=197543) s42_44 s44_47
private theorem s47_48 : Sum (candidate 2) 271169 192 65291 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 2) 271361 192 67972 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 2) 271169 384 133263 := join (a:=271169) (n:=192) (m:=192) (z:=65291) (w:=67972) s47_48 s48_49
private theorem s49_50 : Sum (candidate 2) 271553 192 63946 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 2) 271745 192 64599 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 2) 271937 192 61849 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 2) 271745 384 126448 := join (a:=271745) (n:=192) (m:=192) (z:=64599) (w:=61849) s50_51 s51_52
private theorem s49_52 : Sum (candidate 2) 271553 576 190394 := join (a:=271553) (n:=192) (m:=384) (z:=63946) (w:=126448) s49_50 s50_52
private theorem s47_52 : Sum (candidate 2) 271169 960 323657 := join (a:=271169) (n:=384) (m:=576) (z:=133263) (w:=190394) s47_49 s49_52
private theorem s42_52 : Sum (candidate 2) 270209 1920 651056 := join (a:=270209) (n:=960) (m:=960) (z:=327399) (w:=323657) s42_47 s47_52
private theorem s52_53 : Sum (candidate 2) 272129 192 54334 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 2) 272321 192 45626 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 2) 272129 384 99960 := join (a:=272129) (n:=192) (m:=192) (z:=54334) (w:=45626) s52_53 s53_54
private theorem s54_55 : Sum (candidate 2) 272513 192 49033 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 2) 272705 192 52526 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 2) 272897 192 52960 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 2) 272705 384 105486 := join (a:=272705) (n:=192) (m:=192) (z:=52526) (w:=52960) s55_56 s56_57
private theorem s54_57 : Sum (candidate 2) 272513 576 154519 := join (a:=272513) (n:=192) (m:=384) (z:=49033) (w:=105486) s54_55 s55_57
private theorem s52_57 : Sum (candidate 2) 272129 960 254479 := join (a:=272129) (n:=384) (m:=576) (z:=99960) (w:=154519) s52_54 s54_57
private theorem s57_58 : Sum (candidate 2) 273089 192 56593 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 2) 273281 192 57153 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 2) 273473 192 56875 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 2) 273281 384 114028 := join (a:=273281) (n:=192) (m:=192) (z:=57153) (w:=56875) s58_59 s59_60
private theorem s57_60 : Sum (candidate 2) 273089 576 170621 := join (a:=273089) (n:=192) (m:=384) (z:=56593) (w:=114028) s57_58 s58_60
private theorem s60_61 : Sum (candidate 2) 273665 192 57619 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 2) 273857 192 63500 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 2) 274049 192 70472 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 2) 273857 384 133972 := join (a:=273857) (n:=192) (m:=192) (z:=63500) (w:=70472) s61_62 s62_63
private theorem s60_63 : Sum (candidate 2) 273665 576 191591 := join (a:=273665) (n:=192) (m:=384) (z:=57619) (w:=133972) s60_61 s61_63
private theorem s57_63 : Sum (candidate 2) 273089 1152 362212 := join (a:=273089) (n:=576) (m:=576) (z:=170621) (w:=191591) s57_60 s60_63
private theorem s52_63 : Sum (candidate 2) 272129 2112 616691 := join (a:=272129) (n:=960) (m:=1152) (z:=254479) (w:=362212) s52_57 s57_63
private theorem s42_63 : Sum (candidate 2) 270209 4032 1267747 := join (a:=270209) (n:=1920) (m:=2112) (z:=651056) (w:=616691) s42_52 s52_63
private theorem s63_64 : Sum (candidate 2) 274241 192 75897 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 2) 274433 192 77671 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 2) 274241 384 153568 := join (a:=274241) (n:=192) (m:=192) (z:=75897) (w:=77671) s63_64 s64_65
private theorem s65_66 : Sum (candidate 2) 274625 192 79579 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 2) 274817 192 73836 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 2) 275009 192 67683 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 2) 274817 384 141519 := join (a:=274817) (n:=192) (m:=192) (z:=73836) (w:=67683) s66_67 s67_68
private theorem s65_68 : Sum (candidate 2) 274625 576 221098 := join (a:=274625) (n:=192) (m:=384) (z:=79579) (w:=141519) s65_66 s66_68
private theorem s63_68 : Sum (candidate 2) 274241 960 374666 := join (a:=274241) (n:=384) (m:=576) (z:=153568) (w:=221098) s63_65 s65_68
private theorem s68_69 : Sum (candidate 2) 275201 192 66593 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 2) 275393 192 73290 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 2) 275585 192 70412 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 2) 275393 384 143702 := join (a:=275393) (n:=192) (m:=192) (z:=73290) (w:=70412) s69_70 s70_71
private theorem s68_71 : Sum (candidate 2) 275201 576 210295 := join (a:=275201) (n:=192) (m:=384) (z:=66593) (w:=143702) s68_69 s69_71
private theorem s71_72 : Sum (candidate 2) 275777 192 71871 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 2) 275969 192 69808 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 2) 276161 192 73827 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 2) 275969 384 143635 := join (a:=275969) (n:=192) (m:=192) (z:=69808) (w:=73827) s72_73 s73_74
private theorem s71_74 : Sum (candidate 2) 275777 576 215506 := join (a:=275777) (n:=192) (m:=384) (z:=71871) (w:=143635) s71_72 s72_74
private theorem s68_74 : Sum (candidate 2) 275201 1152 425801 := join (a:=275201) (n:=576) (m:=576) (z:=210295) (w:=215506) s68_71 s71_74
private theorem s63_74 : Sum (candidate 2) 274241 2112 800467 := join (a:=274241) (n:=960) (m:=1152) (z:=374666) (w:=425801) s63_68 s68_74
private theorem s74_75 : Sum (candidate 2) 276353 192 72550 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 2) 276545 192 72506 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 2) 276353 384 145056 := join (a:=276353) (n:=192) (m:=192) (z:=72550) (w:=72506) s74_75 s75_76
private theorem s76_77 : Sum (candidate 2) 276737 192 71921 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 2) 276929 192 79525 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 2) 277121 192 80511 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 2) 276929 384 160036 := join (a:=276929) (n:=192) (m:=192) (z:=79525) (w:=80511) s77_78 s78_79
private theorem s76_79 : Sum (candidate 2) 276737 576 231957 := join (a:=276737) (n:=192) (m:=384) (z:=71921) (w:=160036) s76_77 s77_79
private theorem s74_79 : Sum (candidate 2) 276353 960 377013 := join (a:=276353) (n:=384) (m:=576) (z:=145056) (w:=231957) s74_76 s76_79
private theorem s79_80 : Sum (candidate 2) 277313 192 83587 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 2) 277505 192 79299 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 2) 277697 192 79423 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 2) 277505 384 158722 := join (a:=277505) (n:=192) (m:=192) (z:=79299) (w:=79423) s80_81 s81_82
private theorem s79_82 : Sum (candidate 2) 277313 576 242309 := join (a:=277313) (n:=192) (m:=384) (z:=83587) (w:=158722) s79_80 s80_82
private theorem s82_83 : Sum (candidate 2) 277889 192 90136 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 2) 278081 192 98416 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 2) 278273 192 98578 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 2) 278081 384 196994 := join (a:=278081) (n:=192) (m:=192) (z:=98416) (w:=98578) s83_84 s84_85
private theorem s82_85 : Sum (candidate 2) 277889 576 287130 := join (a:=277889) (n:=192) (m:=384) (z:=90136) (w:=196994) s82_83 s83_85
private theorem s79_85 : Sum (candidate 2) 277313 1152 529439 := join (a:=277313) (n:=576) (m:=576) (z:=242309) (w:=287130) s79_82 s82_85
private theorem s74_85 : Sum (candidate 2) 276353 2112 906452 := join (a:=276353) (n:=960) (m:=1152) (z:=377013) (w:=529439) s74_79 s79_85
private theorem s63_85 : Sum (candidate 2) 274241 4224 1706919 := join (a:=274241) (n:=2112) (m:=2112) (z:=800467) (w:=906452) s63_74 s74_85
private theorem s42_85 : Sum (candidate 2) 270209 8256 2974666 := join (a:=270209) (n:=4032) (m:=4224) (z:=1267747) (w:=1706919) s42_63 s63_85
private theorem s0_85 : Sum (candidate 2) 262145 16320 4027672 := join (a:=262145) (n:=8064) (m:=8256) (z:=1053006) (w:=2974666) s0_42 s42_85
private theorem s85_86 : Sum (candidate 2) 278465 192 100889 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 2) 278657 192 102273 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 2) 278465 384 203162 := join (a:=278465) (n:=192) (m:=192) (z:=100889) (w:=102273) s85_86 s86_87
private theorem s87_88 : Sum (candidate 2) 278849 192 98732 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 2) 279041 192 98911 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 2) 279233 192 99140 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 2) 279041 384 198051 := join (a:=279041) (n:=192) (m:=192) (z:=98911) (w:=99140) s88_89 s89_90
private theorem s87_90 : Sum (candidate 2) 278849 576 296783 := join (a:=278849) (n:=192) (m:=384) (z:=98732) (w:=198051) s87_88 s88_90
private theorem s85_90 : Sum (candidate 2) 278465 960 499945 := join (a:=278465) (n:=384) (m:=576) (z:=203162) (w:=296783) s85_87 s87_90
private theorem s90_91 : Sum (candidate 2) 279425 192 96623 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 2) 279617 192 90740 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 2) 279425 384 187363 := join (a:=279425) (n:=192) (m:=192) (z:=96623) (w:=90740) s90_91 s91_92
private theorem s92_93 : Sum (candidate 2) 279809 192 95381 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 2) 280001 192 88902 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 2) 280193 192 82615 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 2) 280001 384 171517 := join (a:=280001) (n:=192) (m:=192) (z:=88902) (w:=82615) s93_94 s94_95
private theorem s92_95 : Sum (candidate 2) 279809 576 266898 := join (a:=279809) (n:=192) (m:=384) (z:=95381) (w:=171517) s92_93 s93_95
private theorem s90_95 : Sum (candidate 2) 279425 960 454261 := join (a:=279425) (n:=384) (m:=576) (z:=187363) (w:=266898) s90_92 s92_95
private theorem s85_95 : Sum (candidate 2) 278465 1920 954206 := join (a:=278465) (n:=960) (m:=960) (z:=499945) (w:=454261) s85_90 s90_95
private theorem s95_96 : Sum (candidate 2) 280385 192 79554 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 2) 280577 192 84160 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 2) 280385 384 163714 := join (a:=280385) (n:=192) (m:=192) (z:=79554) (w:=84160) s95_96 s96_97
private theorem s97_98 : Sum (candidate 2) 280769 192 87682 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 2) 280961 192 88528 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 2) 281153 192 89581 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 2) 280961 384 178109 := join (a:=280961) (n:=192) (m:=192) (z:=88528) (w:=89581) s98_99 s99_100
private theorem s97_100 : Sum (candidate 2) 280769 576 265791 := join (a:=280769) (n:=192) (m:=384) (z:=87682) (w:=178109) s97_98 s98_100
private theorem s95_100 : Sum (candidate 2) 280385 960 429505 := join (a:=280385) (n:=384) (m:=576) (z:=163714) (w:=265791) s95_97 s97_100
private theorem s100_101 : Sum (candidate 2) 281345 192 85895 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 2) 281537 192 86386 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 2) 281729 192 87255 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 2) 281537 384 173641 := join (a:=281537) (n:=192) (m:=192) (z:=86386) (w:=87255) s101_102 s102_103
private theorem s100_103 : Sum (candidate 2) 281345 576 259536 := join (a:=281345) (n:=192) (m:=384) (z:=85895) (w:=173641) s100_101 s101_103
private theorem s103_104 : Sum (candidate 2) 281921 192 89829 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 2) 282113 192 87660 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 2) 282305 192 86566 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 2) 282113 384 174226 := join (a:=282113) (n:=192) (m:=192) (z:=87660) (w:=86566) s104_105 s105_106
private theorem s103_106 : Sum (candidate 2) 281921 576 264055 := join (a:=281921) (n:=192) (m:=384) (z:=89829) (w:=174226) s103_104 s104_106
private theorem s100_106 : Sum (candidate 2) 281345 1152 523591 := join (a:=281345) (n:=576) (m:=576) (z:=259536) (w:=264055) s100_103 s103_106
private theorem s95_106 : Sum (candidate 2) 280385 2112 953096 := join (a:=280385) (n:=960) (m:=1152) (z:=429505) (w:=523591) s95_100 s100_106
private theorem s85_106 : Sum (candidate 2) 278465 4032 1907302 := join (a:=278465) (n:=1920) (m:=2112) (z:=954206) (w:=953096) s85_95 s95_106
private theorem s106_107 : Sum (candidate 2) 282497 192 83134 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 2) 282689 192 85904 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 2) 282497 384 169038 := join (a:=282497) (n:=192) (m:=192) (z:=83134) (w:=85904) s106_107 s107_108
private theorem s108_109 : Sum (candidate 2) 282881 192 81430 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 2) 283073 192 82901 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 2) 283265 192 84543 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 2) 283073 384 167444 := join (a:=283073) (n:=192) (m:=192) (z:=82901) (w:=84543) s109_110 s110_111
private theorem s108_111 : Sum (candidate 2) 282881 576 248874 := join (a:=282881) (n:=192) (m:=384) (z:=81430) (w:=167444) s108_109 s109_111
private theorem s106_111 : Sum (candidate 2) 282497 960 417912 := join (a:=282497) (n:=384) (m:=576) (z:=169038) (w:=248874) s106_108 s108_111
private theorem s111_112 : Sum (candidate 2) 283457 192 89582 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 2) 283649 192 86926 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 2) 283841 192 78273 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 2) 283649 384 165199 := join (a:=283649) (n:=192) (m:=192) (z:=86926) (w:=78273) s112_113 s113_114
private theorem s111_114 : Sum (candidate 2) 283457 576 254781 := join (a:=283457) (n:=192) (m:=384) (z:=89582) (w:=165199) s111_112 s112_114
private theorem s114_115 : Sum (candidate 2) 284033 192 67617 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 2) 284225 192 61984 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 2) 284417 192 57078 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 2) 284225 384 119062 := join (a:=284225) (n:=192) (m:=192) (z:=61984) (w:=57078) s115_116 s116_117
private theorem s114_117 : Sum (candidate 2) 284033 576 186679 := join (a:=284033) (n:=192) (m:=384) (z:=67617) (w:=119062) s114_115 s115_117
private theorem s111_117 : Sum (candidate 2) 283457 1152 441460 := join (a:=283457) (n:=576) (m:=576) (z:=254781) (w:=186679) s111_114 s114_117
private theorem s106_117 : Sum (candidate 2) 282497 2112 859372 := join (a:=282497) (n:=960) (m:=1152) (z:=417912) (w:=441460) s106_111 s111_117
private theorem s117_118 : Sum (candidate 2) 284609 192 54421 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 2) 284801 192 52180 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 2) 284609 384 106601 := join (a:=284609) (n:=192) (m:=192) (z:=54421) (w:=52180) s117_118 s118_119
private theorem s119_120 : Sum (candidate 2) 284993 192 52933 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 2) 285185 192 55805 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 2) 285377 192 55680 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 2) 285185 384 111485 := join (a:=285185) (n:=192) (m:=192) (z:=55805) (w:=55680) s120_121 s121_122
private theorem s119_122 : Sum (candidate 2) 284993 576 164418 := join (a:=284993) (n:=192) (m:=384) (z:=52933) (w:=111485) s119_120 s120_122
private theorem s117_122 : Sum (candidate 2) 284609 960 271019 := join (a:=284609) (n:=384) (m:=576) (z:=106601) (w:=164418) s117_119 s119_122
private theorem s122_123 : Sum (candidate 2) 285569 192 52681 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 2) 285761 192 52900 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 2) 285953 192 55012 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 2) 285761 384 107912 := join (a:=285761) (n:=192) (m:=192) (z:=52900) (w:=55012) s123_124 s124_125
private theorem s122_125 : Sum (candidate 2) 285569 576 160593 := join (a:=285569) (n:=192) (m:=384) (z:=52681) (w:=107912) s122_123 s123_125
private theorem s125_126 : Sum (candidate 2) 286145 192 62606 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 2) 286337 192 71335 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 2) 286529 192 67136 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 2) 286337 384 138471 := join (a:=286337) (n:=192) (m:=192) (z:=71335) (w:=67136) s126_127 s127_128
private theorem s125_128 : Sum (candidate 2) 286145 576 201077 := join (a:=286145) (n:=192) (m:=384) (z:=62606) (w:=138471) s125_126 s126_128
private theorem s122_128 : Sum (candidate 2) 285569 1152 361670 := join (a:=285569) (n:=576) (m:=576) (z:=160593) (w:=201077) s122_125 s125_128
private theorem s117_128 : Sum (candidate 2) 284609 2112 632689 := join (a:=284609) (n:=960) (m:=1152) (z:=271019) (w:=361670) s117_122 s122_128
private theorem s106_128 : Sum (candidate 2) 282497 4224 1492061 := join (a:=282497) (n:=2112) (m:=2112) (z:=859372) (w:=632689) s106_117 s117_128
private theorem s85_128 : Sum (candidate 2) 278465 8256 3399363 := join (a:=278465) (n:=4032) (m:=4224) (z:=1907302) (w:=1492061) s85_106 s106_128
private theorem s128_129 : Sum (candidate 2) 286721 192 62454 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 2) 286913 192 63336 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 2) 286721 384 125790 := join (a:=286721) (n:=192) (m:=192) (z:=62454) (w:=63336) s128_129 s129_130
private theorem s130_131 : Sum (candidate 2) 287105 192 60534 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 2) 287297 192 65849 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 2) 287489 192 68991 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 2) 287297 384 134840 := join (a:=287297) (n:=192) (m:=192) (z:=65849) (w:=68991) s131_132 s132_133
private theorem s130_133 : Sum (candidate 2) 287105 576 195374 := join (a:=287105) (n:=192) (m:=384) (z:=60534) (w:=134840) s130_131 s131_133
private theorem s128_133 : Sum (candidate 2) 286721 960 321164 := join (a:=286721) (n:=384) (m:=576) (z:=125790) (w:=195374) s128_130 s130_133
private theorem s133_134 : Sum (candidate 2) 287681 192 67803 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 2) 287873 192 64905 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 2) 287681 384 132708 := join (a:=287681) (n:=192) (m:=192) (z:=67803) (w:=64905) s133_134 s134_135
private theorem s135_136 : Sum (candidate 2) 288065 192 59867 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 2) 288257 192 58460 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 2) 288449 192 57725 := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 2) 288257 384 116185 := join (a:=288257) (n:=192) (m:=192) (z:=58460) (w:=57725) s136_137 s137_138
private theorem s135_138 : Sum (candidate 2) 288065 576 176052 := join (a:=288065) (n:=192) (m:=384) (z:=59867) (w:=116185) s135_136 s136_138
private theorem s133_138 : Sum (candidate 2) 287681 960 308760 := join (a:=287681) (n:=384) (m:=576) (z:=132708) (w:=176052) s133_135 s135_138
private theorem s128_138 : Sum (candidate 2) 286721 1920 629924 := join (a:=286721) (n:=960) (m:=960) (z:=321164) (w:=308760) s128_133 s133_138
private theorem s138_139 : Sum (candidate 2) 288641 192 53171 := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 2) 288833 192 47685 := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 2) 288641 384 100856 := join (a:=288641) (n:=192) (m:=192) (z:=53171) (w:=47685) s138_139 s139_140
private theorem s140_141 : Sum (candidate 2) 289025 192 46774 := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 2) 289217 192 42631 := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 2) 289409 192 39057 := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 2) 289217 384 81688 := join (a:=289217) (n:=192) (m:=192) (z:=42631) (w:=39057) s141_142 s142_143
private theorem s140_143 : Sum (candidate 2) 289025 576 128462 := join (a:=289025) (n:=192) (m:=384) (z:=46774) (w:=81688) s140_141 s141_143
private theorem s138_143 : Sum (candidate 2) 288641 960 229318 := join (a:=288641) (n:=384) (m:=576) (z:=100856) (w:=128462) s138_140 s140_143
private theorem s143_144 : Sum (candidate 2) 289601 192 42938 := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 2) 289793 192 35987 := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 2) 289985 192 30733 := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 2) 289793 384 66720 := join (a:=289793) (n:=192) (m:=192) (z:=35987) (w:=30733) s144_145 s145_146
private theorem s143_146 : Sum (candidate 2) 289601 576 109658 := join (a:=289601) (n:=192) (m:=384) (z:=42938) (w:=66720) s143_144 s144_146
private theorem s146_147 : Sum (candidate 2) 290177 192 30544 := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 2) 290369 192 27437 := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 2) 290561 192 26648 := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 2) 290369 384 54085 := join (a:=290369) (n:=192) (m:=192) (z:=27437) (w:=26648) s147_148 s148_149
private theorem s146_149 : Sum (candidate 2) 290177 576 84629 := join (a:=290177) (n:=192) (m:=384) (z:=30544) (w:=54085) s146_147 s147_149
private theorem s143_149 : Sum (candidate 2) 289601 1152 194287 := join (a:=289601) (n:=576) (m:=576) (z:=109658) (w:=84629) s143_146 s146_149
private theorem s138_149 : Sum (candidate 2) 288641 2112 423605 := join (a:=288641) (n:=960) (m:=1152) (z:=229318) (w:=194287) s138_143 s143_149
private theorem s128_149 : Sum (candidate 2) 286721 4032 1053529 := join (a:=286721) (n:=1920) (m:=2112) (z:=629924) (w:=423605) s128_138 s138_149
private theorem s149_150 : Sum (candidate 2) 290753 192 26161 := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 2) 290945 192 22877 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 2) 290753 384 49038 := join (a:=290753) (n:=192) (m:=192) (z:=26161) (w:=22877) s149_150 s150_151
private theorem s151_152 : Sum (candidate 2) 291137 192 16323 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 2) 291329 192 20971 := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 2) 291521 192 25221 := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 2) 291329 384 46192 := join (a:=291329) (n:=192) (m:=192) (z:=20971) (w:=25221) s152_153 s153_154
private theorem s151_154 : Sum (candidate 2) 291137 576 62515 := join (a:=291137) (n:=192) (m:=384) (z:=16323) (w:=46192) s151_152 s152_154
private theorem s149_154 : Sum (candidate 2) 290753 960 111553 := join (a:=290753) (n:=384) (m:=576) (z:=49038) (w:=62515) s149_151 s151_154
private theorem s154_155 : Sum (candidate 2) 291713 192 24989 := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 2) 291905 192 17947 := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 2) 292097 192 9113 := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 2) 291905 384 27060 := join (a:=291905) (n:=192) (m:=192) (z:=17947) (w:=9113) s155_156 s156_157
private theorem s154_157 : Sum (candidate 2) 291713 576 52049 := join (a:=291713) (n:=192) (m:=384) (z:=24989) (w:=27060) s154_155 s155_157
private theorem s157_158 : Sum (candidate 2) 292289 192 8169 := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 2) 292481 192 7178 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 2) 292673 192 10159 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 2) 292481 384 17337 := join (a:=292481) (n:=192) (m:=192) (z:=7178) (w:=10159) s158_159 s159_160
private theorem s157_160 : Sum (candidate 2) 292289 576 25506 := join (a:=292289) (n:=192) (m:=384) (z:=8169) (w:=17337) s157_158 s158_160
private theorem s154_160 : Sum (candidate 2) 291713 1152 77555 := join (a:=291713) (n:=576) (m:=576) (z:=52049) (w:=25506) s154_157 s157_160
private theorem s149_160 : Sum (candidate 2) 290753 2112 189108 := join (a:=290753) (n:=960) (m:=1152) (z:=111553) (w:=77555) s149_154 s154_160
private theorem s160_161 : Sum (candidate 2) 292865 192 12887 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 2) 293057 192 18326 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 2) 292865 384 31213 := join (a:=292865) (n:=192) (m:=192) (z:=12887) (w:=18326) s160_161 s161_162
private theorem s162_163 : Sum (candidate 2) 293249 192 19413 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 2) 293441 192 12601 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 2) 293633 192 9882 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 2) 293441 384 22483 := join (a:=293441) (n:=192) (m:=192) (z:=12601) (w:=9882) s163_164 s164_165
private theorem s162_165 : Sum (candidate 2) 293249 576 41896 := join (a:=293249) (n:=192) (m:=384) (z:=19413) (w:=22483) s162_163 s163_165
private theorem s160_165 : Sum (candidate 2) 292865 960 73109 := join (a:=292865) (n:=384) (m:=576) (z:=31213) (w:=41896) s160_162 s162_165
private theorem s165_166 : Sum (candidate 2) 293825 192 18788 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 2) 294017 192 20783 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 2) 294209 192 26151 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 2) 294017 384 46934 := join (a:=294017) (n:=192) (m:=192) (z:=20783) (w:=26151) s166_167 s167_168
private theorem s165_168 : Sum (candidate 2) 293825 576 65722 := join (a:=293825) (n:=192) (m:=384) (z:=18788) (w:=46934) s165_166 s166_168
private theorem s168_169 : Sum (candidate 2) 294401 192 33346 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 2) 294593 192 35789 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 2) 294785 128 24503 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 2) 294593 320 60292 := join (a:=294593) (n:=192) (m:=128) (z:=35789) (w:=24503) s169_170 s170_171
private theorem s168_171 : Sum (candidate 2) 294401 512 93638 := join (a:=294401) (n:=192) (m:=320) (z:=33346) (w:=60292) s168_169 s169_171
private theorem s165_171 : Sum (candidate 2) 293825 1088 159360 := join (a:=293825) (n:=576) (m:=512) (z:=65722) (w:=93638) s165_168 s168_171
private theorem s160_171 : Sum (candidate 2) 292865 2048 232469 := join (a:=292865) (n:=960) (m:=1088) (z:=73109) (w:=159360) s160_165 s165_171
private theorem s149_171 : Sum (candidate 2) 290753 4160 421577 := join (a:=290753) (n:=2112) (m:=2048) (z:=189108) (w:=232469) s149_160 s160_171
private theorem s128_171 : Sum (candidate 2) 286721 8192 1475106 := join (a:=286721) (n:=4032) (m:=4160) (z:=1053529) (w:=421577) s128_149 s149_171
private theorem s85_171 : Sum (candidate 2) 278465 16448 4874469 := join (a:=278465) (n:=8256) (m:=8192) (z:=3399363) (w:=1475106) s85_128 s128_171
private theorem s0_171 : Sum (candidate 2) 262145 32768 8902141 := join (a:=262145) (n:=16320) (m:=16448) (z:=4027672) (w:=4874469) s0_85 s85_171
public theorem bound : Sum (candidate 2) 262145 32768 8902141 := s0_171
end ButheNumeric.Rect.RectHead2Part08
