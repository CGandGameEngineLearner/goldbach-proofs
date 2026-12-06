module
public import RectOps
namespace ButheNumeric.Rect.RectHead2Part09
private theorem s0_1 : Sum (candidate 2) 294913 192 36218 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 2) 295105 192 39600 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 2) 294913 384 75818 := join (a:=294913) (n:=192) (m:=192) (z:=36218) (w:=39600) s0_1 s1_2
private theorem s2_3 : Sum (candidate 2) 295297 192 41491 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 2) 295489 192 42139 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 2) 295681 192 41510 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 2) 295489 384 83649 := join (a:=295489) (n:=192) (m:=192) (z:=42139) (w:=41510) s3_4 s4_5
private theorem s2_5 : Sum (candidate 2) 295297 576 125140 := join (a:=295297) (n:=192) (m:=384) (z:=41491) (w:=83649) s2_3 s3_5
private theorem s0_5 : Sum (candidate 2) 294913 960 200958 := join (a:=294913) (n:=384) (m:=576) (z:=75818) (w:=125140) s0_2 s2_5
private theorem s5_6 : Sum (candidate 2) 295873 192 41981 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 2) 296065 192 35495 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 2) 295873 384 77476 := join (a:=295873) (n:=192) (m:=192) (z:=41981) (w:=35495) s5_6 s6_7
private theorem s7_8 : Sum (candidate 2) 296257 192 32945 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 2) 296449 192 27596 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 2) 296641 192 31485 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 2) 296449 384 59081 := join (a:=296449) (n:=192) (m:=192) (z:=27596) (w:=31485) s8_9 s9_10
private theorem s7_10 : Sum (candidate 2) 296257 576 92026 := join (a:=296257) (n:=192) (m:=384) (z:=32945) (w:=59081) s7_8 s8_10
private theorem s5_10 : Sum (candidate 2) 295873 960 169502 := join (a:=295873) (n:=384) (m:=576) (z:=77476) (w:=92026) s5_7 s7_10
private theorem s0_10 : Sum (candidate 2) 294913 1920 370460 := join (a:=294913) (n:=960) (m:=960) (z:=200958) (w:=169502) s0_5 s5_10
private theorem s10_11 : Sum (candidate 2) 296833 192 30522 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 2) 297025 192 29742 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 2) 296833 384 60264 := join (a:=296833) (n:=192) (m:=192) (z:=30522) (w:=29742) s10_11 s11_12
private theorem s12_13 : Sum (candidate 2) 297217 192 24014 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 2) 297409 192 22425 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 2) 297601 192 17158 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 2) 297409 384 39583 := join (a:=297409) (n:=192) (m:=192) (z:=22425) (w:=17158) s13_14 s14_15
private theorem s12_15 : Sum (candidate 2) 297217 576 63597 := join (a:=297217) (n:=192) (m:=384) (z:=24014) (w:=39583) s12_13 s13_15
private theorem s10_15 : Sum (candidate 2) 296833 960 123861 := join (a:=296833) (n:=384) (m:=576) (z:=60264) (w:=63597) s10_12 s12_15
private theorem s15_16 : Sum (candidate 2) 297793 192 19447 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 2) 297985 192 19998 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 2) 298177 192 18627 := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 2) 297985 384 38625 := join (a:=297985) (n:=192) (m:=192) (z:=19998) (w:=18627) s16_17 s17_18
private theorem s15_18 : Sum (candidate 2) 297793 576 58072 := join (a:=297793) (n:=192) (m:=384) (z:=19447) (w:=38625) s15_16 s16_18
private theorem s18_19 : Sum (candidate 2) 298369 192 20689 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 2) 298561 192 25617 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 2) 298753 192 27726 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 2) 298561 384 53343 := join (a:=298561) (n:=192) (m:=192) (z:=25617) (w:=27726) s19_20 s20_21
private theorem s18_21 : Sum (candidate 2) 298369 576 74032 := join (a:=298369) (n:=192) (m:=384) (z:=20689) (w:=53343) s18_19 s19_21
private theorem s15_21 : Sum (candidate 2) 297793 1152 132104 := join (a:=297793) (n:=576) (m:=576) (z:=58072) (w:=74032) s15_18 s18_21
private theorem s10_21 : Sum (candidate 2) 296833 2112 255965 := join (a:=296833) (n:=960) (m:=1152) (z:=123861) (w:=132104) s10_15 s15_21
private theorem s0_21 : Sum (candidate 2) 294913 4032 626425 := join (a:=294913) (n:=1920) (m:=2112) (z:=370460) (w:=255965) s0_10 s10_21
private theorem s21_22 : Sum (candidate 2) 298945 192 27176 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 2) 299137 192 25066 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 2) 298945 384 52242 := join (a:=298945) (n:=192) (m:=192) (z:=27176) (w:=25066) s21_22 s22_23
private theorem s23_24 : Sum (candidate 2) 299329 192 23173 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 2) 299521 192 24824 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 2) 299713 192 26989 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 2) 299521 384 51813 := join (a:=299521) (n:=192) (m:=192) (z:=24824) (w:=26989) s24_25 s25_26
private theorem s23_26 : Sum (candidate 2) 299329 576 74986 := join (a:=299329) (n:=192) (m:=384) (z:=23173) (w:=51813) s23_24 s24_26
private theorem s21_26 : Sum (candidate 2) 298945 960 127228 := join (a:=298945) (n:=384) (m:=576) (z:=52242) (w:=74986) s21_23 s23_26
private theorem s26_27 : Sum (candidate 2) 299905 192 34128 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 2) 300097 192 38121 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 2) 299905 384 72249 := join (a:=299905) (n:=192) (m:=192) (z:=34128) (w:=38121) s26_27 s27_28
private theorem s28_29 : Sum (candidate 2) 300289 192 31361 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 2) 300481 192 27859 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 2) 300673 192 31708 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 2) 300481 384 59567 := join (a:=300481) (n:=192) (m:=192) (z:=27859) (w:=31708) s29_30 s30_31
private theorem s28_31 : Sum (candidate 2) 300289 576 90928 := join (a:=300289) (n:=192) (m:=384) (z:=31361) (w:=59567) s28_29 s29_31
private theorem s26_31 : Sum (candidate 2) 299905 960 163177 := join (a:=299905) (n:=384) (m:=576) (z:=72249) (w:=90928) s26_28 s28_31
private theorem s21_31 : Sum (candidate 2) 298945 1920 290405 := join (a:=298945) (n:=960) (m:=960) (z:=127228) (w:=163177) s21_26 s26_31
private theorem s31_32 : Sum (candidate 2) 300865 192 33342 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 2) 301057 192 28274 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 2) 300865 384 61616 := join (a:=300865) (n:=192) (m:=192) (z:=33342) (w:=28274) s31_32 s32_33
private theorem s33_34 : Sum (candidate 2) 301249 192 27251 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 2) 301441 192 29075 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 2) 301633 192 28789 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 2) 301441 384 57864 := join (a:=301441) (n:=192) (m:=192) (z:=29075) (w:=28789) s34_35 s35_36
private theorem s33_36 : Sum (candidate 2) 301249 576 85115 := join (a:=301249) (n:=192) (m:=384) (z:=27251) (w:=57864) s33_34 s34_36
private theorem s31_36 : Sum (candidate 2) 300865 960 146731 := join (a:=300865) (n:=384) (m:=576) (z:=61616) (w:=85115) s31_33 s33_36
private theorem s36_37 : Sum (candidate 2) 301825 192 33861 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 2) 302017 192 41172 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 2) 302209 192 46302 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 2) 302017 384 87474 := join (a:=302017) (n:=192) (m:=192) (z:=41172) (w:=46302) s37_38 s38_39
private theorem s36_39 : Sum (candidate 2) 301825 576 121335 := join (a:=301825) (n:=192) (m:=384) (z:=33861) (w:=87474) s36_37 s37_39
private theorem s39_40 : Sum (candidate 2) 302401 192 43632 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 2) 302593 192 41876 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 2) 302785 192 38567 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 2) 302593 384 80443 := join (a:=302593) (n:=192) (m:=192) (z:=41876) (w:=38567) s40_41 s41_42
private theorem s39_42 : Sum (candidate 2) 302401 576 124075 := join (a:=302401) (n:=192) (m:=384) (z:=43632) (w:=80443) s39_40 s40_42
private theorem s36_42 : Sum (candidate 2) 301825 1152 245410 := join (a:=301825) (n:=576) (m:=576) (z:=121335) (w:=124075) s36_39 s39_42
private theorem s31_42 : Sum (candidate 2) 300865 2112 392141 := join (a:=300865) (n:=960) (m:=1152) (z:=146731) (w:=245410) s31_36 s36_42
private theorem s21_42 : Sum (candidate 2) 298945 4032 682546 := join (a:=298945) (n:=1920) (m:=2112) (z:=290405) (w:=392141) s21_31 s31_42
private theorem s0_42 : Sum (candidate 2) 294913 8064 1308971 := join (a:=294913) (n:=4032) (m:=4032) (z:=626425) (w:=682546) s0_21 s21_42
private theorem s42_43 : Sum (candidate 2) 302977 192 37687 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 2) 303169 192 41203 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 2) 302977 384 78890 := join (a:=302977) (n:=192) (m:=192) (z:=37687) (w:=41203) s42_43 s43_44
private theorem s44_45 : Sum (candidate 2) 303361 192 40793 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 2) 303553 192 35087 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 2) 303745 192 37025 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 2) 303553 384 72112 := join (a:=303553) (n:=192) (m:=192) (z:=35087) (w:=37025) s45_46 s46_47
private theorem s44_47 : Sum (candidate 2) 303361 576 112905 := join (a:=303361) (n:=192) (m:=384) (z:=40793) (w:=72112) s44_45 s45_47
private theorem s42_47 : Sum (candidate 2) 302977 960 191795 := join (a:=302977) (n:=384) (m:=576) (z:=78890) (w:=112905) s42_44 s44_47
private theorem s47_48 : Sum (candidate 2) 303937 192 33532 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 2) 304129 192 32329 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 2) 303937 384 65861 := join (a:=303937) (n:=192) (m:=192) (z:=33532) (w:=32329) s47_48 s48_49
private theorem s49_50 : Sum (candidate 2) 304321 192 32400 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 2) 304513 192 30549 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 2) 304705 192 29350 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 2) 304513 384 59899 := join (a:=304513) (n:=192) (m:=192) (z:=30549) (w:=29350) s50_51 s51_52
private theorem s49_52 : Sum (candidate 2) 304321 576 92299 := join (a:=304321) (n:=192) (m:=384) (z:=32400) (w:=59899) s49_50 s50_52
private theorem s47_52 : Sum (candidate 2) 303937 960 158160 := join (a:=303937) (n:=384) (m:=576) (z:=65861) (w:=92299) s47_49 s49_52
private theorem s42_52 : Sum (candidate 2) 302977 1920 349955 := join (a:=302977) (n:=960) (m:=960) (z:=191795) (w:=158160) s42_47 s47_52
private theorem s52_53 : Sum (candidate 2) 304897 192 21183 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 2) 305089 192 13122 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 2) 304897 384 34305 := join (a:=304897) (n:=192) (m:=192) (z:=21183) (w:=13122) s52_53 s53_54
private theorem s54_55 : Sum (candidate 2) 305281 192 9040 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 2) 305473 192 10942 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 2) 305665 192 10154 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 2) 305473 384 21096 := join (a:=305473) (n:=192) (m:=192) (z:=10942) (w:=10154) s55_56 s56_57
private theorem s54_57 : Sum (candidate 2) 305281 576 30136 := join (a:=305281) (n:=192) (m:=384) (z:=9040) (w:=21096) s54_55 s55_57
private theorem s52_57 : Sum (candidate 2) 304897 960 64441 := join (a:=304897) (n:=384) (m:=576) (z:=34305) (w:=30136) s52_54 s54_57
private theorem s57_58 : Sum (candidate 2) 305857 192 14782 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 2) 306049 192 18598 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 2) 306241 192 22376 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 2) 306049 384 40974 := join (a:=306049) (n:=192) (m:=192) (z:=18598) (w:=22376) s58_59 s59_60
private theorem s57_60 : Sum (candidate 2) 305857 576 55756 := join (a:=305857) (n:=192) (m:=384) (z:=14782) (w:=40974) s57_58 s58_60
private theorem s60_61 : Sum (candidate 2) 306433 192 27612 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 2) 306625 192 27280 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 2) 306817 192 25836 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 2) 306625 384 53116 := join (a:=306625) (n:=192) (m:=192) (z:=27280) (w:=25836) s61_62 s62_63
private theorem s60_63 : Sum (candidate 2) 306433 576 80728 := join (a:=306433) (n:=192) (m:=384) (z:=27612) (w:=53116) s60_61 s61_63
private theorem s57_63 : Sum (candidate 2) 305857 1152 136484 := join (a:=305857) (n:=576) (m:=576) (z:=55756) (w:=80728) s57_60 s60_63
private theorem s52_63 : Sum (candidate 2) 304897 2112 200925 := join (a:=304897) (n:=960) (m:=1152) (z:=64441) (w:=136484) s52_57 s57_63
private theorem s42_63 : Sum (candidate 2) 302977 4032 550880 := join (a:=302977) (n:=1920) (m:=2112) (z:=349955) (w:=200925) s42_52 s52_63
private theorem s63_64 : Sum (candidate 2) 307009 192 26158 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 2) 307201 192 33412 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 2) 307009 384 59570 := join (a:=307009) (n:=192) (m:=192) (z:=26158) (w:=33412) s63_64 s64_65
private theorem s65_66 : Sum (candidate 2) 307393 192 37099 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 2) 307585 192 41331 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 2) 307777 192 39985 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 2) 307585 384 81316 := join (a:=307585) (n:=192) (m:=192) (z:=41331) (w:=39985) s66_67 s67_68
private theorem s65_68 : Sum (candidate 2) 307393 576 118415 := join (a:=307393) (n:=192) (m:=384) (z:=37099) (w:=81316) s65_66 s66_68
private theorem s63_68 : Sum (candidate 2) 307009 960 177985 := join (a:=307009) (n:=384) (m:=576) (z:=59570) (w:=118415) s63_65 s65_68
private theorem s68_69 : Sum (candidate 2) 307969 192 38361 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 2) 308161 192 38654 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 2) 308353 192 36494 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 2) 308161 384 75148 := join (a:=308161) (n:=192) (m:=192) (z:=38654) (w:=36494) s69_70 s70_71
private theorem s68_71 : Sum (candidate 2) 307969 576 113509 := join (a:=307969) (n:=192) (m:=384) (z:=38361) (w:=75148) s68_69 s69_71
private theorem s71_72 : Sum (candidate 2) 308545 192 35695 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 2) 308737 192 32185 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 2) 308929 192 34754 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 2) 308737 384 66939 := join (a:=308737) (n:=192) (m:=192) (z:=32185) (w:=34754) s72_73 s73_74
private theorem s71_74 : Sum (candidate 2) 308545 576 102634 := join (a:=308545) (n:=192) (m:=384) (z:=35695) (w:=66939) s71_72 s72_74
private theorem s68_74 : Sum (candidate 2) 307969 1152 216143 := join (a:=307969) (n:=576) (m:=576) (z:=113509) (w:=102634) s68_71 s71_74
private theorem s63_74 : Sum (candidate 2) 307009 2112 394128 := join (a:=307009) (n:=960) (m:=1152) (z:=177985) (w:=216143) s63_68 s68_74
private theorem s74_75 : Sum (candidate 2) 309121 192 37186 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 2) 309313 192 38483 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 2) 309121 384 75669 := join (a:=309121) (n:=192) (m:=192) (z:=37186) (w:=38483) s74_75 s75_76
private theorem s76_77 : Sum (candidate 2) 309505 192 39132 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 2) 309697 192 37050 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 2) 309889 192 38032 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 2) 309697 384 75082 := join (a:=309697) (n:=192) (m:=192) (z:=37050) (w:=38032) s77_78 s78_79
private theorem s76_79 : Sum (candidate 2) 309505 576 114214 := join (a:=309505) (n:=192) (m:=384) (z:=39132) (w:=75082) s76_77 s77_79
private theorem s74_79 : Sum (candidate 2) 309121 960 189883 := join (a:=309121) (n:=384) (m:=576) (z:=75669) (w:=114214) s74_76 s76_79
private theorem s79_80 : Sum (candidate 2) 310081 192 38117 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 2) 310273 192 36167 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 2) 310465 192 31218 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 2) 310273 384 67385 := join (a:=310273) (n:=192) (m:=192) (z:=36167) (w:=31218) s80_81 s81_82
private theorem s79_82 : Sum (candidate 2) 310081 576 105502 := join (a:=310081) (n:=192) (m:=384) (z:=38117) (w:=67385) s79_80 s80_82
private theorem s82_83 : Sum (candidate 2) 310657 192 24360 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 2) 310849 192 17781 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 2) 311041 192 20928 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 2) 310849 384 38709 := join (a:=310849) (n:=192) (m:=192) (z:=17781) (w:=20928) s83_84 s84_85
private theorem s82_85 : Sum (candidate 2) 310657 576 63069 := join (a:=310657) (n:=192) (m:=384) (z:=24360) (w:=38709) s82_83 s83_85
private theorem s79_85 : Sum (candidate 2) 310081 1152 168571 := join (a:=310081) (n:=576) (m:=576) (z:=105502) (w:=63069) s79_82 s82_85
private theorem s74_85 : Sum (candidate 2) 309121 2112 358454 := join (a:=309121) (n:=960) (m:=1152) (z:=189883) (w:=168571) s74_79 s79_85
private theorem s63_85 : Sum (candidate 2) 307009 4224 752582 := join (a:=307009) (n:=2112) (m:=2112) (z:=394128) (w:=358454) s63_74 s74_85
private theorem s42_85 : Sum (candidate 2) 302977 8256 1303462 := join (a:=302977) (n:=4032) (m:=4224) (z:=550880) (w:=752582) s42_63 s63_85
private theorem s0_85 : Sum (candidate 2) 294913 16320 2612433 := join (a:=294913) (n:=8064) (m:=8256) (z:=1308971) (w:=1303462) s0_42 s42_85
private theorem s85_86 : Sum (candidate 2) 311233 192 24520 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 2) 311425 192 24059 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 2) 311233 384 48579 := join (a:=311233) (n:=192) (m:=192) (z:=24520) (w:=24059) s85_86 s86_87
private theorem s87_88 : Sum (candidate 2) 311617 192 28758 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 2) 311809 192 35637 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 2) 312001 192 34369 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 2) 311809 384 70006 := join (a:=311809) (n:=192) (m:=192) (z:=35637) (w:=34369) s88_89 s89_90
private theorem s87_90 : Sum (candidate 2) 311617 576 98764 := join (a:=311617) (n:=192) (m:=384) (z:=28758) (w:=70006) s87_88 s88_90
private theorem s85_90 : Sum (candidate 2) 311233 960 147343 := join (a:=311233) (n:=384) (m:=576) (z:=48579) (w:=98764) s85_87 s87_90
private theorem s90_91 : Sum (candidate 2) 312193 192 34164 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 2) 312385 192 32977 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 2) 312193 384 67141 := join (a:=312193) (n:=192) (m:=192) (z:=34164) (w:=32977) s90_91 s91_92
private theorem s92_93 : Sum (candidate 2) 312577 192 28190 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 2) 312769 192 29922 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 2) 312961 192 29869 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 2) 312769 384 59791 := join (a:=312769) (n:=192) (m:=192) (z:=29922) (w:=29869) s93_94 s94_95
private theorem s92_95 : Sum (candidate 2) 312577 576 87981 := join (a:=312577) (n:=192) (m:=384) (z:=28190) (w:=59791) s92_93 s93_95
private theorem s90_95 : Sum (candidate 2) 312193 960 155122 := join (a:=312193) (n:=384) (m:=576) (z:=67141) (w:=87981) s90_92 s92_95
private theorem s85_95 : Sum (candidate 2) 311233 1920 302465 := join (a:=311233) (n:=960) (m:=960) (z:=147343) (w:=155122) s85_90 s90_95
private theorem s95_96 : Sum (candidate 2) 313153 192 30426 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 2) 313345 192 33079 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 2) 313153 384 63505 := join (a:=313153) (n:=192) (m:=192) (z:=30426) (w:=33079) s95_96 s96_97
private theorem s97_98 : Sum (candidate 2) 313537 192 37763 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 2) 313729 192 33110 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 2) 313921 192 32727 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 2) 313729 384 65837 := join (a:=313729) (n:=192) (m:=192) (z:=33110) (w:=32727) s98_99 s99_100
private theorem s97_100 : Sum (candidate 2) 313537 576 103600 := join (a:=313537) (n:=192) (m:=384) (z:=37763) (w:=65837) s97_98 s98_100
private theorem s95_100 : Sum (candidate 2) 313153 960 167105 := join (a:=313153) (n:=384) (m:=576) (z:=63505) (w:=103600) s95_97 s97_100
private theorem s100_101 : Sum (candidate 2) 314113 192 31711 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 2) 314305 192 24747 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 2) 314497 192 28974 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 2) 314305 384 53721 := join (a:=314305) (n:=192) (m:=192) (z:=24747) (w:=28974) s101_102 s102_103
private theorem s100_103 : Sum (candidate 2) 314113 576 85432 := join (a:=314113) (n:=192) (m:=384) (z:=31711) (w:=53721) s100_101 s101_103
private theorem s103_104 : Sum (candidate 2) 314689 192 27517 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 2) 314881 192 20766 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 2) 315073 192 15995 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 2) 314881 384 36761 := join (a:=314881) (n:=192) (m:=192) (z:=20766) (w:=15995) s104_105 s105_106
private theorem s103_106 : Sum (candidate 2) 314689 576 64278 := join (a:=314689) (n:=192) (m:=384) (z:=27517) (w:=36761) s103_104 s104_106
private theorem s100_106 : Sum (candidate 2) 314113 1152 149710 := join (a:=314113) (n:=576) (m:=576) (z:=85432) (w:=64278) s100_103 s103_106
private theorem s95_106 : Sum (candidate 2) 313153 2112 316815 := join (a:=313153) (n:=960) (m:=1152) (z:=167105) (w:=149710) s95_100 s100_106
private theorem s85_106 : Sum (candidate 2) 311233 4032 619280 := join (a:=311233) (n:=1920) (m:=2112) (z:=302465) (w:=316815) s85_95 s95_106
private theorem s106_107 : Sum (candidate 2) 315265 192 15099 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 2) 315457 192 13413 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 2) 315265 384 28512 := join (a:=315265) (n:=192) (m:=192) (z:=15099) (w:=13413) s106_107 s107_108
private theorem s108_109 : Sum (candidate 2) 315649 192 14546 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 2) 315841 192 19498 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 2) 316033 192 17077 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 2) 315841 384 36575 := join (a:=315841) (n:=192) (m:=192) (z:=19498) (w:=17077) s109_110 s110_111
private theorem s108_111 : Sum (candidate 2) 315649 576 51121 := join (a:=315649) (n:=192) (m:=384) (z:=14546) (w:=36575) s108_109 s109_111
private theorem s106_111 : Sum (candidate 2) 315265 960 79633 := join (a:=315265) (n:=384) (m:=576) (z:=28512) (w:=51121) s106_108 s108_111
private theorem s111_112 : Sum (candidate 2) 316225 192 15050 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 2) 316417 192 13023 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 2) 316609 192 13166 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 2) 316417 384 26189 := join (a:=316417) (n:=192) (m:=192) (z:=13023) (w:=13166) s112_113 s113_114
private theorem s111_114 : Sum (candidate 2) 316225 576 41239 := join (a:=316225) (n:=192) (m:=384) (z:=15050) (w:=26189) s111_112 s112_114
private theorem s114_115 : Sum (candidate 2) 316801 192 7145 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 2) 316993 192 2637 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 2) 317185 192 (-4261) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 2) 316993 384 (-1624) := join (a:=316993) (n:=192) (m:=192) (z:=2637) (w:=(-4261)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 2) 316801 576 5521 := join (a:=316801) (n:=192) (m:=384) (z:=7145) (w:=(-1624)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 2) 316225 1152 46760 := join (a:=316225) (n:=576) (m:=576) (z:=41239) (w:=5521) s111_114 s114_117
private theorem s106_117 : Sum (candidate 2) 315265 2112 126393 := join (a:=315265) (n:=960) (m:=1152) (z:=79633) (w:=46760) s106_111 s111_117
private theorem s117_118 : Sum (candidate 2) 317377 192 (-4565) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 2) 317569 192 (-2674) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 2) 317377 384 (-7239) := join (a:=317377) (n:=192) (m:=192) (z:=(-4565)) (w:=(-2674)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 2) 317761 192 (-1508) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 2) 317953 192 2390 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 2) 318145 192 3277 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 2) 317953 384 5667 := join (a:=317953) (n:=192) (m:=192) (z:=2390) (w:=3277) s120_121 s121_122
private theorem s119_122 : Sum (candidate 2) 317761 576 4159 := join (a:=317761) (n:=192) (m:=384) (z:=(-1508)) (w:=5667) s119_120 s120_122
private theorem s117_122 : Sum (candidate 2) 317377 960 (-3080) := join (a:=317377) (n:=384) (m:=576) (z:=(-7239)) (w:=4159) s117_119 s119_122
private theorem s122_123 : Sum (candidate 2) 318337 192 5914 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 2) 318529 192 8865 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 2) 318721 192 2603 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 2) 318529 384 11468 := join (a:=318529) (n:=192) (m:=192) (z:=8865) (w:=2603) s123_124 s124_125
private theorem s122_125 : Sum (candidate 2) 318337 576 17382 := join (a:=318337) (n:=192) (m:=384) (z:=5914) (w:=11468) s122_123 s123_125
private theorem s125_126 : Sum (candidate 2) 318913 192 (-3842) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 2) 319105 192 (-5551) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 2) 319297 192 (-1518) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 2) 319105 384 (-7069) := join (a:=319105) (n:=192) (m:=192) (z:=(-5551)) (w:=(-1518)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 2) 318913 576 (-10911) := join (a:=318913) (n:=192) (m:=384) (z:=(-3842)) (w:=(-7069)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 2) 318337 1152 6471 := join (a:=318337) (n:=576) (m:=576) (z:=17382) (w:=(-10911)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 2) 317377 2112 3391 := join (a:=317377) (n:=960) (m:=1152) (z:=(-3080)) (w:=6471) s117_122 s122_128
private theorem s106_128 : Sum (candidate 2) 315265 4224 129784 := join (a:=315265) (n:=2112) (m:=2112) (z:=126393) (w:=3391) s106_117 s117_128
private theorem s85_128 : Sum (candidate 2) 311233 8256 749064 := join (a:=311233) (n:=4032) (m:=4224) (z:=619280) (w:=129784) s85_106 s106_128
private theorem s128_129 : Sum (candidate 2) 319489 192 1783 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 2) 319681 192 1584 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 2) 319489 384 3367 := join (a:=319489) (n:=192) (m:=192) (z:=1783) (w:=1584) s128_129 s129_130
private theorem s130_131 : Sum (candidate 2) 319873 192 (-2142) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 2) 320065 192 (-6530) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 2) 320257 192 (-11852) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 2) 320065 384 (-18382) := join (a:=320065) (n:=192) (m:=192) (z:=(-6530)) (w:=(-11852)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 2) 319873 576 (-20524) := join (a:=319873) (n:=192) (m:=384) (z:=(-2142)) (w:=(-18382)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 2) 319489 960 (-17157) := join (a:=319489) (n:=384) (m:=576) (z:=3367) (w:=(-20524)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 2) 320449 192 (-10482) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 2) 320641 192 (-9210) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 2) 320449 384 (-19692) := join (a:=320449) (n:=192) (m:=192) (z:=(-10482)) (w:=(-9210)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 2) 320833 192 (-8387) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 2) 321025 192 (-12675) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 2) 321217 192 (-16383) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 2) 321025 384 (-29058) := join (a:=321025) (n:=192) (m:=192) (z:=(-12675)) (w:=(-16383)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 2) 320833 576 (-37445) := join (a:=320833) (n:=192) (m:=384) (z:=(-8387)) (w:=(-29058)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 2) 320449 960 (-57137) := join (a:=320449) (n:=384) (m:=576) (z:=(-19692)) (w:=(-37445)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 2) 319489 1920 (-74294) := join (a:=319489) (n:=960) (m:=960) (z:=(-17157)) (w:=(-57137)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 2) 321409 192 (-10551) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 2) 321601 192 (-15516) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 2) 321409 384 (-26067) := join (a:=321409) (n:=192) (m:=192) (z:=(-10551)) (w:=(-15516)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 2) 321793 192 (-18305) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 2) 321985 192 (-12034) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 2) 322177 192 (-16980) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 2) 321985 384 (-29014) := join (a:=321985) (n:=192) (m:=192) (z:=(-12034)) (w:=(-16980)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 2) 321793 576 (-47319) := join (a:=321793) (n:=192) (m:=384) (z:=(-18305)) (w:=(-29014)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 2) 321409 960 (-73386) := join (a:=321409) (n:=384) (m:=576) (z:=(-26067)) (w:=(-47319)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 2) 322369 192 (-18950) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 2) 322561 192 (-22023) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 2) 322753 192 (-22413) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 2) 322561 384 (-44436) := join (a:=322561) (n:=192) (m:=192) (z:=(-22023)) (w:=(-22413)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 2) 322369 576 (-63386) := join (a:=322369) (n:=192) (m:=384) (z:=(-18950)) (w:=(-44436)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 2) 322945 192 (-20655) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 2) 323137 192 (-25284) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 2) 323329 192 (-23790) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 2) 323137 384 (-49074) := join (a:=323137) (n:=192) (m:=192) (z:=(-25284)) (w:=(-23790)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 2) 322945 576 (-69729) := join (a:=322945) (n:=192) (m:=384) (z:=(-20655)) (w:=(-49074)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 2) 322369 1152 (-133115) := join (a:=322369) (n:=576) (m:=576) (z:=(-63386)) (w:=(-69729)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 2) 321409 2112 (-206501) := join (a:=321409) (n:=960) (m:=1152) (z:=(-73386)) (w:=(-133115)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 2) 319489 4032 (-280795) := join (a:=319489) (n:=1920) (m:=2112) (z:=(-74294)) (w:=(-206501)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 2) 323521 192 (-22996) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 2) 323713 192 (-24702) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 2) 323521 384 (-47698) := join (a:=323521) (n:=192) (m:=192) (z:=(-22996)) (w:=(-24702)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 2) 323905 192 (-23290) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 2) 324097 192 (-25766) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 2) 324289 192 (-29097) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 2) 324097 384 (-54863) := join (a:=324097) (n:=192) (m:=192) (z:=(-25766)) (w:=(-29097)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 2) 323905 576 (-78153) := join (a:=323905) (n:=192) (m:=384) (z:=(-23290)) (w:=(-54863)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 2) 323521 960 (-125851) := join (a:=323521) (n:=384) (m:=576) (z:=(-47698)) (w:=(-78153)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 2) 324481 192 (-30418) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 2) 324673 192 (-31240) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 2) 324865 192 (-34192) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 2) 324673 384 (-65432) := join (a:=324673) (n:=192) (m:=192) (z:=(-31240)) (w:=(-34192)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 2) 324481 576 (-95850) := join (a:=324481) (n:=192) (m:=384) (z:=(-30418)) (w:=(-65432)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 2) 325057 192 (-33362) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 2) 325249 192 (-38250) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 2) 325441 192 (-36189) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 2) 325249 384 (-74439) := join (a:=325249) (n:=192) (m:=192) (z:=(-38250)) (w:=(-36189)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 2) 325057 576 (-107801) := join (a:=325057) (n:=192) (m:=384) (z:=(-33362)) (w:=(-74439)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 2) 324481 1152 (-203651) := join (a:=324481) (n:=576) (m:=576) (z:=(-95850)) (w:=(-107801)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 2) 323521 2112 (-329502) := join (a:=323521) (n:=960) (m:=1152) (z:=(-125851)) (w:=(-203651)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 2) 325633 192 (-29713) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 2) 325825 192 (-29491) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 2) 325633 384 (-59204) := join (a:=325633) (n:=192) (m:=192) (z:=(-29713)) (w:=(-29491)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 2) 326017 192 (-32898) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 2) 326209 192 (-34950) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 2) 326401 192 (-39996) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 2) 326209 384 (-74946) := join (a:=326209) (n:=192) (m:=192) (z:=(-34950)) (w:=(-39996)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 2) 326017 576 (-107844) := join (a:=326017) (n:=192) (m:=384) (z:=(-32898)) (w:=(-74946)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 2) 325633 960 (-167048) := join (a:=325633) (n:=384) (m:=576) (z:=(-59204)) (w:=(-107844)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 2) 326593 192 (-41101) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 2) 326785 192 (-44206) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 2) 326977 192 (-46779) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 2) 326785 384 (-90985) := join (a:=326785) (n:=192) (m:=192) (z:=(-44206)) (w:=(-46779)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 2) 326593 576 (-132086) := join (a:=326593) (n:=192) (m:=384) (z:=(-41101)) (w:=(-90985)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 2) 327169 192 (-46061) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 2) 327361 192 (-49171) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 2) 327553 128 (-34418) := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 2) 327361 320 (-83589) := join (a:=327361) (n:=192) (m:=128) (z:=(-49171)) (w:=(-34418)) s169_170 s170_171
private theorem s168_171 : Sum (candidate 2) 327169 512 (-129650) := join (a:=327169) (n:=192) (m:=320) (z:=(-46061)) (w:=(-83589)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 2) 326593 1088 (-261736) := join (a:=326593) (n:=576) (m:=512) (z:=(-132086)) (w:=(-129650)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 2) 325633 2048 (-428784) := join (a:=325633) (n:=960) (m:=1088) (z:=(-167048)) (w:=(-261736)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 2) 323521 4160 (-758286) := join (a:=323521) (n:=2112) (m:=2048) (z:=(-329502)) (w:=(-428784)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 2) 319489 8192 (-1039081) := join (a:=319489) (n:=4032) (m:=4160) (z:=(-280795)) (w:=(-758286)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 2) 311233 16448 (-290017) := join (a:=311233) (n:=8256) (m:=8192) (z:=749064) (w:=(-1039081)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 2) 294913 32768 2322416 := join (a:=294913) (n:=16320) (m:=16448) (z:=2612433) (w:=(-290017)) s0_85 s85_171
public theorem bound : Sum (candidate 2) 294913 32768 2322416 := s0_171
end ButheNumeric.Rect.RectHead2Part09
