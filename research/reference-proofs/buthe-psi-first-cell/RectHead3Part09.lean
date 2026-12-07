module
public import RectOps
namespace ButheNumeric.Rect.RectHead3Part09
private theorem s0_1 : Sum (candidate 3) 294913 192 9800 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 3) 295105 192 14354 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 3) 294913 384 24154 := join (a:=294913) (n:=192) (m:=192) (z:=9800) (w:=14354) s0_1 s1_2
private theorem s2_3 : Sum (candidate 3) 295297 192 14747 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 3) 295489 192 10183 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 3) 295681 192 12673 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 3) 295489 384 22856 := join (a:=295489) (n:=192) (m:=192) (z:=10183) (w:=12673) s3_4 s4_5
private theorem s2_5 : Sum (candidate 3) 295297 576 37603 := join (a:=295297) (n:=192) (m:=384) (z:=14747) (w:=22856) s2_3 s3_5
private theorem s0_5 : Sum (candidate 3) 294913 960 61757 := join (a:=294913) (n:=384) (m:=576) (z:=24154) (w:=37603) s0_2 s2_5
private theorem s5_6 : Sum (candidate 3) 295873 192 12496 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 3) 296065 192 12230 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 3) 295873 384 24726 := join (a:=295873) (n:=192) (m:=192) (z:=12496) (w:=12230) s5_6 s6_7
private theorem s7_8 : Sum (candidate 3) 296257 192 8047 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 3) 296449 192 5123 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 3) 296641 192 8724 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 3) 296449 384 13847 := join (a:=296449) (n:=192) (m:=192) (z:=5123) (w:=8724) s8_9 s9_10
private theorem s7_10 : Sum (candidate 3) 296257 576 21894 := join (a:=296257) (n:=192) (m:=384) (z:=8047) (w:=13847) s7_8 s8_10
private theorem s5_10 : Sum (candidate 3) 295873 960 46620 := join (a:=295873) (n:=384) (m:=576) (z:=24726) (w:=21894) s5_7 s7_10
private theorem s0_10 : Sum (candidate 3) 294913 1920 108377 := join (a:=294913) (n:=960) (m:=960) (z:=61757) (w:=46620) s0_5 s5_10
private theorem s10_11 : Sum (candidate 3) 296833 192 10527 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 3) 297025 192 8207 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 3) 296833 384 18734 := join (a:=296833) (n:=192) (m:=192) (z:=10527) (w:=8207) s10_11 s11_12
private theorem s12_13 : Sum (candidate 3) 297217 192 6320 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 3) 297409 192 9127 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 3) 297601 192 9271 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 3) 297409 384 18398 := join (a:=297409) (n:=192) (m:=192) (z:=9127) (w:=9271) s13_14 s14_15
private theorem s12_15 : Sum (candidate 3) 297217 576 24718 := join (a:=297217) (n:=192) (m:=384) (z:=6320) (w:=18398) s12_13 s13_15
private theorem s10_15 : Sum (candidate 3) 296833 960 43452 := join (a:=296833) (n:=384) (m:=576) (z:=18734) (w:=24718) s10_12 s12_15
private theorem s15_16 : Sum (candidate 3) 297793 192 1434 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 3) 297985 192 (-2634) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 3) 298177 192 (-1538) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 3) 297985 384 (-4172) := join (a:=297985) (n:=192) (m:=192) (z:=(-2634)) (w:=(-1538)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 3) 297793 576 (-2738) := join (a:=297793) (n:=192) (m:=384) (z:=1434) (w:=(-4172)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 3) 298369 192 (-3108) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 3) 298561 192 (-5562) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 3) 298753 192 (-6871) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 3) 298561 384 (-12433) := join (a:=298561) (n:=192) (m:=192) (z:=(-5562)) (w:=(-6871)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 3) 298369 576 (-15541) := join (a:=298369) (n:=192) (m:=384) (z:=(-3108)) (w:=(-12433)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 3) 297793 1152 (-18279) := join (a:=297793) (n:=576) (m:=576) (z:=(-2738)) (w:=(-15541)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 3) 296833 2112 25173 := join (a:=296833) (n:=960) (m:=1152) (z:=43452) (w:=(-18279)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 3) 294913 4032 133550 := join (a:=294913) (n:=1920) (m:=2112) (z:=108377) (w:=25173) s0_10 s10_21
private theorem s21_22 : Sum (candidate 3) 298945 192 (-187) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 3) 299137 192 3864 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 3) 298945 384 3677 := join (a:=298945) (n:=192) (m:=192) (z:=(-187)) (w:=3864) s21_22 s22_23
private theorem s23_24 : Sum (candidate 3) 299329 192 2803 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 3) 299521 192 5463 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 3) 299713 192 9434 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 3) 299521 384 14897 := join (a:=299521) (n:=192) (m:=192) (z:=5463) (w:=9434) s24_25 s25_26
private theorem s23_26 : Sum (candidate 3) 299329 576 17700 := join (a:=299329) (n:=192) (m:=384) (z:=2803) (w:=14897) s23_24 s24_26
private theorem s21_26 : Sum (candidate 3) 298945 960 21377 := join (a:=298945) (n:=384) (m:=576) (z:=3677) (w:=17700) s21_23 s23_26
private theorem s26_27 : Sum (candidate 3) 299905 192 13823 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 3) 300097 192 20057 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 3) 299905 384 33880 := join (a:=299905) (n:=192) (m:=192) (z:=13823) (w:=20057) s26_27 s27_28
private theorem s28_29 : Sum (candidate 3) 300289 192 17363 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 3) 300481 192 20601 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 3) 300673 192 27019 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 3) 300481 384 47620 := join (a:=300481) (n:=192) (m:=192) (z:=20601) (w:=27019) s29_30 s30_31
private theorem s28_31 : Sum (candidate 3) 300289 576 64983 := join (a:=300289) (n:=192) (m:=384) (z:=17363) (w:=47620) s28_29 s29_31
private theorem s26_31 : Sum (candidate 3) 299905 960 98863 := join (a:=299905) (n:=384) (m:=576) (z:=33880) (w:=64983) s26_28 s28_31
private theorem s21_31 : Sum (candidate 3) 298945 1920 120240 := join (a:=298945) (n:=960) (m:=960) (z:=21377) (w:=98863) s21_26 s26_31
private theorem s31_32 : Sum (candidate 3) 300865 192 28159 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 3) 301057 192 26569 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 3) 300865 384 54728 := join (a:=300865) (n:=192) (m:=192) (z:=28159) (w:=26569) s31_32 s32_33
private theorem s33_34 : Sum (candidate 3) 301249 192 27804 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 3) 301441 192 30259 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 3) 301633 192 31059 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 3) 301441 384 61318 := join (a:=301441) (n:=192) (m:=192) (z:=30259) (w:=31059) s34_35 s35_36
private theorem s33_36 : Sum (candidate 3) 301249 576 89122 := join (a:=301249) (n:=192) (m:=384) (z:=27804) (w:=61318) s33_34 s34_36
private theorem s31_36 : Sum (candidate 3) 300865 960 143850 := join (a:=300865) (n:=384) (m:=576) (z:=54728) (w:=89122) s31_33 s33_36
private theorem s36_37 : Sum (candidate 3) 301825 192 34253 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 3) 302017 192 36424 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 3) 302209 192 38583 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 3) 302017 384 75007 := join (a:=302017) (n:=192) (m:=192) (z:=36424) (w:=38583) s37_38 s38_39
private theorem s36_39 : Sum (candidate 3) 301825 576 109260 := join (a:=301825) (n:=192) (m:=384) (z:=34253) (w:=75007) s36_37 s37_39
private theorem s39_40 : Sum (candidate 3) 302401 192 39463 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 3) 302593 192 39103 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 3) 302785 192 36407 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 3) 302593 384 75510 := join (a:=302593) (n:=192) (m:=192) (z:=39103) (w:=36407) s40_41 s41_42
private theorem s39_42 : Sum (candidate 3) 302401 576 114973 := join (a:=302401) (n:=192) (m:=384) (z:=39463) (w:=75510) s39_40 s40_42
private theorem s36_42 : Sum (candidate 3) 301825 1152 224233 := join (a:=301825) (n:=576) (m:=576) (z:=109260) (w:=114973) s36_39 s39_42
private theorem s31_42 : Sum (candidate 3) 300865 2112 368083 := join (a:=300865) (n:=960) (m:=1152) (z:=143850) (w:=224233) s31_36 s36_42
private theorem s21_42 : Sum (candidate 3) 298945 4032 488323 := join (a:=298945) (n:=1920) (m:=2112) (z:=120240) (w:=368083) s21_31 s31_42
private theorem s0_42 : Sum (candidate 3) 294913 8064 621873 := join (a:=294913) (n:=4032) (m:=4032) (z:=133550) (w:=488323) s0_21 s21_42
private theorem s42_43 : Sum (candidate 3) 302977 192 40381 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 3) 303169 192 44325 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 3) 302977 384 84706 := join (a:=302977) (n:=192) (m:=192) (z:=40381) (w:=44325) s42_43 s43_44
private theorem s44_45 : Sum (candidate 3) 303361 192 38283 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 3) 303553 192 33417 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 3) 303745 192 27992 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 3) 303553 384 61409 := join (a:=303553) (n:=192) (m:=192) (z:=33417) (w:=27992) s45_46 s46_47
private theorem s44_47 : Sum (candidate 3) 303361 576 99692 := join (a:=303361) (n:=192) (m:=384) (z:=38283) (w:=61409) s44_45 s45_47
private theorem s42_47 : Sum (candidate 3) 302977 960 184398 := join (a:=302977) (n:=384) (m:=576) (z:=84706) (w:=99692) s42_44 s44_47
private theorem s47_48 : Sum (candidate 3) 303937 192 25710 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 3) 304129 192 27705 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 3) 303937 384 53415 := join (a:=303937) (n:=192) (m:=192) (z:=25710) (w:=27705) s47_48 s48_49
private theorem s49_50 : Sum (candidate 3) 304321 192 28550 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 3) 304513 192 29919 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 3) 304705 192 34526 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 3) 304513 384 64445 := join (a:=304513) (n:=192) (m:=192) (z:=29919) (w:=34526) s50_51 s51_52
private theorem s49_52 : Sum (candidate 3) 304321 576 92995 := join (a:=304321) (n:=192) (m:=384) (z:=28550) (w:=64445) s49_50 s50_52
private theorem s47_52 : Sum (candidate 3) 303937 960 146410 := join (a:=303937) (n:=384) (m:=576) (z:=53415) (w:=92995) s47_49 s49_52
private theorem s42_52 : Sum (candidate 3) 302977 1920 330808 := join (a:=302977) (n:=960) (m:=960) (z:=184398) (w:=146410) s42_47 s47_52
private theorem s52_53 : Sum (candidate 3) 304897 192 39991 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 3) 305089 192 41561 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 3) 304897 384 81552 := join (a:=304897) (n:=192) (m:=192) (z:=39991) (w:=41561) s52_53 s53_54
private theorem s54_55 : Sum (candidate 3) 305281 192 47205 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 3) 305473 192 53492 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 3) 305665 192 51081 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 3) 305473 384 104573 := join (a:=305473) (n:=192) (m:=192) (z:=53492) (w:=51081) s55_56 s56_57
private theorem s54_57 : Sum (candidate 3) 305281 576 151778 := join (a:=305281) (n:=192) (m:=384) (z:=47205) (w:=104573) s54_55 s55_57
private theorem s52_57 : Sum (candidate 3) 304897 960 233330 := join (a:=304897) (n:=384) (m:=576) (z:=81552) (w:=151778) s52_54 s54_57
private theorem s57_58 : Sum (candidate 3) 305857 192 52923 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 3) 306049 192 53671 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 3) 306241 192 54824 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 3) 306049 384 108495 := join (a:=306049) (n:=192) (m:=192) (z:=53671) (w:=54824) s58_59 s59_60
private theorem s57_60 : Sum (candidate 3) 305857 576 161418 := join (a:=305857) (n:=192) (m:=384) (z:=52923) (w:=108495) s57_58 s58_60
private theorem s60_61 : Sum (candidate 3) 306433 192 56438 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 3) 306625 192 52813 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 3) 306817 192 52345 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 3) 306625 384 105158 := join (a:=306625) (n:=192) (m:=192) (z:=52813) (w:=52345) s61_62 s62_63
private theorem s60_63 : Sum (candidate 3) 306433 576 161596 := join (a:=306433) (n:=192) (m:=384) (z:=56438) (w:=105158) s60_61 s61_63
private theorem s57_63 : Sum (candidate 3) 305857 1152 323014 := join (a:=305857) (n:=576) (m:=576) (z:=161418) (w:=161596) s57_60 s60_63
private theorem s52_63 : Sum (candidate 3) 304897 2112 556344 := join (a:=304897) (n:=960) (m:=1152) (z:=233330) (w:=323014) s52_57 s57_63
private theorem s42_63 : Sum (candidate 3) 302977 4032 887152 := join (a:=302977) (n:=1920) (m:=2112) (z:=330808) (w:=556344) s42_52 s52_63
private theorem s63_64 : Sum (candidate 3) 307009 192 53717 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 3) 307201 192 53392 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 3) 307009 384 107109 := join (a:=307009) (n:=192) (m:=192) (z:=53717) (w:=53392) s63_64 s64_65
private theorem s65_66 : Sum (candidate 3) 307393 192 50686 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 3) 307585 192 46500 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 3) 307777 192 44551 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 3) 307585 384 91051 := join (a:=307585) (n:=192) (m:=192) (z:=46500) (w:=44551) s66_67 s67_68
private theorem s65_68 : Sum (candidate 3) 307393 576 141737 := join (a:=307393) (n:=192) (m:=384) (z:=50686) (w:=91051) s65_66 s66_68
private theorem s63_68 : Sum (candidate 3) 307009 960 248846 := join (a:=307009) (n:=384) (m:=576) (z:=107109) (w:=141737) s63_65 s65_68
private theorem s68_69 : Sum (candidate 3) 307969 192 47582 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 3) 308161 192 51115 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 3) 308353 192 54073 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 3) 308161 384 105188 := join (a:=308161) (n:=192) (m:=192) (z:=51115) (w:=54073) s69_70 s70_71
private theorem s68_71 : Sum (candidate 3) 307969 576 152770 := join (a:=307969) (n:=192) (m:=384) (z:=47582) (w:=105188) s68_69 s69_71
private theorem s71_72 : Sum (candidate 3) 308545 192 57886 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 3) 308737 192 62476 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 3) 308929 192 66193 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 3) 308737 384 128669 := join (a:=308737) (n:=192) (m:=192) (z:=62476) (w:=66193) s72_73 s73_74
private theorem s71_74 : Sum (candidate 3) 308545 576 186555 := join (a:=308545) (n:=192) (m:=384) (z:=57886) (w:=128669) s71_72 s72_74
private theorem s68_74 : Sum (candidate 3) 307969 1152 339325 := join (a:=307969) (n:=576) (m:=576) (z:=152770) (w:=186555) s68_71 s71_74
private theorem s63_74 : Sum (candidate 3) 307009 2112 588171 := join (a:=307009) (n:=960) (m:=1152) (z:=248846) (w:=339325) s63_68 s68_74
private theorem s74_75 : Sum (candidate 3) 309121 192 67423 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 3) 309313 192 69378 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 3) 309121 384 136801 := join (a:=309121) (n:=192) (m:=192) (z:=67423) (w:=69378) s74_75 s75_76
private theorem s76_77 : Sum (candidate 3) 309505 192 65470 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 3) 309697 192 62423 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 3) 309889 192 64519 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 3) 309697 384 126942 := join (a:=309697) (n:=192) (m:=192) (z:=62423) (w:=64519) s77_78 s78_79
private theorem s76_79 : Sum (candidate 3) 309505 576 192412 := join (a:=309505) (n:=192) (m:=384) (z:=65470) (w:=126942) s76_77 s77_79
private theorem s74_79 : Sum (candidate 3) 309121 960 329213 := join (a:=309121) (n:=384) (m:=576) (z:=136801) (w:=192412) s74_76 s76_79
private theorem s79_80 : Sum (candidate 3) 310081 192 73221 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 3) 310273 192 71545 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 3) 310465 192 67139 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 3) 310273 384 138684 := join (a:=310273) (n:=192) (m:=192) (z:=71545) (w:=67139) s80_81 s81_82
private theorem s79_82 : Sum (candidate 3) 310081 576 211905 := join (a:=310081) (n:=192) (m:=384) (z:=73221) (w:=138684) s79_80 s80_82
private theorem s82_83 : Sum (candidate 3) 310657 192 63363 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 3) 310849 192 63361 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 3) 311041 192 65260 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 3) 310849 384 128621 := join (a:=310849) (n:=192) (m:=192) (z:=63361) (w:=65260) s83_84 s84_85
private theorem s82_85 : Sum (candidate 3) 310657 576 191984 := join (a:=310657) (n:=192) (m:=384) (z:=63363) (w:=128621) s82_83 s83_85
private theorem s79_85 : Sum (candidate 3) 310081 1152 403889 := join (a:=310081) (n:=576) (m:=576) (z:=211905) (w:=191984) s79_82 s82_85
private theorem s74_85 : Sum (candidate 3) 309121 2112 733102 := join (a:=309121) (n:=960) (m:=1152) (z:=329213) (w:=403889) s74_79 s79_85
private theorem s63_85 : Sum (candidate 3) 307009 4224 1321273 := join (a:=307009) (n:=2112) (m:=2112) (z:=588171) (w:=733102) s63_74 s74_85
private theorem s42_85 : Sum (candidate 3) 302977 8256 2208425 := join (a:=302977) (n:=4032) (m:=4224) (z:=887152) (w:=1321273) s42_63 s63_85
private theorem s0_85 : Sum (candidate 3) 294913 16320 2830298 := join (a:=294913) (n:=8064) (m:=8256) (z:=621873) (w:=2208425) s0_42 s42_85
private theorem s85_86 : Sum (candidate 3) 311233 192 65680 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 3) 311425 192 69318 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 3) 311233 384 134998 := join (a:=311233) (n:=192) (m:=192) (z:=65680) (w:=69318) s85_86 s86_87
private theorem s87_88 : Sum (candidate 3) 311617 192 70568 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 3) 311809 192 74612 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 3) 312001 192 74186 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 3) 311809 384 148798 := join (a:=311809) (n:=192) (m:=192) (z:=74612) (w:=74186) s88_89 s89_90
private theorem s87_90 : Sum (candidate 3) 311617 576 219366 := join (a:=311617) (n:=192) (m:=384) (z:=70568) (w:=148798) s87_88 s88_90
private theorem s85_90 : Sum (candidate 3) 311233 960 354364 := join (a:=311233) (n:=384) (m:=576) (z:=134998) (w:=219366) s85_87 s87_90
private theorem s90_91 : Sum (candidate 3) 312193 192 76951 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 3) 312385 192 81044 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 3) 312193 384 157995 := join (a:=312193) (n:=192) (m:=192) (z:=76951) (w:=81044) s90_91 s91_92
private theorem s92_93 : Sum (candidate 3) 312577 192 80666 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 3) 312769 192 78131 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 3) 312961 192 74755 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 3) 312769 384 152886 := join (a:=312769) (n:=192) (m:=192) (z:=78131) (w:=74755) s93_94 s94_95
private theorem s92_95 : Sum (candidate 3) 312577 576 233552 := join (a:=312577) (n:=192) (m:=384) (z:=80666) (w:=152886) s92_93 s93_95
private theorem s90_95 : Sum (candidate 3) 312193 960 391547 := join (a:=312193) (n:=384) (m:=576) (z:=157995) (w:=233552) s90_92 s92_95
private theorem s85_95 : Sum (candidate 3) 311233 1920 745911 := join (a:=311233) (n:=960) (m:=960) (z:=354364) (w:=391547) s85_90 s90_95
private theorem s95_96 : Sum (candidate 3) 313153 192 70742 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 3) 313345 192 75425 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 3) 313153 384 146167 := join (a:=313153) (n:=192) (m:=192) (z:=70742) (w:=75425) s95_96 s96_97
private theorem s97_98 : Sum (candidate 3) 313537 192 78197 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 3) 313729 192 73473 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 3) 313921 192 71176 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 3) 313729 384 144649 := join (a:=313729) (n:=192) (m:=192) (z:=73473) (w:=71176) s98_99 s99_100
private theorem s97_100 : Sum (candidate 3) 313537 576 222846 := join (a:=313537) (n:=192) (m:=384) (z:=78197) (w:=144649) s97_98 s98_100
private theorem s95_100 : Sum (candidate 3) 313153 960 369013 := join (a:=313153) (n:=384) (m:=576) (z:=146167) (w:=222846) s95_97 s97_100
private theorem s100_101 : Sum (candidate 3) 314113 192 67976 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 3) 314305 192 65253 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 3) 314497 192 66147 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 3) 314305 384 131400 := join (a:=314305) (n:=192) (m:=192) (z:=65253) (w:=66147) s101_102 s102_103
private theorem s100_103 : Sum (candidate 3) 314113 576 199376 := join (a:=314113) (n:=192) (m:=384) (z:=67976) (w:=131400) s100_101 s101_103
private theorem s103_104 : Sum (candidate 3) 314689 192 65625 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 3) 314881 192 67169 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 3) 315073 192 66990 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 3) 314881 384 134159 := join (a:=314881) (n:=192) (m:=192) (z:=67169) (w:=66990) s104_105 s105_106
private theorem s103_106 : Sum (candidate 3) 314689 576 199784 := join (a:=314689) (n:=192) (m:=384) (z:=65625) (w:=134159) s103_104 s104_106
private theorem s100_106 : Sum (candidate 3) 314113 1152 399160 := join (a:=314113) (n:=576) (m:=576) (z:=199376) (w:=199784) s100_103 s103_106
private theorem s95_106 : Sum (candidate 3) 313153 2112 768173 := join (a:=313153) (n:=960) (m:=1152) (z:=369013) (w:=399160) s95_100 s100_106
private theorem s85_106 : Sum (candidate 3) 311233 4032 1514084 := join (a:=311233) (n:=1920) (m:=2112) (z:=745911) (w:=768173) s85_95 s95_106
private theorem s106_107 : Sum (candidate 3) 315265 192 66821 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 3) 315457 192 69181 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 3) 315265 384 136002 := join (a:=315265) (n:=192) (m:=192) (z:=66821) (w:=69181) s106_107 s107_108
private theorem s108_109 : Sum (candidate 3) 315649 192 70481 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 3) 315841 192 71359 := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 3) 316033 192 71954 := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 3) 315841 384 143313 := join (a:=315841) (n:=192) (m:=192) (z:=71359) (w:=71954) s109_110 s110_111
private theorem s108_111 : Sum (candidate 3) 315649 576 213794 := join (a:=315649) (n:=192) (m:=384) (z:=70481) (w:=143313) s108_109 s109_111
private theorem s106_111 : Sum (candidate 3) 315265 960 349796 := join (a:=315265) (n:=384) (m:=576) (z:=136002) (w:=213794) s106_108 s108_111
private theorem s111_112 : Sum (candidate 3) 316225 192 70170 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 3) 316417 192 66978 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 3) 316609 192 65469 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 3) 316417 384 132447 := join (a:=316417) (n:=192) (m:=192) (z:=66978) (w:=65469) s112_113 s113_114
private theorem s111_114 : Sum (candidate 3) 316225 576 202617 := join (a:=316225) (n:=192) (m:=384) (z:=70170) (w:=132447) s111_112 s112_114
private theorem s114_115 : Sum (candidate 3) 316801 192 65038 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 3) 316993 192 62338 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 3) 317185 192 56072 := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 3) 316993 384 118410 := join (a:=316993) (n:=192) (m:=192) (z:=62338) (w:=56072) s115_116 s116_117
private theorem s114_117 : Sum (candidate 3) 316801 576 183448 := join (a:=316801) (n:=192) (m:=384) (z:=65038) (w:=118410) s114_115 s115_117
private theorem s111_117 : Sum (candidate 3) 316225 1152 386065 := join (a:=316225) (n:=576) (m:=576) (z:=202617) (w:=183448) s111_114 s114_117
private theorem s106_117 : Sum (candidate 3) 315265 2112 735861 := join (a:=315265) (n:=960) (m:=1152) (z:=349796) (w:=386065) s106_111 s111_117
private theorem s117_118 : Sum (candidate 3) 317377 192 52558 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 3) 317569 192 50990 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 3) 317377 384 103548 := join (a:=317377) (n:=192) (m:=192) (z:=52558) (w:=50990) s117_118 s118_119
private theorem s119_120 : Sum (candidate 3) 317761 192 49885 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 3) 317953 192 50445 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 3) 318145 192 52295 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 3) 317953 384 102740 := join (a:=317953) (n:=192) (m:=192) (z:=50445) (w:=52295) s120_121 s121_122
private theorem s119_122 : Sum (candidate 3) 317761 576 152625 := join (a:=317761) (n:=192) (m:=384) (z:=49885) (w:=102740) s119_120 s120_122
private theorem s117_122 : Sum (candidate 3) 317377 960 256173 := join (a:=317377) (n:=384) (m:=576) (z:=103548) (w:=152625) s117_119 s119_122
private theorem s122_123 : Sum (candidate 3) 318337 192 53588 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 3) 318529 192 49962 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 3) 318721 192 48448 := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 3) 318529 384 98410 := join (a:=318529) (n:=192) (m:=192) (z:=49962) (w:=48448) s123_124 s124_125
private theorem s122_125 : Sum (candidate 3) 318337 576 151998 := join (a:=318337) (n:=192) (m:=384) (z:=53588) (w:=98410) s122_123 s123_125
private theorem s125_126 : Sum (candidate 3) 318913 192 47947 := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 3) 319105 192 49602 := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 3) 319297 192 47803 := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 3) 319105 384 97405 := join (a:=319105) (n:=192) (m:=192) (z:=49602) (w:=47803) s126_127 s127_128
private theorem s125_128 : Sum (candidate 3) 318913 576 145352 := join (a:=318913) (n:=192) (m:=384) (z:=47947) (w:=97405) s125_126 s126_128
private theorem s122_128 : Sum (candidate 3) 318337 1152 297350 := join (a:=318337) (n:=576) (m:=576) (z:=151998) (w:=145352) s122_125 s125_128
private theorem s117_128 : Sum (candidate 3) 317377 2112 553523 := join (a:=317377) (n:=960) (m:=1152) (z:=256173) (w:=297350) s117_122 s122_128
private theorem s106_128 : Sum (candidate 3) 315265 4224 1289384 := join (a:=315265) (n:=2112) (m:=2112) (z:=735861) (w:=553523) s106_117 s117_128
private theorem s85_128 : Sum (candidate 3) 311233 8256 2803468 := join (a:=311233) (n:=4032) (m:=4224) (z:=1514084) (w:=1289384) s85_106 s106_128
private theorem s128_129 : Sum (candidate 3) 319489 192 45292 := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 3) 319681 192 41829 := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 3) 319489 384 87121 := join (a:=319489) (n:=192) (m:=192) (z:=45292) (w:=41829) s128_129 s129_130
private theorem s130_131 : Sum (candidate 3) 319873 192 45591 := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 3) 320065 192 46300 := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 3) 320257 192 47595 := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 3) 320065 384 93895 := join (a:=320065) (n:=192) (m:=192) (z:=46300) (w:=47595) s131_132 s132_133
private theorem s130_133 : Sum (candidate 3) 319873 576 139486 := join (a:=319873) (n:=192) (m:=384) (z:=45591) (w:=93895) s130_131 s131_133
private theorem s128_133 : Sum (candidate 3) 319489 960 226607 := join (a:=319489) (n:=384) (m:=576) (z:=87121) (w:=139486) s128_130 s130_133
private theorem s133_134 : Sum (candidate 3) 320449 192 48631 := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 3) 320641 192 44974 := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 3) 320449 384 93605 := join (a:=320449) (n:=192) (m:=192) (z:=48631) (w:=44974) s133_134 s134_135
private theorem s135_136 : Sum (candidate 3) 320833 192 41759 := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 3) 321025 192 39431 := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 3) 321217 192 35011 := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 3) 321025 384 74442 := join (a:=321025) (n:=192) (m:=192) (z:=39431) (w:=35011) s136_137 s137_138
private theorem s135_138 : Sum (candidate 3) 320833 576 116201 := join (a:=320833) (n:=192) (m:=384) (z:=41759) (w:=74442) s135_136 s136_138
private theorem s133_138 : Sum (candidate 3) 320449 960 209806 := join (a:=320449) (n:=384) (m:=576) (z:=93605) (w:=116201) s133_135 s135_138
private theorem s128_138 : Sum (candidate 3) 319489 1920 436413 := join (a:=319489) (n:=960) (m:=960) (z:=226607) (w:=209806) s128_133 s133_138
private theorem s138_139 : Sum (candidate 3) 321409 192 34417 := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 3) 321601 192 33692 := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 3) 321409 384 68109 := join (a:=321409) (n:=192) (m:=192) (z:=34417) (w:=33692) s138_139 s139_140
private theorem s140_141 : Sum (candidate 3) 321793 192 33711 := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 3) 321985 192 31406 := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 3) 322177 192 26921 := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 3) 321985 384 58327 := join (a:=321985) (n:=192) (m:=192) (z:=31406) (w:=26921) s141_142 s142_143
private theorem s140_143 : Sum (candidate 3) 321793 576 92038 := join (a:=321793) (n:=192) (m:=384) (z:=33711) (w:=58327) s140_141 s141_143
private theorem s138_143 : Sum (candidate 3) 321409 960 160147 := join (a:=321409) (n:=384) (m:=576) (z:=68109) (w:=92038) s138_140 s140_143
private theorem s143_144 : Sum (candidate 3) 322369 192 26540 := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 3) 322561 192 26362 := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 3) 322753 192 19835 := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 3) 322561 384 46197 := join (a:=322561) (n:=192) (m:=192) (z:=26362) (w:=19835) s144_145 s145_146
private theorem s143_146 : Sum (candidate 3) 322369 576 72737 := join (a:=322369) (n:=192) (m:=384) (z:=26540) (w:=46197) s143_144 s144_146
private theorem s146_147 : Sum (candidate 3) 322945 192 16511 := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 3) 323137 192 12574 := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 3) 323329 192 7781 := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 3) 323137 384 20355 := join (a:=323137) (n:=192) (m:=192) (z:=12574) (w:=7781) s147_148 s148_149
private theorem s146_149 : Sum (candidate 3) 322945 576 36866 := join (a:=322945) (n:=192) (m:=384) (z:=16511) (w:=20355) s146_147 s147_149
private theorem s143_149 : Sum (candidate 3) 322369 1152 109603 := join (a:=322369) (n:=576) (m:=576) (z:=72737) (w:=36866) s143_146 s146_149
private theorem s138_149 : Sum (candidate 3) 321409 2112 269750 := join (a:=321409) (n:=960) (m:=1152) (z:=160147) (w:=109603) s138_143 s143_149
private theorem s128_149 : Sum (candidate 3) 319489 4032 706163 := join (a:=319489) (n:=1920) (m:=2112) (z:=436413) (w:=269750) s128_138 s138_149
private theorem s149_150 : Sum (candidate 3) 323521 192 9501 := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 3) 323713 192 12304 := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 3) 323521 384 21805 := join (a:=323521) (n:=192) (m:=192) (z:=9501) (w:=12304) s149_150 s150_151
private theorem s151_152 : Sum (candidate 3) 323905 192 16546 := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 3) 324097 192 19863 := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 3) 324289 192 17214 := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 3) 324097 384 37077 := join (a:=324097) (n:=192) (m:=192) (z:=19863) (w:=17214) s152_153 s153_154
private theorem s151_154 : Sum (candidate 3) 323905 576 53623 := join (a:=323905) (n:=192) (m:=384) (z:=16546) (w:=37077) s151_152 s152_154
private theorem s149_154 : Sum (candidate 3) 323521 960 75428 := join (a:=323521) (n:=384) (m:=576) (z:=21805) (w:=53623) s149_151 s151_154
private theorem s154_155 : Sum (candidate 3) 324481 192 15419 := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 3) 324673 192 12106 := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 3) 324865 192 12474 := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 3) 324673 384 24580 := join (a:=324673) (n:=192) (m:=192) (z:=12106) (w:=12474) s155_156 s156_157
private theorem s154_157 : Sum (candidate 3) 324481 576 39999 := join (a:=324481) (n:=192) (m:=384) (z:=15419) (w:=24580) s154_155 s155_157
private theorem s157_158 : Sum (candidate 3) 325057 192 11283 := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 3) 325249 192 12763 := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 3) 325441 192 10156 := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 3) 325249 384 22919 := join (a:=325249) (n:=192) (m:=192) (z:=12763) (w:=10156) s158_159 s159_160
private theorem s157_160 : Sum (candidate 3) 325057 576 34202 := join (a:=325057) (n:=192) (m:=384) (z:=11283) (w:=22919) s157_158 s158_160
private theorem s154_160 : Sum (candidate 3) 324481 1152 74201 := join (a:=324481) (n:=576) (m:=576) (z:=39999) (w:=34202) s154_157 s157_160
private theorem s149_160 : Sum (candidate 3) 323521 2112 149629 := join (a:=323521) (n:=960) (m:=1152) (z:=75428) (w:=74201) s149_154 s154_160
private theorem s160_161 : Sum (candidate 3) 325633 192 10708 := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 3) 325825 192 13584 := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 3) 325633 384 24292 := join (a:=325633) (n:=192) (m:=192) (z:=10708) (w:=13584) s160_161 s161_162
private theorem s162_163 : Sum (candidate 3) 326017 192 10639 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 3) 326209 192 11524 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 3) 326401 192 18146 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 3) 326209 384 29670 := join (a:=326209) (n:=192) (m:=192) (z:=11524) (w:=18146) s163_164 s164_165
private theorem s162_165 : Sum (candidate 3) 326017 576 40309 := join (a:=326017) (n:=192) (m:=384) (z:=10639) (w:=29670) s162_163 s163_165
private theorem s160_165 : Sum (candidate 3) 325633 960 64601 := join (a:=325633) (n:=384) (m:=576) (z:=24292) (w:=40309) s160_162 s162_165
private theorem s165_166 : Sum (candidate 3) 326593 192 17432 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 3) 326785 192 19630 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 3) 326977 192 22952 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 3) 326785 384 42582 := join (a:=326785) (n:=192) (m:=192) (z:=19630) (w:=22952) s166_167 s167_168
private theorem s165_168 : Sum (candidate 3) 326593 576 60014 := join (a:=326593) (n:=192) (m:=384) (z:=17432) (w:=42582) s165_166 s166_168
private theorem s168_169 : Sum (candidate 3) 327169 192 26757 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 3) 327361 192 25548 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 3) 327553 128 17944 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 3) 327361 320 43492 := join (a:=327361) (n:=192) (m:=128) (z:=25548) (w:=17944) s169_170 s170_171
private theorem s168_171 : Sum (candidate 3) 327169 512 70249 := join (a:=327169) (n:=192) (m:=320) (z:=26757) (w:=43492) s168_169 s169_171
private theorem s165_171 : Sum (candidate 3) 326593 1088 130263 := join (a:=326593) (n:=576) (m:=512) (z:=60014) (w:=70249) s165_168 s168_171
private theorem s160_171 : Sum (candidate 3) 325633 2048 194864 := join (a:=325633) (n:=960) (m:=1088) (z:=64601) (w:=130263) s160_165 s165_171
private theorem s149_171 : Sum (candidate 3) 323521 4160 344493 := join (a:=323521) (n:=2112) (m:=2048) (z:=149629) (w:=194864) s149_160 s160_171
private theorem s128_171 : Sum (candidate 3) 319489 8192 1050656 := join (a:=319489) (n:=4032) (m:=4160) (z:=706163) (w:=344493) s128_149 s149_171
private theorem s85_171 : Sum (candidate 3) 311233 16448 3854124 := join (a:=311233) (n:=8256) (m:=8192) (z:=2803468) (w:=1050656) s85_128 s128_171
private theorem s0_171 : Sum (candidate 3) 294913 32768 6684422 := join (a:=294913) (n:=16320) (m:=16448) (z:=2830298) (w:=3854124) s0_85 s85_171
public theorem bound : Sum (candidate 3) 294913 32768 6684422 := s0_171
end ButheNumeric.Rect.RectHead3Part09
