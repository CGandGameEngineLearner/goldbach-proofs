module
public import RectOps
namespace ButheNumeric.Rect.RectHead9Part03
private theorem s0_1 : Sum (candidate 9) 98305 192 12959 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 9) 98497 192 11762 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 9) 98305 384 24721 := join (a:=98305) (n:=192) (m:=192) (z:=12959) (w:=11762) s0_1 s1_2
private theorem s2_3 : Sum (candidate 9) 98689 192 8458 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 9) 98881 192 9134 := checked (by decide +kernel)
private theorem s2_4 : Sum (candidate 9) 98689 384 17592 := join (a:=98689) (n:=192) (m:=192) (z:=8458) (w:=9134) s2_3 s3_4
private theorem s0_4 : Sum (candidate 9) 98305 768 42313 := join (a:=98305) (n:=384) (m:=384) (z:=24721) (w:=17592) s0_2 s2_4
private theorem s4_5 : Sum (candidate 9) 99073 192 8254 := checked (by decide +kernel)
private theorem s5_6 : Sum (candidate 9) 99265 192 (-918) := checked (by decide +kernel)
private theorem s4_6 : Sum (candidate 9) 99073 384 7336 := join (a:=99073) (n:=192) (m:=192) (z:=8254) (w:=(-918)) s4_5 s5_6
private theorem s6_7 : Sum (candidate 9) 99457 192 (-5172) := checked (by decide +kernel)
private theorem s7_8 : Sum (candidate 9) 99649 192 2188 := checked (by decide +kernel)
private theorem s6_8 : Sum (candidate 9) 99457 384 (-2984) := join (a:=99457) (n:=192) (m:=192) (z:=(-5172)) (w:=2188) s6_7 s7_8
private theorem s4_8 : Sum (candidate 9) 99073 768 4352 := join (a:=99073) (n:=384) (m:=384) (z:=7336) (w:=(-2984)) s4_6 s6_8
private theorem s0_8 : Sum (candidate 9) 98305 1536 46665 := join (a:=98305) (n:=768) (m:=768) (z:=42313) (w:=4352) s0_4 s4_8
private theorem s8_9 : Sum (candidate 9) 99841 192 9593 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 9) 100033 192 19338 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 9) 99841 384 28931 := join (a:=99841) (n:=192) (m:=192) (z:=9593) (w:=19338) s8_9 s9_10
private theorem s10_11 : Sum (candidate 9) 100225 192 27249 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 9) 100417 192 29716 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 9) 100225 384 56965 := join (a:=100225) (n:=192) (m:=192) (z:=27249) (w:=29716) s10_11 s11_12
private theorem s8_12 : Sum (candidate 9) 99841 768 85896 := join (a:=99841) (n:=384) (m:=384) (z:=28931) (w:=56965) s8_10 s10_12
private theorem s12_13 : Sum (candidate 9) 100609 192 36436 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 9) 100801 192 38323 := checked (by decide +kernel)
private theorem s12_14 : Sum (candidate 9) 100609 384 74759 := join (a:=100609) (n:=192) (m:=192) (z:=36436) (w:=38323) s12_13 s13_14
private theorem s14_15 : Sum (candidate 9) 100993 192 41010 := checked (by decide +kernel)
private theorem s15_16 : Sum (candidate 9) 101185 192 29007 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 9) 101377 192 28738 := checked (by decide +kernel)
private theorem s15_17 : Sum (candidate 9) 101185 384 57745 := join (a:=101185) (n:=192) (m:=192) (z:=29007) (w:=28738) s15_16 s16_17
private theorem s14_17 : Sum (candidate 9) 100993 576 98755 := join (a:=100993) (n:=192) (m:=384) (z:=41010) (w:=57745) s14_15 s15_17
private theorem s12_17 : Sum (candidate 9) 100609 960 173514 := join (a:=100609) (n:=384) (m:=576) (z:=74759) (w:=98755) s12_14 s14_17
private theorem s8_17 : Sum (candidate 9) 99841 1728 259410 := join (a:=99841) (n:=768) (m:=960) (z:=85896) (w:=173514) s8_12 s12_17
private theorem s0_17 : Sum (candidate 9) 98305 3264 306075 := join (a:=98305) (n:=1536) (m:=1728) (z:=46665) (w:=259410) s0_8 s8_17
private theorem s17_18 : Sum (candidate 9) 101569 192 38700 := checked (by decide +kernel)
private theorem s18_19 : Sum (candidate 9) 101761 192 50600 := checked (by decide +kernel)
private theorem s17_19 : Sum (candidate 9) 101569 384 89300 := join (a:=101569) (n:=192) (m:=192) (z:=38700) (w:=50600) s17_18 s18_19
private theorem s19_20 : Sum (candidate 9) 101953 192 53799 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 9) 102145 192 53874 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 9) 101953 384 107673 := join (a:=101953) (n:=192) (m:=192) (z:=53799) (w:=53874) s19_20 s20_21
private theorem s17_21 : Sum (candidate 9) 101569 768 196973 := join (a:=101569) (n:=384) (m:=384) (z:=89300) (w:=107673) s17_19 s19_21
private theorem s21_22 : Sum (candidate 9) 102337 192 52573 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 9) 102529 192 46224 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 9) 102337 384 98797 := join (a:=102337) (n:=192) (m:=192) (z:=52573) (w:=46224) s21_22 s22_23
private theorem s23_24 : Sum (candidate 9) 102721 192 54383 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 9) 102913 192 65386 := checked (by decide +kernel)
private theorem s23_25 : Sum (candidate 9) 102721 384 119769 := join (a:=102721) (n:=192) (m:=192) (z:=54383) (w:=65386) s23_24 s24_25
private theorem s21_25 : Sum (candidate 9) 102337 768 218566 := join (a:=102337) (n:=384) (m:=384) (z:=98797) (w:=119769) s21_23 s23_25
private theorem s17_25 : Sum (candidate 9) 101569 1536 415539 := join (a:=101569) (n:=768) (m:=768) (z:=196973) (w:=218566) s17_21 s21_25
private theorem s25_26 : Sum (candidate 9) 103105 192 65739 := checked (by decide +kernel)
private theorem s26_27 : Sum (candidate 9) 103297 192 69778 := checked (by decide +kernel)
private theorem s25_27 : Sum (candidate 9) 103105 384 135517 := join (a:=103105) (n:=192) (m:=192) (z:=65739) (w:=69778) s25_26 s26_27
private theorem s27_28 : Sum (candidate 9) 103489 192 64604 := checked (by decide +kernel)
private theorem s28_29 : Sum (candidate 9) 103681 192 66760 := checked (by decide +kernel)
private theorem s27_29 : Sum (candidate 9) 103489 384 131364 := join (a:=103489) (n:=192) (m:=192) (z:=64604) (w:=66760) s27_28 s28_29
private theorem s25_29 : Sum (candidate 9) 103105 768 266881 := join (a:=103105) (n:=384) (m:=384) (z:=135517) (w:=131364) s25_27 s27_29
private theorem s29_30 : Sum (candidate 9) 103873 192 73123 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 9) 104065 192 79569 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 9) 103873 384 152692 := join (a:=103873) (n:=192) (m:=192) (z:=73123) (w:=79569) s29_30 s30_31
private theorem s31_32 : Sum (candidate 9) 104257 192 74529 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 9) 104449 192 75687 := checked (by decide +kernel)
private theorem s33_34 : Sum (candidate 9) 104641 192 68103 := checked (by decide +kernel)
private theorem s32_34 : Sum (candidate 9) 104449 384 143790 := join (a:=104449) (n:=192) (m:=192) (z:=75687) (w:=68103) s32_33 s33_34
private theorem s31_34 : Sum (candidate 9) 104257 576 218319 := join (a:=104257) (n:=192) (m:=384) (z:=74529) (w:=143790) s31_32 s32_34
private theorem s29_34 : Sum (candidate 9) 103873 960 371011 := join (a:=103873) (n:=384) (m:=576) (z:=152692) (w:=218319) s29_31 s31_34
private theorem s25_34 : Sum (candidate 9) 103105 1728 637892 := join (a:=103105) (n:=768) (m:=960) (z:=266881) (w:=371011) s25_29 s29_34
private theorem s17_34 : Sum (candidate 9) 101569 3264 1053431 := join (a:=101569) (n:=1536) (m:=1728) (z:=415539) (w:=637892) s17_25 s25_34
private theorem s0_34 : Sum (candidate 9) 98305 6528 1359506 := join (a:=98305) (n:=3264) (m:=3264) (z:=306075) (w:=1053431) s0_17 s17_34
private theorem s34_35 : Sum (candidate 9) 104833 192 66324 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 9) 105025 192 67676 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 9) 104833 384 134000 := join (a:=104833) (n:=192) (m:=192) (z:=66324) (w:=67676) s34_35 s35_36
private theorem s36_37 : Sum (candidate 9) 105217 192 71273 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 9) 105409 192 67540 := checked (by decide +kernel)
private theorem s36_38 : Sum (candidate 9) 105217 384 138813 := join (a:=105217) (n:=192) (m:=192) (z:=71273) (w:=67540) s36_37 s37_38
private theorem s34_38 : Sum (candidate 9) 104833 768 272813 := join (a:=104833) (n:=384) (m:=384) (z:=134000) (w:=138813) s34_36 s36_38
private theorem s38_39 : Sum (candidate 9) 105601 192 61126 := checked (by decide +kernel)
private theorem s39_40 : Sum (candidate 9) 105793 192 51126 := checked (by decide +kernel)
private theorem s38_40 : Sum (candidate 9) 105601 384 112252 := join (a:=105601) (n:=192) (m:=192) (z:=61126) (w:=51126) s38_39 s39_40
private theorem s40_41 : Sum (candidate 9) 105985 192 52106 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 9) 106177 192 48769 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 9) 105985 384 100875 := join (a:=105985) (n:=192) (m:=192) (z:=52106) (w:=48769) s40_41 s41_42
private theorem s38_42 : Sum (candidate 9) 105601 768 213127 := join (a:=105601) (n:=384) (m:=384) (z:=112252) (w:=100875) s38_40 s40_42
private theorem s34_42 : Sum (candidate 9) 104833 1536 485940 := join (a:=104833) (n:=768) (m:=768) (z:=272813) (w:=213127) s34_38 s38_42
private theorem s42_43 : Sum (candidate 9) 106369 192 47546 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 9) 106561 192 44573 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 9) 106369 384 92119 := join (a:=106369) (n:=192) (m:=192) (z:=47546) (w:=44573) s42_43 s43_44
private theorem s44_45 : Sum (candidate 9) 106753 192 47053 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 9) 106945 192 38720 := checked (by decide +kernel)
private theorem s44_46 : Sum (candidate 9) 106753 384 85773 := join (a:=106753) (n:=192) (m:=192) (z:=47053) (w:=38720) s44_45 s45_46
private theorem s42_46 : Sum (candidate 9) 106369 768 177892 := join (a:=106369) (n:=384) (m:=384) (z:=92119) (w:=85773) s42_44 s44_46
private theorem s46_47 : Sum (candidate 9) 107137 192 33936 := checked (by decide +kernel)
private theorem s47_48 : Sum (candidate 9) 107329 192 28284 := checked (by decide +kernel)
private theorem s46_48 : Sum (candidate 9) 107137 384 62220 := join (a:=107137) (n:=192) (m:=192) (z:=33936) (w:=28284) s46_47 s47_48
private theorem s48_49 : Sum (candidate 9) 107521 192 20895 := checked (by decide +kernel)
private theorem s49_50 : Sum (candidate 9) 107713 192 9947 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 9) 107905 192 16243 := checked (by decide +kernel)
private theorem s49_51 : Sum (candidate 9) 107713 384 26190 := join (a:=107713) (n:=192) (m:=192) (z:=9947) (w:=16243) s49_50 s50_51
private theorem s48_51 : Sum (candidate 9) 107521 576 47085 := join (a:=107521) (n:=192) (m:=384) (z:=20895) (w:=26190) s48_49 s49_51
private theorem s46_51 : Sum (candidate 9) 107137 960 109305 := join (a:=107137) (n:=384) (m:=576) (z:=62220) (w:=47085) s46_48 s48_51
private theorem s42_51 : Sum (candidate 9) 106369 1728 287197 := join (a:=106369) (n:=768) (m:=960) (z:=177892) (w:=109305) s42_46 s46_51
private theorem s34_51 : Sum (candidate 9) 104833 3264 773137 := join (a:=104833) (n:=1536) (m:=1728) (z:=485940) (w:=287197) s34_42 s42_51
private theorem s51_52 : Sum (candidate 9) 108097 192 14895 := checked (by decide +kernel)
private theorem s52_53 : Sum (candidate 9) 108289 192 12187 := checked (by decide +kernel)
private theorem s51_53 : Sum (candidate 9) 108097 384 27082 := join (a:=108097) (n:=192) (m:=192) (z:=14895) (w:=12187) s51_52 s52_53
private theorem s53_54 : Sum (candidate 9) 108481 192 11489 := checked (by decide +kernel)
private theorem s54_55 : Sum (candidate 9) 108673 192 13433 := checked (by decide +kernel)
private theorem s53_55 : Sum (candidate 9) 108481 384 24922 := join (a:=108481) (n:=192) (m:=192) (z:=11489) (w:=13433) s53_54 s54_55
private theorem s51_55 : Sum (candidate 9) 108097 768 52004 := join (a:=108097) (n:=384) (m:=384) (z:=27082) (w:=24922) s51_53 s53_55
private theorem s55_56 : Sum (candidate 9) 108865 192 20010 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 9) 109057 192 26552 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 9) 108865 384 46562 := join (a:=108865) (n:=192) (m:=192) (z:=20010) (w:=26552) s55_56 s56_57
private theorem s57_58 : Sum (candidate 9) 109249 192 30566 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 9) 109441 192 34488 := checked (by decide +kernel)
private theorem s57_59 : Sum (candidate 9) 109249 384 65054 := join (a:=109249) (n:=192) (m:=192) (z:=30566) (w:=34488) s57_58 s58_59
private theorem s55_59 : Sum (candidate 9) 108865 768 111616 := join (a:=108865) (n:=384) (m:=384) (z:=46562) (w:=65054) s55_57 s57_59
private theorem s51_59 : Sum (candidate 9) 108097 1536 163620 := join (a:=108097) (n:=768) (m:=768) (z:=52004) (w:=111616) s51_55 s55_59
private theorem s59_60 : Sum (candidate 9) 109633 192 33088 := checked (by decide +kernel)
private theorem s60_61 : Sum (candidate 9) 109825 192 34499 := checked (by decide +kernel)
private theorem s59_61 : Sum (candidate 9) 109633 384 67587 := join (a:=109633) (n:=192) (m:=192) (z:=33088) (w:=34499) s59_60 s60_61
private theorem s61_62 : Sum (candidate 9) 110017 192 25069 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 9) 110209 192 27525 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 9) 110017 384 52594 := join (a:=110017) (n:=192) (m:=192) (z:=25069) (w:=27525) s61_62 s62_63
private theorem s59_63 : Sum (candidate 9) 109633 768 120181 := join (a:=109633) (n:=384) (m:=384) (z:=67587) (w:=52594) s59_61 s61_63
private theorem s63_64 : Sum (candidate 9) 110401 192 32369 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 9) 110593 192 36783 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 9) 110401 384 69152 := join (a:=110401) (n:=192) (m:=192) (z:=32369) (w:=36783) s63_64 s64_65
private theorem s65_66 : Sum (candidate 9) 110785 192 42416 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 9) 110977 192 41257 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 9) 111169 7 1566 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 9) 110977 199 42823 := join (a:=110977) (n:=192) (m:=7) (z:=41257) (w:=1566) s66_67 s67_68
private theorem s65_68 : Sum (candidate 9) 110785 391 85239 := join (a:=110785) (n:=192) (m:=199) (z:=42416) (w:=42823) s65_66 s66_68
private theorem s63_68 : Sum (candidate 9) 110401 775 154391 := join (a:=110401) (n:=384) (m:=391) (z:=69152) (w:=85239) s63_65 s65_68
private theorem s59_68 : Sum (candidate 9) 109633 1543 274572 := join (a:=109633) (n:=768) (m:=775) (z:=120181) (w:=154391) s59_63 s63_68
private theorem s51_68 : Sum (candidate 9) 108097 3079 438192 := join (a:=108097) (n:=1536) (m:=1543) (z:=163620) (w:=274572) s51_59 s59_68
private theorem s34_68 : Sum (candidate 9) 104833 6343 1211329 := join (a:=104833) (n:=3264) (m:=3079) (z:=773137) (w:=438192) s34_51 s51_68
private theorem s0_68 : Sum (candidate 9) 98305 12871 2570835 := join (a:=98305) (n:=6528) (m:=6343) (z:=1359506) (w:=1211329) s0_34 s34_68
public theorem bound : Sum (candidate 9) 98305 12871 2570835 := s0_68
end ButheNumeric.Rect.RectHead9Part03
