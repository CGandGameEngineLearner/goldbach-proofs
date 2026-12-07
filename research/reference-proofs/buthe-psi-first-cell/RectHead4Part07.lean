module
public import RectOps
namespace ButheNumeric.Rect.RectHead4Part07
private theorem s0_1 : Sum (candidate 4) 229377 192 53080 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 4) 229569 192 54097 := checked (by decide +kernel)
private theorem s2_3 : Sum (candidate 4) 229761 192 55986 := checked (by decide +kernel)
private theorem s1_3 : Sum (candidate 4) 229569 384 110083 := join (a:=229569) (n:=192) (m:=192) (z:=54097) (w:=55986) s1_2 s2_3
private theorem s0_3 : Sum (candidate 4) 229377 576 163163 := join (a:=229377) (n:=192) (m:=384) (z:=53080) (w:=110083) s0_1 s1_3
private theorem s3_4 : Sum (candidate 4) 229953 192 52497 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 4) 230145 192 53413 := checked (by decide +kernel)
private theorem s5_6 : Sum (candidate 4) 230337 192 53427 := checked (by decide +kernel)
private theorem s4_6 : Sum (candidate 4) 230145 384 106840 := join (a:=230145) (n:=192) (m:=192) (z:=53413) (w:=53427) s4_5 s5_6
private theorem s3_6 : Sum (candidate 4) 229953 576 159337 := join (a:=229953) (n:=192) (m:=384) (z:=52497) (w:=106840) s3_4 s4_6
private theorem s0_6 : Sum (candidate 4) 229377 1152 322500 := join (a:=229377) (n:=576) (m:=576) (z:=163163) (w:=159337) s0_3 s3_6
private theorem s6_7 : Sum (candidate 4) 230529 192 50466 := checked (by decide +kernel)
private theorem s7_8 : Sum (candidate 4) 230721 192 45277 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 4) 230913 192 46401 := checked (by decide +kernel)
private theorem s7_9 : Sum (candidate 4) 230721 384 91678 := join (a:=230721) (n:=192) (m:=192) (z:=45277) (w:=46401) s7_8 s8_9
private theorem s6_9 : Sum (candidate 4) 230529 576 142144 := join (a:=230529) (n:=192) (m:=384) (z:=50466) (w:=91678) s6_7 s7_9
private theorem s9_10 : Sum (candidate 4) 231105 192 51512 := checked (by decide +kernel)
private theorem s10_11 : Sum (candidate 4) 231297 192 55080 := checked (by decide +kernel)
private theorem s9_11 : Sum (candidate 4) 231105 384 106592 := join (a:=231105) (n:=192) (m:=192) (z:=51512) (w:=55080) s9_10 s10_11
private theorem s11_12 : Sum (candidate 4) 231489 192 61528 := checked (by decide +kernel)
private theorem s12_13 : Sum (candidate 4) 231681 192 66019 := checked (by decide +kernel)
private theorem s11_13 : Sum (candidate 4) 231489 384 127547 := join (a:=231489) (n:=192) (m:=192) (z:=61528) (w:=66019) s11_12 s12_13
private theorem s9_13 : Sum (candidate 4) 231105 768 234139 := join (a:=231105) (n:=384) (m:=384) (z:=106592) (w:=127547) s9_11 s11_13
private theorem s6_13 : Sum (candidate 4) 230529 1344 376283 := join (a:=230529) (n:=576) (m:=768) (z:=142144) (w:=234139) s6_9 s9_13
private theorem s0_13 : Sum (candidate 4) 229377 2496 698783 := join (a:=229377) (n:=1152) (m:=1344) (z:=322500) (w:=376283) s0_6 s6_13
private theorem s13_14 : Sum (candidate 4) 231873 192 68416 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 4) 232065 192 66753 := checked (by decide +kernel)
private theorem s15_16 : Sum (candidate 4) 232257 192 62813 := checked (by decide +kernel)
private theorem s14_16 : Sum (candidate 4) 232065 384 129566 := join (a:=232065) (n:=192) (m:=192) (z:=66753) (w:=62813) s14_15 s15_16
private theorem s13_16 : Sum (candidate 4) 231873 576 197982 := join (a:=231873) (n:=192) (m:=384) (z:=68416) (w:=129566) s13_14 s14_16
private theorem s16_17 : Sum (candidate 4) 232449 192 68070 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 4) 232641 192 72618 := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 4) 232449 384 140688 := join (a:=232449) (n:=192) (m:=192) (z:=68070) (w:=72618) s16_17 s17_18
private theorem s18_19 : Sum (candidate 4) 232833 192 66823 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 4) 233025 192 62995 := checked (by decide +kernel)
private theorem s18_20 : Sum (candidate 4) 232833 384 129818 := join (a:=232833) (n:=192) (m:=192) (z:=66823) (w:=62995) s18_19 s19_20
private theorem s16_20 : Sum (candidate 4) 232449 768 270506 := join (a:=232449) (n:=384) (m:=384) (z:=140688) (w:=129818) s16_18 s18_20
private theorem s13_20 : Sum (candidate 4) 231873 1344 468488 := join (a:=231873) (n:=576) (m:=768) (z:=197982) (w:=270506) s13_16 s16_20
private theorem s20_21 : Sum (candidate 4) 233217 192 64857 := checked (by decide +kernel)
private theorem s21_22 : Sum (candidate 4) 233409 192 66010 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 4) 233601 192 70025 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 4) 233409 384 136035 := join (a:=233409) (n:=192) (m:=192) (z:=66010) (w:=70025) s21_22 s22_23
private theorem s20_23 : Sum (candidate 4) 233217 576 200892 := join (a:=233217) (n:=192) (m:=384) (z:=64857) (w:=136035) s20_21 s21_23
private theorem s23_24 : Sum (candidate 4) 233793 192 73342 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 4) 233985 192 74404 := checked (by decide +kernel)
private theorem s23_25 : Sum (candidate 4) 233793 384 147746 := join (a:=233793) (n:=192) (m:=192) (z:=73342) (w:=74404) s23_24 s24_25
private theorem s25_26 : Sum (candidate 4) 234177 192 79109 := checked (by decide +kernel)
private theorem s26_27 : Sum (candidate 4) 234369 192 80606 := checked (by decide +kernel)
private theorem s25_27 : Sum (candidate 4) 234177 384 159715 := join (a:=234177) (n:=192) (m:=192) (z:=79109) (w:=80606) s25_26 s26_27
private theorem s23_27 : Sum (candidate 4) 233793 768 307461 := join (a:=233793) (n:=384) (m:=384) (z:=147746) (w:=159715) s23_25 s25_27
private theorem s20_27 : Sum (candidate 4) 233217 1344 508353 := join (a:=233217) (n:=576) (m:=768) (z:=200892) (w:=307461) s20_23 s23_27
private theorem s13_27 : Sum (candidate 4) 231873 2688 976841 := join (a:=231873) (n:=1344) (m:=1344) (z:=468488) (w:=508353) s13_20 s20_27
private theorem s0_27 : Sum (candidate 4) 229377 5184 1675624 := join (a:=229377) (n:=2496) (m:=2688) (z:=698783) (w:=976841) s0_13 s13_27
private theorem s27_28 : Sum (candidate 4) 234561 192 77691 := checked (by decide +kernel)
private theorem s28_29 : Sum (candidate 4) 234753 192 73462 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 4) 234945 192 73493 := checked (by decide +kernel)
private theorem s28_30 : Sum (candidate 4) 234753 384 146955 := join (a:=234753) (n:=192) (m:=192) (z:=73462) (w:=73493) s28_29 s29_30
private theorem s27_30 : Sum (candidate 4) 234561 576 224646 := join (a:=234561) (n:=192) (m:=384) (z:=77691) (w:=146955) s27_28 s28_30
private theorem s30_31 : Sum (candidate 4) 235137 192 77739 := checked (by decide +kernel)
private theorem s31_32 : Sum (candidate 4) 235329 192 71887 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 4) 235521 192 69380 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 4) 235329 384 141267 := join (a:=235329) (n:=192) (m:=192) (z:=71887) (w:=69380) s31_32 s32_33
private theorem s30_33 : Sum (candidate 4) 235137 576 219006 := join (a:=235137) (n:=192) (m:=384) (z:=77739) (w:=141267) s30_31 s31_33
private theorem s27_33 : Sum (candidate 4) 234561 1152 443652 := join (a:=234561) (n:=576) (m:=576) (z:=224646) (w:=219006) s27_30 s30_33
private theorem s33_34 : Sum (candidate 4) 235713 192 65473 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 4) 235905 192 65747 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 4) 236097 192 66758 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 4) 235905 384 132505 := join (a:=235905) (n:=192) (m:=192) (z:=65747) (w:=66758) s34_35 s35_36
private theorem s33_36 : Sum (candidate 4) 235713 576 197978 := join (a:=235713) (n:=192) (m:=384) (z:=65473) (w:=132505) s33_34 s34_36
private theorem s36_37 : Sum (candidate 4) 236289 192 67051 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 4) 236481 192 67652 := checked (by decide +kernel)
private theorem s36_38 : Sum (candidate 4) 236289 384 134703 := join (a:=236289) (n:=192) (m:=192) (z:=67051) (w:=67652) s36_37 s37_38
private theorem s38_39 : Sum (candidate 4) 236673 192 70112 := checked (by decide +kernel)
private theorem s39_40 : Sum (candidate 4) 236865 192 71288 := checked (by decide +kernel)
private theorem s38_40 : Sum (candidate 4) 236673 384 141400 := join (a:=236673) (n:=192) (m:=192) (z:=70112) (w:=71288) s38_39 s39_40
private theorem s36_40 : Sum (candidate 4) 236289 768 276103 := join (a:=236289) (n:=384) (m:=384) (z:=134703) (w:=141400) s36_38 s38_40
private theorem s33_40 : Sum (candidate 4) 235713 1344 474081 := join (a:=235713) (n:=576) (m:=768) (z:=197978) (w:=276103) s33_36 s36_40
private theorem s27_40 : Sum (candidate 4) 234561 2496 917733 := join (a:=234561) (n:=1152) (m:=1344) (z:=443652) (w:=474081) s27_33 s33_40
private theorem s40_41 : Sum (candidate 4) 237057 192 71827 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 4) 237249 192 67771 := checked (by decide +kernel)
private theorem s42_43 : Sum (candidate 4) 237441 192 65583 := checked (by decide +kernel)
private theorem s41_43 : Sum (candidate 4) 237249 384 133354 := join (a:=237249) (n:=192) (m:=192) (z:=67771) (w:=65583) s41_42 s42_43
private theorem s40_43 : Sum (candidate 4) 237057 576 205181 := join (a:=237057) (n:=192) (m:=384) (z:=71827) (w:=133354) s40_41 s41_43
private theorem s43_44 : Sum (candidate 4) 237633 192 64316 := checked (by decide +kernel)
private theorem s44_45 : Sum (candidate 4) 237825 192 57575 := checked (by decide +kernel)
private theorem s43_45 : Sum (candidate 4) 237633 384 121891 := join (a:=237633) (n:=192) (m:=192) (z:=64316) (w:=57575) s43_44 s44_45
private theorem s45_46 : Sum (candidate 4) 238017 192 52456 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 4) 238209 192 50454 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 4) 238017 384 102910 := join (a:=238017) (n:=192) (m:=192) (z:=52456) (w:=50454) s45_46 s46_47
private theorem s43_47 : Sum (candidate 4) 237633 768 224801 := join (a:=237633) (n:=384) (m:=384) (z:=121891) (w:=102910) s43_45 s45_47
private theorem s40_47 : Sum (candidate 4) 237057 1344 429982 := join (a:=237057) (n:=576) (m:=768) (z:=205181) (w:=224801) s40_43 s43_47
private theorem s47_48 : Sum (candidate 4) 238401 192 50384 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 4) 238593 192 52267 := checked (by decide +kernel)
private theorem s49_50 : Sum (candidate 4) 238785 192 52676 := checked (by decide +kernel)
private theorem s48_50 : Sum (candidate 4) 238593 384 104943 := join (a:=238593) (n:=192) (m:=192) (z:=52267) (w:=52676) s48_49 s49_50
private theorem s47_50 : Sum (candidate 4) 238401 576 155327 := join (a:=238401) (n:=192) (m:=384) (z:=50384) (w:=104943) s47_48 s48_50
private theorem s50_51 : Sum (candidate 4) 238977 192 48487 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 4) 239169 192 48309 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 4) 238977 384 96796 := join (a:=238977) (n:=192) (m:=192) (z:=48487) (w:=48309) s50_51 s51_52
private theorem s52_53 : Sum (candidate 4) 239361 192 48435 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 4) 239553 192 46558 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 4) 239361 384 94993 := join (a:=239361) (n:=192) (m:=192) (z:=48435) (w:=46558) s52_53 s53_54
private theorem s50_54 : Sum (candidate 4) 238977 768 191789 := join (a:=238977) (n:=384) (m:=384) (z:=96796) (w:=94993) s50_52 s52_54
private theorem s47_54 : Sum (candidate 4) 238401 1344 347116 := join (a:=238401) (n:=576) (m:=768) (z:=155327) (w:=191789) s47_50 s50_54
private theorem s40_54 : Sum (candidate 4) 237057 2688 777098 := join (a:=237057) (n:=1344) (m:=1344) (z:=429982) (w:=347116) s40_47 s47_54
private theorem s27_54 : Sum (candidate 4) 234561 5184 1694831 := join (a:=234561) (n:=2496) (m:=2688) (z:=917733) (w:=777098) s27_40 s40_54
private theorem s0_54 : Sum (candidate 4) 229377 10368 3370455 := join (a:=229377) (n:=5184) (m:=5184) (z:=1675624) (w:=1694831) s0_27 s27_54
private theorem s54_55 : Sum (candidate 4) 239745 192 42672 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 4) 239937 192 45871 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 4) 240129 192 47095 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 4) 239937 384 92966 := join (a:=239937) (n:=192) (m:=192) (z:=45871) (w:=47095) s55_56 s56_57
private theorem s54_57 : Sum (candidate 4) 239745 576 135638 := join (a:=239745) (n:=192) (m:=384) (z:=42672) (w:=92966) s54_55 s55_57
private theorem s57_58 : Sum (candidate 4) 240321 192 48096 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 4) 240513 192 43667 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 4) 240705 192 40112 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 4) 240513 384 83779 := join (a:=240513) (n:=192) (m:=192) (z:=43667) (w:=40112) s58_59 s59_60
private theorem s57_60 : Sum (candidate 4) 240321 576 131875 := join (a:=240321) (n:=192) (m:=384) (z:=48096) (w:=83779) s57_58 s58_60
private theorem s54_60 : Sum (candidate 4) 239745 1152 267513 := join (a:=239745) (n:=576) (m:=576) (z:=135638) (w:=131875) s54_57 s57_60
private theorem s60_61 : Sum (candidate 4) 240897 192 35220 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 4) 241089 192 33713 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 4) 241281 192 34009 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 4) 241089 384 67722 := join (a:=241089) (n:=192) (m:=192) (z:=33713) (w:=34009) s61_62 s62_63
private theorem s60_63 : Sum (candidate 4) 240897 576 102942 := join (a:=240897) (n:=192) (m:=384) (z:=35220) (w:=67722) s60_61 s61_63
private theorem s63_64 : Sum (candidate 4) 241473 192 30829 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 4) 241665 192 26930 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 4) 241473 384 57759 := join (a:=241473) (n:=192) (m:=192) (z:=30829) (w:=26930) s63_64 s64_65
private theorem s65_66 : Sum (candidate 4) 241857 192 26691 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 4) 242049 192 19723 := checked (by decide +kernel)
private theorem s65_67 : Sum (candidate 4) 241857 384 46414 := join (a:=241857) (n:=192) (m:=192) (z:=26691) (w:=19723) s65_66 s66_67
private theorem s63_67 : Sum (candidate 4) 241473 768 104173 := join (a:=241473) (n:=384) (m:=384) (z:=57759) (w:=46414) s63_65 s65_67
private theorem s60_67 : Sum (candidate 4) 240897 1344 207115 := join (a:=240897) (n:=576) (m:=768) (z:=102942) (w:=104173) s60_63 s63_67
private theorem s54_67 : Sum (candidate 4) 239745 2496 474628 := join (a:=239745) (n:=1152) (m:=1344) (z:=267513) (w:=207115) s54_60 s60_67
private theorem s67_68 : Sum (candidate 4) 242241 192 15518 := checked (by decide +kernel)
private theorem s68_69 : Sum (candidate 4) 242433 192 8604 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 4) 242625 192 9585 := checked (by decide +kernel)
private theorem s68_70 : Sum (candidate 4) 242433 384 18189 := join (a:=242433) (n:=192) (m:=192) (z:=8604) (w:=9585) s68_69 s69_70
private theorem s67_70 : Sum (candidate 4) 242241 576 33707 := join (a:=242241) (n:=192) (m:=384) (z:=15518) (w:=18189) s67_68 s68_70
private theorem s70_71 : Sum (candidate 4) 242817 192 13590 := checked (by decide +kernel)
private theorem s71_72 : Sum (candidate 4) 243009 192 19405 := checked (by decide +kernel)
private theorem s70_72 : Sum (candidate 4) 242817 384 32995 := join (a:=242817) (n:=192) (m:=192) (z:=13590) (w:=19405) s70_71 s71_72
private theorem s72_73 : Sum (candidate 4) 243201 192 17136 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 4) 243393 192 13798 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 4) 243201 384 30934 := join (a:=243201) (n:=192) (m:=192) (z:=17136) (w:=13798) s72_73 s73_74
private theorem s70_74 : Sum (candidate 4) 242817 768 63929 := join (a:=242817) (n:=384) (m:=384) (z:=32995) (w:=30934) s70_72 s72_74
private theorem s67_74 : Sum (candidate 4) 242241 1344 97636 := join (a:=242241) (n:=576) (m:=768) (z:=33707) (w:=63929) s67_70 s70_74
private theorem s74_75 : Sum (candidate 4) 243585 192 12732 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 4) 243777 192 11705 := checked (by decide +kernel)
private theorem s76_77 : Sum (candidate 4) 243969 192 12058 := checked (by decide +kernel)
private theorem s75_77 : Sum (candidate 4) 243777 384 23763 := join (a:=243777) (n:=192) (m:=192) (z:=11705) (w:=12058) s75_76 s76_77
private theorem s74_77 : Sum (candidate 4) 243585 576 36495 := join (a:=243585) (n:=192) (m:=384) (z:=12732) (w:=23763) s74_75 s75_77
private theorem s77_78 : Sum (candidate 4) 244161 192 9527 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 4) 244353 192 13098 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 4) 244161 384 22625 := join (a:=244161) (n:=192) (m:=192) (z:=9527) (w:=13098) s77_78 s78_79
private theorem s79_80 : Sum (candidate 4) 244545 192 10582 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 4) 244737 192 16372 := checked (by decide +kernel)
private theorem s79_81 : Sum (candidate 4) 244545 384 26954 := join (a:=244545) (n:=192) (m:=192) (z:=10582) (w:=16372) s79_80 s80_81
private theorem s77_81 : Sum (candidate 4) 244161 768 49579 := join (a:=244161) (n:=384) (m:=384) (z:=22625) (w:=26954) s77_79 s79_81
private theorem s74_81 : Sum (candidate 4) 243585 1344 86074 := join (a:=243585) (n:=576) (m:=768) (z:=36495) (w:=49579) s74_77 s77_81
private theorem s67_81 : Sum (candidate 4) 242241 2688 183710 := join (a:=242241) (n:=1344) (m:=1344) (z:=97636) (w:=86074) s67_74 s74_81
private theorem s54_81 : Sum (candidate 4) 239745 5184 658338 := join (a:=239745) (n:=2496) (m:=2688) (z:=474628) (w:=183710) s54_67 s67_81
private theorem s81_82 : Sum (candidate 4) 244929 192 17581 := checked (by decide +kernel)
private theorem s82_83 : Sum (candidate 4) 245121 192 21396 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 4) 245313 192 25512 := checked (by decide +kernel)
private theorem s82_84 : Sum (candidate 4) 245121 384 46908 := join (a:=245121) (n:=192) (m:=192) (z:=21396) (w:=25512) s82_83 s83_84
private theorem s81_84 : Sum (candidate 4) 244929 576 64489 := join (a:=244929) (n:=192) (m:=384) (z:=17581) (w:=46908) s81_82 s82_84
private theorem s84_85 : Sum (candidate 4) 245505 192 25736 := checked (by decide +kernel)
private theorem s85_86 : Sum (candidate 4) 245697 192 28265 := checked (by decide +kernel)
private theorem s84_86 : Sum (candidate 4) 245505 384 54001 := join (a:=245505) (n:=192) (m:=192) (z:=25736) (w:=28265) s84_85 s85_86
private theorem s86_87 : Sum (candidate 4) 245889 192 28264 := checked (by decide +kernel)
private theorem s87_88 : Sum (candidate 4) 246081 192 34257 := checked (by decide +kernel)
private theorem s86_88 : Sum (candidate 4) 245889 384 62521 := join (a:=245889) (n:=192) (m:=192) (z:=28264) (w:=34257) s86_87 s87_88
private theorem s84_88 : Sum (candidate 4) 245505 768 116522 := join (a:=245505) (n:=384) (m:=384) (z:=54001) (w:=62521) s84_86 s86_88
private theorem s81_88 : Sum (candidate 4) 244929 1344 181011 := join (a:=244929) (n:=576) (m:=768) (z:=64489) (w:=116522) s81_84 s84_88
private theorem s88_89 : Sum (candidate 4) 246273 192 35451 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 4) 246465 192 33507 := checked (by decide +kernel)
private theorem s90_91 : Sum (candidate 4) 246657 192 32248 := checked (by decide +kernel)
private theorem s89_91 : Sum (candidate 4) 246465 384 65755 := join (a:=246465) (n:=192) (m:=192) (z:=33507) (w:=32248) s89_90 s90_91
private theorem s88_91 : Sum (candidate 4) 246273 576 101206 := join (a:=246273) (n:=192) (m:=384) (z:=35451) (w:=65755) s88_89 s89_91
private theorem s91_92 : Sum (candidate 4) 246849 192 32557 := checked (by decide +kernel)
private theorem s92_93 : Sum (candidate 4) 247041 192 36753 := checked (by decide +kernel)
private theorem s91_93 : Sum (candidate 4) 246849 384 69310 := join (a:=246849) (n:=192) (m:=192) (z:=32557) (w:=36753) s91_92 s92_93
private theorem s93_94 : Sum (candidate 4) 247233 192 35354 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 4) 247425 192 28344 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 4) 247233 384 63698 := join (a:=247233) (n:=192) (m:=192) (z:=35354) (w:=28344) s93_94 s94_95
private theorem s91_95 : Sum (candidate 4) 246849 768 133008 := join (a:=246849) (n:=384) (m:=384) (z:=69310) (w:=63698) s91_93 s93_95
private theorem s88_95 : Sum (candidate 4) 246273 1344 234214 := join (a:=246273) (n:=576) (m:=768) (z:=101206) (w:=133008) s88_91 s91_95
private theorem s81_95 : Sum (candidate 4) 244929 2688 415225 := join (a:=244929) (n:=1344) (m:=1344) (z:=181011) (w:=234214) s81_88 s88_95
private theorem s95_96 : Sum (candidate 4) 247617 192 24974 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 4) 247809 192 25521 := checked (by decide +kernel)
private theorem s97_98 : Sum (candidate 4) 248001 192 27497 := checked (by decide +kernel)
private theorem s96_98 : Sum (candidate 4) 247809 384 53018 := join (a:=247809) (n:=192) (m:=192) (z:=25521) (w:=27497) s96_97 s97_98
private theorem s95_98 : Sum (candidate 4) 247617 576 77992 := join (a:=247617) (n:=192) (m:=384) (z:=24974) (w:=53018) s95_96 s96_98
private theorem s98_99 : Sum (candidate 4) 248193 192 27474 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 4) 248385 192 30952 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 4) 248193 384 58426 := join (a:=248193) (n:=192) (m:=192) (z:=27474) (w:=30952) s98_99 s99_100
private theorem s100_101 : Sum (candidate 4) 248577 192 32893 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 4) 248769 192 35140 := checked (by decide +kernel)
private theorem s100_102 : Sum (candidate 4) 248577 384 68033 := join (a:=248577) (n:=192) (m:=192) (z:=32893) (w:=35140) s100_101 s101_102
private theorem s98_102 : Sum (candidate 4) 248193 768 126459 := join (a:=248193) (n:=384) (m:=384) (z:=58426) (w:=68033) s98_100 s100_102
private theorem s95_102 : Sum (candidate 4) 247617 1344 204451 := join (a:=247617) (n:=576) (m:=768) (z:=77992) (w:=126459) s95_98 s98_102
private theorem s102_103 : Sum (candidate 4) 248961 192 36431 := checked (by decide +kernel)
private theorem s103_104 : Sum (candidate 4) 249153 192 39469 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 4) 249345 192 43611 := checked (by decide +kernel)
private theorem s103_105 : Sum (candidate 4) 249153 384 83080 := join (a:=249153) (n:=192) (m:=192) (z:=39469) (w:=43611) s103_104 s104_105
private theorem s102_105 : Sum (candidate 4) 248961 576 119511 := join (a:=248961) (n:=192) (m:=384) (z:=36431) (w:=83080) s102_103 s103_105
private theorem s105_106 : Sum (candidate 4) 249537 192 41526 := checked (by decide +kernel)
private theorem s106_107 : Sum (candidate 4) 249729 192 40149 := checked (by decide +kernel)
private theorem s105_107 : Sum (candidate 4) 249537 384 81675 := join (a:=249537) (n:=192) (m:=192) (z:=41526) (w:=40149) s105_106 s106_107
private theorem s107_108 : Sum (candidate 4) 249921 192 42370 := checked (by decide +kernel)
private theorem s108_109 : Sum (candidate 4) 250113 32 7283 := checked (by decide +kernel)
private theorem s107_109 : Sum (candidate 4) 249921 224 49653 := join (a:=249921) (n:=192) (m:=32) (z:=42370) (w:=7283) s107_108 s108_109
private theorem s105_109 : Sum (candidate 4) 249537 608 131328 := join (a:=249537) (n:=384) (m:=224) (z:=81675) (w:=49653) s105_107 s107_109
private theorem s102_109 : Sum (candidate 4) 248961 1184 250839 := join (a:=248961) (n:=576) (m:=608) (z:=119511) (w:=131328) s102_105 s105_109
private theorem s95_109 : Sum (candidate 4) 247617 2528 455290 := join (a:=247617) (n:=1344) (m:=1184) (z:=204451) (w:=250839) s95_102 s102_109
private theorem s81_109 : Sum (candidate 4) 244929 5216 870515 := join (a:=244929) (n:=2688) (m:=2528) (z:=415225) (w:=455290) s81_95 s95_109
private theorem s54_109 : Sum (candidate 4) 239745 10400 1528853 := join (a:=239745) (n:=5184) (m:=5216) (z:=658338) (w:=870515) s54_81 s81_109
private theorem s0_109 : Sum (candidate 4) 229377 20768 4899308 := join (a:=229377) (n:=10368) (m:=10400) (z:=3370455) (w:=1528853) s0_54 s54_109
public theorem bound : Sum (candidate 4) 229377 20768 4899308 := s0_109
end ButheNumeric.Rect.RectHead4Part07
