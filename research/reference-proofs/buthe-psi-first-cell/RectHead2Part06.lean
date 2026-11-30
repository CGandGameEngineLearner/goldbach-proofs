module
public import RectOps
namespace ButheNumeric.Rect.RectHead2Part06
private theorem s0_1 : Sum (candidate 2) 196609 192 81104 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 2) 196801 192 76052 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 2) 196609 384 157156 := join (a:=196609) (n:=192) (m:=192) (z:=81104) (w:=76052) s0_1 s1_2
private theorem s2_3 : Sum (candidate 2) 196993 192 86205 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 2) 197185 192 85183 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 2) 197377 192 72601 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 2) 197185 384 157784 := join (a:=197185) (n:=192) (m:=192) (z:=85183) (w:=72601) s3_4 s4_5
private theorem s2_5 : Sum (candidate 2) 196993 576 243989 := join (a:=196993) (n:=192) (m:=384) (z:=86205) (w:=157784) s2_3 s3_5
private theorem s0_5 : Sum (candidate 2) 196609 960 401145 := join (a:=196609) (n:=384) (m:=576) (z:=157156) (w:=243989) s0_2 s2_5
private theorem s5_6 : Sum (candidate 2) 197569 192 65039 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 2) 197761 192 64416 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 2) 197569 384 129455 := join (a:=197569) (n:=192) (m:=192) (z:=65039) (w:=64416) s5_6 s6_7
private theorem s7_8 : Sum (candidate 2) 197953 192 61874 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 2) 198145 192 68701 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 2) 198337 192 65819 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 2) 198145 384 134520 := join (a:=198145) (n:=192) (m:=192) (z:=68701) (w:=65819) s8_9 s9_10
private theorem s7_10 : Sum (candidate 2) 197953 576 196394 := join (a:=197953) (n:=192) (m:=384) (z:=61874) (w:=134520) s7_8 s8_10
private theorem s5_10 : Sum (candidate 2) 197569 960 325849 := join (a:=197569) (n:=384) (m:=576) (z:=129455) (w:=196394) s5_7 s7_10
private theorem s0_10 : Sum (candidate 2) 196609 1920 726994 := join (a:=196609) (n:=960) (m:=960) (z:=401145) (w:=325849) s0_5 s5_10
private theorem s10_11 : Sum (candidate 2) 198529 192 61778 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 2) 198721 192 55187 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 2) 198529 384 116965 := join (a:=198529) (n:=192) (m:=192) (z:=61778) (w:=55187) s10_11 s11_12
private theorem s12_13 : Sum (candidate 2) 198913 192 61805 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 2) 199105 192 68642 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 2) 199297 192 61673 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 2) 199105 384 130315 := join (a:=199105) (n:=192) (m:=192) (z:=68642) (w:=61673) s13_14 s14_15
private theorem s12_15 : Sum (candidate 2) 198913 576 192120 := join (a:=198913) (n:=192) (m:=384) (z:=61805) (w:=130315) s12_13 s13_15
private theorem s10_15 : Sum (candidate 2) 198529 960 309085 := join (a:=198529) (n:=384) (m:=576) (z:=116965) (w:=192120) s10_12 s12_15
private theorem s15_16 : Sum (candidate 2) 199489 192 67859 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 2) 199681 192 66196 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 2) 199873 192 72574 := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 2) 199681 384 138770 := join (a:=199681) (n:=192) (m:=192) (z:=66196) (w:=72574) s16_17 s17_18
private theorem s15_18 : Sum (candidate 2) 199489 576 206629 := join (a:=199489) (n:=192) (m:=384) (z:=67859) (w:=138770) s15_16 s16_18
private theorem s18_19 : Sum (candidate 2) 200065 192 66685 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 2) 200257 192 56798 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 2) 200449 192 57842 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 2) 200257 384 114640 := join (a:=200257) (n:=192) (m:=192) (z:=56798) (w:=57842) s19_20 s20_21
private theorem s18_21 : Sum (candidate 2) 200065 576 181325 := join (a:=200065) (n:=192) (m:=384) (z:=66685) (w:=114640) s18_19 s19_21
private theorem s15_21 : Sum (candidate 2) 199489 1152 387954 := join (a:=199489) (n:=576) (m:=576) (z:=206629) (w:=181325) s15_18 s18_21
private theorem s10_21 : Sum (candidate 2) 198529 2112 697039 := join (a:=198529) (n:=960) (m:=1152) (z:=309085) (w:=387954) s10_15 s15_21
private theorem s0_21 : Sum (candidate 2) 196609 4032 1424033 := join (a:=196609) (n:=1920) (m:=2112) (z:=726994) (w:=697039) s0_10 s10_21
private theorem s21_22 : Sum (candidate 2) 200641 192 52540 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 2) 200833 192 56883 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 2) 200641 384 109423 := join (a:=200641) (n:=192) (m:=192) (z:=52540) (w:=56883) s21_22 s22_23
private theorem s23_24 : Sum (candidate 2) 201025 192 62858 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 2) 201217 192 72001 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 2) 201409 192 75493 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 2) 201217 384 147494 := join (a:=201217) (n:=192) (m:=192) (z:=72001) (w:=75493) s24_25 s25_26
private theorem s23_26 : Sum (candidate 2) 201025 576 210352 := join (a:=201025) (n:=192) (m:=384) (z:=62858) (w:=147494) s23_24 s24_26
private theorem s21_26 : Sum (candidate 2) 200641 960 319775 := join (a:=200641) (n:=384) (m:=576) (z:=109423) (w:=210352) s21_23 s23_26
private theorem s26_27 : Sum (candidate 2) 201601 192 72289 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 2) 201793 192 60486 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 2) 201601 384 132775 := join (a:=201601) (n:=192) (m:=192) (z:=72289) (w:=60486) s26_27 s27_28
private theorem s28_29 : Sum (candidate 2) 201985 192 50768 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 2) 202177 192 53487 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 2) 202369 192 56987 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 2) 202177 384 110474 := join (a:=202177) (n:=192) (m:=192) (z:=53487) (w:=56987) s29_30 s30_31
private theorem s28_31 : Sum (candidate 2) 201985 576 161242 := join (a:=201985) (n:=192) (m:=384) (z:=50768) (w:=110474) s28_29 s29_31
private theorem s26_31 : Sum (candidate 2) 201601 960 294017 := join (a:=201601) (n:=384) (m:=576) (z:=132775) (w:=161242) s26_28 s28_31
private theorem s21_31 : Sum (candidate 2) 200641 1920 613792 := join (a:=200641) (n:=960) (m:=960) (z:=319775) (w:=294017) s21_26 s26_31
private theorem s31_32 : Sum (candidate 2) 202561 192 60134 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 2) 202753 192 62098 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 2) 202561 384 122232 := join (a:=202561) (n:=192) (m:=192) (z:=60134) (w:=62098) s31_32 s32_33
private theorem s33_34 : Sum (candidate 2) 202945 192 59863 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 2) 203137 192 60160 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 2) 203329 192 61460 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 2) 203137 384 121620 := join (a:=203137) (n:=192) (m:=192) (z:=60160) (w:=61460) s34_35 s35_36
private theorem s33_36 : Sum (candidate 2) 202945 576 181483 := join (a:=202945) (n:=192) (m:=384) (z:=59863) (w:=121620) s33_34 s34_36
private theorem s31_36 : Sum (candidate 2) 202561 960 303715 := join (a:=202561) (n:=384) (m:=576) (z:=122232) (w:=181483) s31_33 s33_36
private theorem s36_37 : Sum (candidate 2) 203521 192 65627 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 2) 203713 192 66153 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 2) 203905 192 65714 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 2) 203713 384 131867 := join (a:=203713) (n:=192) (m:=192) (z:=66153) (w:=65714) s37_38 s38_39
private theorem s36_39 : Sum (candidate 2) 203521 576 197494 := join (a:=203521) (n:=192) (m:=384) (z:=65627) (w:=131867) s36_37 s37_39
private theorem s39_40 : Sum (candidate 2) 204097 192 61927 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 2) 204289 192 63324 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 2) 204481 192 69415 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 2) 204289 384 132739 := join (a:=204289) (n:=192) (m:=192) (z:=63324) (w:=69415) s40_41 s41_42
private theorem s39_42 : Sum (candidate 2) 204097 576 194666 := join (a:=204097) (n:=192) (m:=384) (z:=61927) (w:=132739) s39_40 s40_42
private theorem s36_42 : Sum (candidate 2) 203521 1152 392160 := join (a:=203521) (n:=576) (m:=576) (z:=197494) (w:=194666) s36_39 s39_42
private theorem s31_42 : Sum (candidate 2) 202561 2112 695875 := join (a:=202561) (n:=960) (m:=1152) (z:=303715) (w:=392160) s31_36 s36_42
private theorem s21_42 : Sum (candidate 2) 200641 4032 1309667 := join (a:=200641) (n:=1920) (m:=2112) (z:=613792) (w:=695875) s21_31 s31_42
private theorem s0_42 : Sum (candidate 2) 196609 8064 2733700 := join (a:=196609) (n:=4032) (m:=4032) (z:=1424033) (w:=1309667) s0_21 s21_42
private theorem s42_43 : Sum (candidate 2) 204673 192 72439 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 2) 204865 192 77285 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 2) 204673 384 149724 := join (a:=204673) (n:=192) (m:=192) (z:=72439) (w:=77285) s42_43 s43_44
private theorem s44_45 : Sum (candidate 2) 205057 192 72512 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 2) 205249 192 63069 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 2) 205441 192 57486 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 2) 205249 384 120555 := join (a:=205249) (n:=192) (m:=192) (z:=63069) (w:=57486) s45_46 s46_47
private theorem s44_47 : Sum (candidate 2) 205057 576 193067 := join (a:=205057) (n:=192) (m:=384) (z:=72512) (w:=120555) s44_45 s45_47
private theorem s42_47 : Sum (candidate 2) 204673 960 342791 := join (a:=204673) (n:=384) (m:=576) (z:=149724) (w:=193067) s42_44 s44_47
private theorem s47_48 : Sum (candidate 2) 205633 192 56002 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 2) 205825 192 47001 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 2) 205633 384 103003 := join (a:=205633) (n:=192) (m:=192) (z:=56002) (w:=47001) s47_48 s48_49
private theorem s49_50 : Sum (candidate 2) 206017 192 47825 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 2) 206209 192 49330 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 2) 206401 192 50687 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 2) 206209 384 100017 := join (a:=206209) (n:=192) (m:=192) (z:=49330) (w:=50687) s50_51 s51_52
private theorem s49_52 : Sum (candidate 2) 206017 576 147842 := join (a:=206017) (n:=192) (m:=384) (z:=47825) (w:=100017) s49_50 s50_52
private theorem s47_52 : Sum (candidate 2) 205633 960 250845 := join (a:=205633) (n:=384) (m:=576) (z:=103003) (w:=147842) s47_49 s49_52
private theorem s42_52 : Sum (candidate 2) 204673 1920 593636 := join (a:=204673) (n:=960) (m:=960) (z:=342791) (w:=250845) s42_47 s47_52
private theorem s52_53 : Sum (candidate 2) 206593 192 50898 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 2) 206785 192 59106 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 2) 206593 384 110004 := join (a:=206593) (n:=192) (m:=192) (z:=50898) (w:=59106) s52_53 s53_54
private theorem s54_55 : Sum (candidate 2) 206977 192 59297 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 2) 207169 192 61478 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 2) 207361 192 64490 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 2) 207169 384 125968 := join (a:=207169) (n:=192) (m:=192) (z:=61478) (w:=64490) s55_56 s56_57
private theorem s54_57 : Sum (candidate 2) 206977 576 185265 := join (a:=206977) (n:=192) (m:=384) (z:=59297) (w:=125968) s54_55 s55_57
private theorem s52_57 : Sum (candidate 2) 206593 960 295269 := join (a:=206593) (n:=384) (m:=576) (z:=110004) (w:=185265) s52_54 s54_57
private theorem s57_58 : Sum (candidate 2) 207553 192 58945 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 2) 207745 192 57798 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 2) 207937 192 53526 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 2) 207745 384 111324 := join (a:=207745) (n:=192) (m:=192) (z:=57798) (w:=53526) s58_59 s59_60
private theorem s57_60 : Sum (candidate 2) 207553 576 170269 := join (a:=207553) (n:=192) (m:=384) (z:=58945) (w:=111324) s57_58 s58_60
private theorem s60_61 : Sum (candidate 2) 208129 192 50301 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 2) 208321 192 52494 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 2) 208513 192 68696 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 2) 208321 384 121190 := join (a:=208321) (n:=192) (m:=192) (z:=52494) (w:=68696) s61_62 s62_63
private theorem s60_63 : Sum (candidate 2) 208129 576 171491 := join (a:=208129) (n:=192) (m:=384) (z:=50301) (w:=121190) s60_61 s61_63
private theorem s57_63 : Sum (candidate 2) 207553 1152 341760 := join (a:=207553) (n:=576) (m:=576) (z:=170269) (w:=171491) s57_60 s60_63
private theorem s52_63 : Sum (candidate 2) 206593 2112 637029 := join (a:=206593) (n:=960) (m:=1152) (z:=295269) (w:=341760) s52_57 s57_63
private theorem s42_63 : Sum (candidate 2) 204673 4032 1230665 := join (a:=204673) (n:=1920) (m:=2112) (z:=593636) (w:=637029) s42_52 s52_63
private theorem s63_64 : Sum (candidate 2) 208705 192 68315 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 2) 208897 192 62826 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 2) 208705 384 131141 := join (a:=208705) (n:=192) (m:=192) (z:=68315) (w:=62826) s63_64 s64_65
private theorem s65_66 : Sum (candidate 2) 209089 192 59428 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 2) 209281 192 59540 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 2) 209473 192 61531 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 2) 209281 384 121071 := join (a:=209281) (n:=192) (m:=192) (z:=59540) (w:=61531) s66_67 s67_68
private theorem s65_68 : Sum (candidate 2) 209089 576 180499 := join (a:=209089) (n:=192) (m:=384) (z:=59428) (w:=121071) s65_66 s66_68
private theorem s63_68 : Sum (candidate 2) 208705 960 311640 := join (a:=208705) (n:=384) (m:=576) (z:=131141) (w:=180499) s63_65 s65_68
private theorem s68_69 : Sum (candidate 2) 209665 192 59353 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 2) 209857 192 56324 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 2) 210049 192 61793 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 2) 209857 384 118117 := join (a:=209857) (n:=192) (m:=192) (z:=56324) (w:=61793) s69_70 s70_71
private theorem s68_71 : Sum (candidate 2) 209665 576 177470 := join (a:=209665) (n:=192) (m:=384) (z:=59353) (w:=118117) s68_69 s69_71
private theorem s71_72 : Sum (candidate 2) 210241 192 58334 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 2) 210433 192 51082 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 2) 210625 192 49925 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 2) 210433 384 101007 := join (a:=210433) (n:=192) (m:=192) (z:=51082) (w:=49925) s72_73 s73_74
private theorem s71_74 : Sum (candidate 2) 210241 576 159341 := join (a:=210241) (n:=192) (m:=384) (z:=58334) (w:=101007) s71_72 s72_74
private theorem s68_74 : Sum (candidate 2) 209665 1152 336811 := join (a:=209665) (n:=576) (m:=576) (z:=177470) (w:=159341) s68_71 s71_74
private theorem s63_74 : Sum (candidate 2) 208705 2112 648451 := join (a:=208705) (n:=960) (m:=1152) (z:=311640) (w:=336811) s63_68 s68_74
private theorem s74_75 : Sum (candidate 2) 210817 192 54554 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 2) 211009 192 52960 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 2) 210817 384 107514 := join (a:=210817) (n:=192) (m:=192) (z:=54554) (w:=52960) s74_75 s75_76
private theorem s76_77 : Sum (candidate 2) 211201 192 43449 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 2) 211393 192 37876 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 2) 211585 192 37912 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 2) 211393 384 75788 := join (a:=211393) (n:=192) (m:=192) (z:=37876) (w:=37912) s77_78 s78_79
private theorem s76_79 : Sum (candidate 2) 211201 576 119237 := join (a:=211201) (n:=192) (m:=384) (z:=43449) (w:=75788) s76_77 s77_79
private theorem s74_79 : Sum (candidate 2) 210817 960 226751 := join (a:=210817) (n:=384) (m:=576) (z:=107514) (w:=119237) s74_76 s76_79
private theorem s79_80 : Sum (candidate 2) 211777 192 34797 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 2) 211969 192 37512 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 2) 212161 192 34206 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 2) 211969 384 71718 := join (a:=211969) (n:=192) (m:=192) (z:=37512) (w:=34206) s80_81 s81_82
private theorem s79_82 : Sum (candidate 2) 211777 576 106515 := join (a:=211777) (n:=192) (m:=384) (z:=34797) (w:=71718) s79_80 s80_82
private theorem s82_83 : Sum (candidate 2) 212353 192 31565 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 2) 212545 192 24992 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 2) 212737 192 23358 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 2) 212545 384 48350 := join (a:=212545) (n:=192) (m:=192) (z:=24992) (w:=23358) s83_84 s84_85
private theorem s82_85 : Sum (candidate 2) 212353 576 79915 := join (a:=212353) (n:=192) (m:=384) (z:=31565) (w:=48350) s82_83 s83_85
private theorem s79_85 : Sum (candidate 2) 211777 1152 186430 := join (a:=211777) (n:=576) (m:=576) (z:=106515) (w:=79915) s79_82 s82_85
private theorem s74_85 : Sum (candidate 2) 210817 2112 413181 := join (a:=210817) (n:=960) (m:=1152) (z:=226751) (w:=186430) s74_79 s79_85
private theorem s63_85 : Sum (candidate 2) 208705 4224 1061632 := join (a:=208705) (n:=2112) (m:=2112) (z:=648451) (w:=413181) s63_74 s74_85
private theorem s42_85 : Sum (candidate 2) 204673 8256 2292297 := join (a:=204673) (n:=4032) (m:=4224) (z:=1230665) (w:=1061632) s42_63 s63_85
private theorem s0_85 : Sum (candidate 2) 196609 16320 5025997 := join (a:=196609) (n:=8064) (m:=8256) (z:=2733700) (w:=2292297) s0_42 s42_85
private theorem s85_86 : Sum (candidate 2) 212929 192 23577 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 2) 213121 192 15098 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 2) 212929 384 38675 := join (a:=212929) (n:=192) (m:=192) (z:=23577) (w:=15098) s85_86 s86_87
private theorem s87_88 : Sum (candidate 2) 213313 192 12340 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 2) 213505 192 17772 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 2) 213697 192 18059 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 2) 213505 384 35831 := join (a:=213505) (n:=192) (m:=192) (z:=17772) (w:=18059) s88_89 s89_90
private theorem s87_90 : Sum (candidate 2) 213313 576 48171 := join (a:=213313) (n:=192) (m:=384) (z:=12340) (w:=35831) s87_88 s88_90
private theorem s85_90 : Sum (candidate 2) 212929 960 86846 := join (a:=212929) (n:=384) (m:=576) (z:=38675) (w:=48171) s85_87 s87_90
private theorem s90_91 : Sum (candidate 2) 213889 192 11572 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 2) 214081 192 5210 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 2) 213889 384 16782 := join (a:=213889) (n:=192) (m:=192) (z:=11572) (w:=5210) s90_91 s91_92
private theorem s92_93 : Sum (candidate 2) 214273 192 10150 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 2) 214465 192 1954 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 2) 214657 192 3933 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 2) 214465 384 5887 := join (a:=214465) (n:=192) (m:=192) (z:=1954) (w:=3933) s93_94 s94_95
private theorem s92_95 : Sum (candidate 2) 214273 576 16037 := join (a:=214273) (n:=192) (m:=384) (z:=10150) (w:=5887) s92_93 s93_95
private theorem s90_95 : Sum (candidate 2) 213889 960 32819 := join (a:=213889) (n:=384) (m:=576) (z:=16782) (w:=16037) s90_92 s92_95
private theorem s85_95 : Sum (candidate 2) 212929 1920 119665 := join (a:=212929) (n:=960) (m:=960) (z:=86846) (w:=32819) s85_90 s90_95
private theorem s95_96 : Sum (candidate 2) 214849 192 4840 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 2) 215041 192 (-10492) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 2) 214849 384 (-5652) := join (a:=214849) (n:=192) (m:=192) (z:=4840) (w:=(-10492)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 2) 215233 192 (-15542) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 2) 215425 192 (-24708) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 2) 215617 192 (-27476) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 2) 215425 384 (-52184) := join (a:=215425) (n:=192) (m:=192) (z:=(-24708)) (w:=(-27476)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 2) 215233 576 (-67726) := join (a:=215233) (n:=192) (m:=384) (z:=(-15542)) (w:=(-52184)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 2) 214849 960 (-73378) := join (a:=214849) (n:=384) (m:=576) (z:=(-5652)) (w:=(-67726)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 2) 215809 192 (-32073) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 2) 216001 192 (-28404) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 2) 216193 192 (-40942) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 2) 216001 384 (-69346) := join (a:=216001) (n:=192) (m:=192) (z:=(-28404)) (w:=(-40942)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 2) 215809 576 (-101419) := join (a:=215809) (n:=192) (m:=384) (z:=(-32073)) (w:=(-69346)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 2) 216385 192 (-45653) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 2) 216577 192 (-39070) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 2) 216769 192 (-42729) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 2) 216577 384 (-81799) := join (a:=216577) (n:=192) (m:=192) (z:=(-39070)) (w:=(-42729)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 2) 216385 576 (-127452) := join (a:=216385) (n:=192) (m:=384) (z:=(-45653)) (w:=(-81799)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 2) 215809 1152 (-228871) := join (a:=215809) (n:=576) (m:=576) (z:=(-101419)) (w:=(-127452)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 2) 214849 2112 (-302249) := join (a:=214849) (n:=960) (m:=1152) (z:=(-73378)) (w:=(-228871)) s95_100 s100_106
private theorem s85_106 : Sum (candidate 2) 212929 4032 (-182584) := join (a:=212929) (n:=1920) (m:=2112) (z:=119665) (w:=(-302249)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 2) 216961 192 (-44161) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 2) 217153 192 (-44592) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 2) 216961 384 (-88753) := join (a:=216961) (n:=192) (m:=192) (z:=(-44161)) (w:=(-44592)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 2) 217345 192 (-35949) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 2) 217537 192 (-31743) := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 2) 217729 192 (-29972) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 2) 217537 384 (-61715) := join (a:=217537) (n:=192) (m:=192) (z:=(-31743)) (w:=(-29972)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 2) 217345 576 (-97664) := join (a:=217345) (n:=192) (m:=384) (z:=(-35949)) (w:=(-61715)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 2) 216961 960 (-186417) := join (a:=216961) (n:=384) (m:=576) (z:=(-88753)) (w:=(-97664)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 2) 217921 192 (-42670) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 2) 218113 192 (-47755) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 2) 218305 192 (-42996) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 2) 218113 384 (-90751) := join (a:=218113) (n:=192) (m:=192) (z:=(-47755)) (w:=(-42996)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 2) 217921 576 (-133421) := join (a:=217921) (n:=192) (m:=384) (z:=(-42670)) (w:=(-90751)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 2) 218497 192 (-36310) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 2) 218689 192 (-33858) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 2) 218881 192 (-35935) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 2) 218689 384 (-69793) := join (a:=218689) (n:=192) (m:=192) (z:=(-33858)) (w:=(-35935)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 2) 218497 576 (-106103) := join (a:=218497) (n:=192) (m:=384) (z:=(-36310)) (w:=(-69793)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 2) 217921 1152 (-239524) := join (a:=217921) (n:=576) (m:=576) (z:=(-133421)) (w:=(-106103)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 2) 216961 2112 (-425941) := join (a:=216961) (n:=960) (m:=1152) (z:=(-186417)) (w:=(-239524)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 2) 219073 192 (-46659) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 2) 219265 192 (-53234) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 2) 219073 384 (-99893) := join (a:=219073) (n:=192) (m:=192) (z:=(-46659)) (w:=(-53234)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 2) 219457 192 (-52990) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 2) 219649 192 (-50142) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 2) 219841 192 (-48576) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 2) 219649 384 (-98718) := join (a:=219649) (n:=192) (m:=192) (z:=(-50142)) (w:=(-48576)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 2) 219457 576 (-151708) := join (a:=219457) (n:=192) (m:=384) (z:=(-52990)) (w:=(-98718)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 2) 219073 960 (-251601) := join (a:=219073) (n:=384) (m:=576) (z:=(-99893)) (w:=(-151708)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 2) 220033 192 (-42927) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 2) 220225 192 (-38883) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 2) 220417 192 (-34083) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 2) 220225 384 (-72966) := join (a:=220225) (n:=192) (m:=192) (z:=(-38883)) (w:=(-34083)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 2) 220033 576 (-115893) := join (a:=220033) (n:=192) (m:=384) (z:=(-42927)) (w:=(-72966)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 2) 220609 192 (-32746) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 2) 220801 192 (-30319) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 2) 220993 192 (-31283) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 2) 220801 384 (-61602) := join (a:=220801) (n:=192) (m:=192) (z:=(-30319)) (w:=(-31283)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 2) 220609 576 (-94348) := join (a:=220609) (n:=192) (m:=384) (z:=(-32746)) (w:=(-61602)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 2) 220033 1152 (-210241) := join (a:=220033) (n:=576) (m:=576) (z:=(-115893)) (w:=(-94348)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 2) 219073 2112 (-461842) := join (a:=219073) (n:=960) (m:=1152) (z:=(-251601)) (w:=(-210241)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 2) 216961 4224 (-887783) := join (a:=216961) (n:=2112) (m:=2112) (z:=(-425941)) (w:=(-461842)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 2) 212929 8256 (-1070367) := join (a:=212929) (n:=4032) (m:=4224) (z:=(-182584)) (w:=(-887783)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 2) 221185 192 (-31648) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 2) 221377 192 (-37129) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 2) 221185 384 (-68777) := join (a:=221185) (n:=192) (m:=192) (z:=(-31648)) (w:=(-37129)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 2) 221569 192 (-33328) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 2) 221761 192 (-36760) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 2) 221953 192 (-41658) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 2) 221761 384 (-78418) := join (a:=221761) (n:=192) (m:=192) (z:=(-36760)) (w:=(-41658)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 2) 221569 576 (-111746) := join (a:=221569) (n:=192) (m:=384) (z:=(-33328)) (w:=(-78418)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 2) 221185 960 (-180523) := join (a:=221185) (n:=384) (m:=576) (z:=(-68777)) (w:=(-111746)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 2) 222145 192 (-43436) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 2) 222337 192 (-41194) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 2) 222145 384 (-84630) := join (a:=222145) (n:=192) (m:=192) (z:=(-43436)) (w:=(-41194)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 2) 222529 192 (-43855) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 2) 222721 192 (-36526) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 2) 222913 192 (-35239) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 2) 222721 384 (-71765) := join (a:=222721) (n:=192) (m:=192) (z:=(-36526)) (w:=(-35239)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 2) 222529 576 (-115620) := join (a:=222529) (n:=192) (m:=384) (z:=(-43855)) (w:=(-71765)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 2) 222145 960 (-200250) := join (a:=222145) (n:=384) (m:=576) (z:=(-84630)) (w:=(-115620)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 2) 221185 1920 (-380773) := join (a:=221185) (n:=960) (m:=960) (z:=(-180523)) (w:=(-200250)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 2) 223105 192 (-37589) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 2) 223297 192 (-33186) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 2) 223105 384 (-70775) := join (a:=223105) (n:=192) (m:=192) (z:=(-37589)) (w:=(-33186)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 2) 223489 192 (-30971) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 2) 223681 192 (-25997) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 2) 223873 192 (-14057) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 2) 223681 384 (-40054) := join (a:=223681) (n:=192) (m:=192) (z:=(-25997)) (w:=(-14057)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 2) 223489 576 (-71025) := join (a:=223489) (n:=192) (m:=384) (z:=(-30971)) (w:=(-40054)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 2) 223105 960 (-141800) := join (a:=223105) (n:=384) (m:=576) (z:=(-70775)) (w:=(-71025)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 2) 224065 192 (-9731) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 2) 224257 192 (-10872) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 2) 224449 192 (-4561) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 2) 224257 384 (-15433) := join (a:=224257) (n:=192) (m:=192) (z:=(-10872)) (w:=(-4561)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 2) 224065 576 (-25164) := join (a:=224065) (n:=192) (m:=384) (z:=(-9731)) (w:=(-15433)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 2) 224641 192 (-4178) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 2) 224833 192 (-10146) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 2) 225025 192 (-12023) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 2) 224833 384 (-22169) := join (a:=224833) (n:=192) (m:=192) (z:=(-10146)) (w:=(-12023)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 2) 224641 576 (-26347) := join (a:=224641) (n:=192) (m:=384) (z:=(-4178)) (w:=(-22169)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 2) 224065 1152 (-51511) := join (a:=224065) (n:=576) (m:=576) (z:=(-25164)) (w:=(-26347)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 2) 223105 2112 (-193311) := join (a:=223105) (n:=960) (m:=1152) (z:=(-141800)) (w:=(-51511)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 2) 221185 4032 (-574084) := join (a:=221185) (n:=1920) (m:=2112) (z:=(-380773)) (w:=(-193311)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 2) 225217 192 (-13131) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 2) 225409 192 (-24310) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 2) 225217 384 (-37441) := join (a:=225217) (n:=192) (m:=192) (z:=(-13131)) (w:=(-24310)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 2) 225601 192 (-32995) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 2) 225793 192 (-42684) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 2) 225985 192 (-51023) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 2) 225793 384 (-93707) := join (a:=225793) (n:=192) (m:=192) (z:=(-42684)) (w:=(-51023)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 2) 225601 576 (-126702) := join (a:=225601) (n:=192) (m:=384) (z:=(-32995)) (w:=(-93707)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 2) 225217 960 (-164143) := join (a:=225217) (n:=384) (m:=576) (z:=(-37441)) (w:=(-126702)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 2) 226177 192 (-47825) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 2) 226369 192 (-42272) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 2) 226561 192 (-41573) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 2) 226369 384 (-83845) := join (a:=226369) (n:=192) (m:=192) (z:=(-42272)) (w:=(-41573)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 2) 226177 576 (-131670) := join (a:=226177) (n:=192) (m:=384) (z:=(-47825)) (w:=(-83845)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 2) 226753 192 (-45731) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 2) 226945 192 (-46067) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 2) 227137 192 (-47072) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 2) 226945 384 (-93139) := join (a:=226945) (n:=192) (m:=192) (z:=(-46067)) (w:=(-47072)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 2) 226753 576 (-138870) := join (a:=226753) (n:=192) (m:=384) (z:=(-45731)) (w:=(-93139)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 2) 226177 1152 (-270540) := join (a:=226177) (n:=576) (m:=576) (z:=(-131670)) (w:=(-138870)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 2) 225217 2112 (-434683) := join (a:=225217) (n:=960) (m:=1152) (z:=(-164143)) (w:=(-270540)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 2) 227329 192 (-56906) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 2) 227521 192 (-57090) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 2) 227329 384 (-113996) := join (a:=227329) (n:=192) (m:=192) (z:=(-56906)) (w:=(-57090)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 2) 227713 192 (-60194) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 2) 227905 192 (-59141) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 2) 228097 192 (-54699) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 2) 227905 384 (-113840) := join (a:=227905) (n:=192) (m:=192) (z:=(-59141)) (w:=(-54699)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 2) 227713 576 (-174034) := join (a:=227713) (n:=192) (m:=384) (z:=(-60194)) (w:=(-113840)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 2) 227329 960 (-288030) := join (a:=227329) (n:=384) (m:=576) (z:=(-113996)) (w:=(-174034)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 2) 228289 192 (-48071) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 2) 228481 192 (-50943) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 2) 228673 192 (-58794) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 2) 228481 384 (-109737) := join (a:=228481) (n:=192) (m:=192) (z:=(-50943)) (w:=(-58794)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 2) 228289 576 (-157808) := join (a:=228289) (n:=192) (m:=384) (z:=(-48071)) (w:=(-109737)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 2) 228865 192 (-55826) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 2) 229057 192 (-64315) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 2) 229249 128 (-42386) := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 2) 229057 320 (-106701) := join (a:=229057) (n:=192) (m:=128) (z:=(-64315)) (w:=(-42386)) s169_170 s170_171
private theorem s168_171 : Sum (candidate 2) 228865 512 (-162527) := join (a:=228865) (n:=192) (m:=320) (z:=(-55826)) (w:=(-106701)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 2) 228289 1088 (-320335) := join (a:=228289) (n:=576) (m:=512) (z:=(-157808)) (w:=(-162527)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 2) 227329 2048 (-608365) := join (a:=227329) (n:=960) (m:=1088) (z:=(-288030)) (w:=(-320335)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 2) 225217 4160 (-1043048) := join (a:=225217) (n:=2112) (m:=2048) (z:=(-434683)) (w:=(-608365)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 2) 221185 8192 (-1617132) := join (a:=221185) (n:=4032) (m:=4160) (z:=(-574084)) (w:=(-1043048)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 2) 212929 16448 (-2687499) := join (a:=212929) (n:=8256) (m:=8192) (z:=(-1070367)) (w:=(-1617132)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 2) 196609 32768 2338498 := join (a:=196609) (n:=16320) (m:=16448) (z:=5025997) (w:=(-2687499)) s0_85 s85_171
public theorem bound : Sum (candidate 2) 196609 32768 2338498 := s0_171
end ButheNumeric.Rect.RectHead2Part06
