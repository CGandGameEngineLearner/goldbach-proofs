module
public import RectOps
namespace ButheNumeric.Rect.RectHead3Part06
private theorem s0_1 : Sum (candidate 3) 196609 192 37242 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 3) 196801 192 40960 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 3) 196609 384 78202 := join (a:=196609) (n:=192) (m:=192) (z:=37242) (w:=40960) s0_1 s1_2
private theorem s2_3 : Sum (candidate 3) 196993 192 41687 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 3) 197185 192 42064 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 3) 197377 192 34914 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 3) 197185 384 76978 := join (a:=197185) (n:=192) (m:=192) (z:=42064) (w:=34914) s3_4 s4_5
private theorem s2_5 : Sum (candidate 3) 196993 576 118665 := join (a:=196993) (n:=192) (m:=384) (z:=41687) (w:=76978) s2_3 s3_5
private theorem s0_5 : Sum (candidate 3) 196609 960 196867 := join (a:=196609) (n:=384) (m:=576) (z:=78202) (w:=118665) s0_2 s2_5
private theorem s5_6 : Sum (candidate 3) 197569 192 29114 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 3) 197761 192 31559 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 3) 197569 384 60673 := join (a:=197569) (n:=192) (m:=192) (z:=29114) (w:=31559) s5_6 s6_7
private theorem s7_8 : Sum (candidate 3) 197953 192 29617 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 3) 198145 192 24214 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 3) 198337 192 18194 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 3) 198145 384 42408 := join (a:=198145) (n:=192) (m:=192) (z:=24214) (w:=18194) s8_9 s9_10
private theorem s7_10 : Sum (candidate 3) 197953 576 72025 := join (a:=197953) (n:=192) (m:=384) (z:=29617) (w:=42408) s7_8 s8_10
private theorem s5_10 : Sum (candidate 3) 197569 960 132698 := join (a:=197569) (n:=384) (m:=576) (z:=60673) (w:=72025) s5_7 s7_10
private theorem s0_10 : Sum (candidate 3) 196609 1920 329565 := join (a:=196609) (n:=960) (m:=960) (z:=196867) (w:=132698) s0_5 s5_10
private theorem s10_11 : Sum (candidate 3) 198529 192 19449 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 3) 198721 192 19254 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 3) 198529 384 38703 := join (a:=198529) (n:=192) (m:=192) (z:=19449) (w:=19254) s10_11 s11_12
private theorem s12_13 : Sum (candidate 3) 198913 192 22276 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 3) 199105 192 27082 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 3) 199297 192 26678 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 3) 199105 384 53760 := join (a:=199105) (n:=192) (m:=192) (z:=27082) (w:=26678) s13_14 s14_15
private theorem s12_15 : Sum (candidate 3) 198913 576 76036 := join (a:=198913) (n:=192) (m:=384) (z:=22276) (w:=53760) s12_13 s13_15
private theorem s10_15 : Sum (candidate 3) 198529 960 114739 := join (a:=198529) (n:=384) (m:=576) (z:=38703) (w:=76036) s10_12 s12_15
private theorem s15_16 : Sum (candidate 3) 199489 192 23590 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 3) 199681 192 24988 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 3) 199873 192 32323 := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 3) 199681 384 57311 := join (a:=199681) (n:=192) (m:=192) (z:=24988) (w:=32323) s16_17 s17_18
private theorem s15_18 : Sum (candidate 3) 199489 576 80901 := join (a:=199489) (n:=192) (m:=384) (z:=23590) (w:=57311) s15_16 s16_18
private theorem s18_19 : Sum (candidate 3) 200065 192 36473 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 3) 200257 192 28383 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 3) 200449 192 32469 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 3) 200257 384 60852 := join (a:=200257) (n:=192) (m:=192) (z:=28383) (w:=32469) s19_20 s20_21
private theorem s18_21 : Sum (candidate 3) 200065 576 97325 := join (a:=200065) (n:=192) (m:=384) (z:=36473) (w:=60852) s18_19 s19_21
private theorem s15_21 : Sum (candidate 3) 199489 1152 178226 := join (a:=199489) (n:=576) (m:=576) (z:=80901) (w:=97325) s15_18 s18_21
private theorem s10_21 : Sum (candidate 3) 198529 2112 292965 := join (a:=198529) (n:=960) (m:=1152) (z:=114739) (w:=178226) s10_15 s15_21
private theorem s0_21 : Sum (candidate 3) 196609 4032 622530 := join (a:=196609) (n:=1920) (m:=2112) (z:=329565) (w:=292965) s0_10 s10_21
private theorem s21_22 : Sum (candidate 3) 200641 192 29783 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 3) 200833 192 27907 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 3) 200641 384 57690 := join (a:=200641) (n:=192) (m:=192) (z:=29783) (w:=27907) s21_22 s22_23
private theorem s23_24 : Sum (candidate 3) 201025 192 28831 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 3) 201217 192 35626 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 3) 201409 192 45266 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 3) 201217 384 80892 := join (a:=201217) (n:=192) (m:=192) (z:=35626) (w:=45266) s24_25 s25_26
private theorem s23_26 : Sum (candidate 3) 201025 576 109723 := join (a:=201025) (n:=192) (m:=384) (z:=28831) (w:=80892) s23_24 s24_26
private theorem s21_26 : Sum (candidate 3) 200641 960 167413 := join (a:=200641) (n:=384) (m:=576) (z:=57690) (w:=109723) s21_23 s23_26
private theorem s26_27 : Sum (candidate 3) 201601 192 43255 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 3) 201793 192 39453 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 3) 201601 384 82708 := join (a:=201601) (n:=192) (m:=192) (z:=43255) (w:=39453) s26_27 s27_28
private theorem s28_29 : Sum (candidate 3) 201985 192 39027 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 3) 202177 192 40757 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 3) 202369 192 35926 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 3) 202177 384 76683 := join (a:=202177) (n:=192) (m:=192) (z:=40757) (w:=35926) s29_30 s30_31
private theorem s28_31 : Sum (candidate 3) 201985 576 115710 := join (a:=201985) (n:=192) (m:=384) (z:=39027) (w:=76683) s28_29 s29_31
private theorem s26_31 : Sum (candidate 3) 201601 960 198418 := join (a:=201601) (n:=384) (m:=576) (z:=82708) (w:=115710) s26_28 s28_31
private theorem s21_31 : Sum (candidate 3) 200641 1920 365831 := join (a:=200641) (n:=960) (m:=960) (z:=167413) (w:=198418) s21_26 s26_31
private theorem s31_32 : Sum (candidate 3) 202561 192 34516 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 3) 202753 192 32712 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 3) 202561 384 67228 := join (a:=202561) (n:=192) (m:=192) (z:=34516) (w:=32712) s31_32 s32_33
private theorem s33_34 : Sum (candidate 3) 202945 192 30844 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 3) 203137 192 27938 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 3) 203329 192 14491 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 3) 203137 384 42429 := join (a:=203137) (n:=192) (m:=192) (z:=27938) (w:=14491) s34_35 s35_36
private theorem s33_36 : Sum (candidate 3) 202945 576 73273 := join (a:=202945) (n:=192) (m:=384) (z:=30844) (w:=42429) s33_34 s34_36
private theorem s31_36 : Sum (candidate 3) 202561 960 140501 := join (a:=202561) (n:=384) (m:=576) (z:=67228) (w:=73273) s31_33 s33_36
private theorem s36_37 : Sum (candidate 3) 203521 192 8959 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 3) 203713 192 11109 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 3) 203905 192 15232 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 3) 203713 384 26341 := join (a:=203713) (n:=192) (m:=192) (z:=11109) (w:=15232) s37_38 s38_39
private theorem s36_39 : Sum (candidate 3) 203521 576 35300 := join (a:=203521) (n:=192) (m:=384) (z:=8959) (w:=26341) s36_37 s37_39
private theorem s39_40 : Sum (candidate 3) 204097 192 21946 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 3) 204289 192 27445 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 3) 204481 192 26364 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 3) 204289 384 53809 := join (a:=204289) (n:=192) (m:=192) (z:=27445) (w:=26364) s40_41 s41_42
private theorem s39_42 : Sum (candidate 3) 204097 576 75755 := join (a:=204097) (n:=192) (m:=384) (z:=21946) (w:=53809) s39_40 s40_42
private theorem s36_42 : Sum (candidate 3) 203521 1152 111055 := join (a:=203521) (n:=576) (m:=576) (z:=35300) (w:=75755) s36_39 s39_42
private theorem s31_42 : Sum (candidate 3) 202561 2112 251556 := join (a:=202561) (n:=960) (m:=1152) (z:=140501) (w:=111055) s31_36 s36_42
private theorem s21_42 : Sum (candidate 3) 200641 4032 617387 := join (a:=200641) (n:=1920) (m:=2112) (z:=365831) (w:=251556) s21_31 s31_42
private theorem s0_42 : Sum (candidate 3) 196609 8064 1239917 := join (a:=196609) (n:=4032) (m:=4032) (z:=622530) (w:=617387) s0_21 s21_42
private theorem s42_43 : Sum (candidate 3) 204673 192 27438 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 3) 204865 192 37033 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 3) 204673 384 64471 := join (a:=204673) (n:=192) (m:=192) (z:=27438) (w:=37033) s42_43 s43_44
private theorem s44_45 : Sum (candidate 3) 205057 192 40503 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 3) 205249 192 39253 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 3) 205441 192 38543 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 3) 205249 384 77796 := join (a:=205249) (n:=192) (m:=192) (z:=39253) (w:=38543) s45_46 s46_47
private theorem s44_47 : Sum (candidate 3) 205057 576 118299 := join (a:=205057) (n:=192) (m:=384) (z:=40503) (w:=77796) s44_45 s45_47
private theorem s42_47 : Sum (candidate 3) 204673 960 182770 := join (a:=204673) (n:=384) (m:=576) (z:=64471) (w:=118299) s42_44 s44_47
private theorem s47_48 : Sum (candidate 3) 205633 192 35381 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 3) 205825 192 32218 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 3) 205633 384 67599 := join (a:=205633) (n:=192) (m:=192) (z:=35381) (w:=32218) s47_48 s48_49
private theorem s49_50 : Sum (candidate 3) 206017 192 37184 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 3) 206209 192 39109 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 3) 206401 192 37360 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 3) 206209 384 76469 := join (a:=206209) (n:=192) (m:=192) (z:=39109) (w:=37360) s50_51 s51_52
private theorem s49_52 : Sum (candidate 3) 206017 576 113653 := join (a:=206017) (n:=192) (m:=384) (z:=37184) (w:=76469) s49_50 s50_52
private theorem s47_52 : Sum (candidate 3) 205633 960 181252 := join (a:=205633) (n:=384) (m:=576) (z:=67599) (w:=113653) s47_49 s49_52
private theorem s42_52 : Sum (candidate 3) 204673 1920 364022 := join (a:=204673) (n:=960) (m:=960) (z:=182770) (w:=181252) s42_47 s47_52
private theorem s52_53 : Sum (candidate 3) 206593 192 38510 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 3) 206785 192 36372 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 3) 206593 384 74882 := join (a:=206593) (n:=192) (m:=192) (z:=38510) (w:=36372) s52_53 s53_54
private theorem s54_55 : Sum (candidate 3) 206977 192 29554 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 3) 207169 192 19320 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 3) 207361 192 21748 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 3) 207169 384 41068 := join (a:=207169) (n:=192) (m:=192) (z:=19320) (w:=21748) s55_56 s56_57
private theorem s54_57 : Sum (candidate 3) 206977 576 70622 := join (a:=206977) (n:=192) (m:=384) (z:=29554) (w:=41068) s54_55 s55_57
private theorem s52_57 : Sum (candidate 3) 206593 960 145504 := join (a:=206593) (n:=384) (m:=576) (z:=74882) (w:=70622) s52_54 s54_57
private theorem s57_58 : Sum (candidate 3) 207553 192 24587 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 3) 207745 192 30791 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 3) 207937 192 35065 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 3) 207745 384 65856 := join (a:=207745) (n:=192) (m:=192) (z:=30791) (w:=35065) s58_59 s59_60
private theorem s57_60 : Sum (candidate 3) 207553 576 90443 := join (a:=207553) (n:=192) (m:=384) (z:=24587) (w:=65856) s57_58 s58_60
private theorem s60_61 : Sum (candidate 3) 208129 192 34391 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 3) 208321 192 29159 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 3) 208513 192 30435 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 3) 208321 384 59594 := join (a:=208321) (n:=192) (m:=192) (z:=29159) (w:=30435) s61_62 s62_63
private theorem s60_63 : Sum (candidate 3) 208129 576 93985 := join (a:=208129) (n:=192) (m:=384) (z:=34391) (w:=59594) s60_61 s61_63
private theorem s57_63 : Sum (candidate 3) 207553 1152 184428 := join (a:=207553) (n:=576) (m:=576) (z:=90443) (w:=93985) s57_60 s60_63
private theorem s52_63 : Sum (candidate 3) 206593 2112 329932 := join (a:=206593) (n:=960) (m:=1152) (z:=145504) (w:=184428) s52_57 s57_63
private theorem s42_63 : Sum (candidate 3) 204673 4032 693954 := join (a:=204673) (n:=1920) (m:=2112) (z:=364022) (w:=329932) s42_52 s52_63
private theorem s63_64 : Sum (candidate 3) 208705 192 29716 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 3) 208897 192 34118 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 3) 208705 384 63834 := join (a:=208705) (n:=192) (m:=192) (z:=29716) (w:=34118) s63_64 s64_65
private theorem s65_66 : Sum (candidate 3) 209089 192 35193 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 3) 209281 192 33000 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 3) 209473 192 26425 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 3) 209281 384 59425 := join (a:=209281) (n:=192) (m:=192) (z:=33000) (w:=26425) s66_67 s67_68
private theorem s65_68 : Sum (candidate 3) 209089 576 94618 := join (a:=209089) (n:=192) (m:=384) (z:=35193) (w:=59425) s65_66 s66_68
private theorem s63_68 : Sum (candidate 3) 208705 960 158452 := join (a:=208705) (n:=384) (m:=576) (z:=63834) (w:=94618) s63_65 s65_68
private theorem s68_69 : Sum (candidate 3) 209665 192 29158 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 3) 209857 192 22346 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 3) 210049 192 15945 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 3) 209857 384 38291 := join (a:=209857) (n:=192) (m:=192) (z:=22346) (w:=15945) s69_70 s70_71
private theorem s68_71 : Sum (candidate 3) 209665 576 67449 := join (a:=209665) (n:=192) (m:=384) (z:=29158) (w:=38291) s68_69 s69_71
private theorem s71_72 : Sum (candidate 3) 210241 192 13743 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 3) 210433 192 15920 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 3) 210625 192 18147 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 3) 210433 384 34067 := join (a:=210433) (n:=192) (m:=192) (z:=15920) (w:=18147) s72_73 s73_74
private theorem s71_74 : Sum (candidate 3) 210241 576 47810 := join (a:=210241) (n:=192) (m:=384) (z:=13743) (w:=34067) s71_72 s72_74
private theorem s68_74 : Sum (candidate 3) 209665 1152 115259 := join (a:=209665) (n:=576) (m:=576) (z:=67449) (w:=47810) s68_71 s71_74
private theorem s63_74 : Sum (candidate 3) 208705 2112 273711 := join (a:=208705) (n:=960) (m:=1152) (z:=158452) (w:=115259) s63_68 s68_74
private theorem s74_75 : Sum (candidate 3) 210817 192 14165 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 3) 211009 192 13341 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 3) 210817 384 27506 := join (a:=210817) (n:=192) (m:=192) (z:=14165) (w:=13341) s74_75 s75_76
private theorem s76_77 : Sum (candidate 3) 211201 192 6485 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 3) 211393 192 (-2822) := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 3) 211585 192 (-4252) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 3) 211393 384 (-7074) := join (a:=211393) (n:=192) (m:=192) (z:=(-2822)) (w:=(-4252)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 3) 211201 576 (-589) := join (a:=211201) (n:=192) (m:=384) (z:=6485) (w:=(-7074)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 3) 210817 960 26917 := join (a:=210817) (n:=384) (m:=576) (z:=27506) (w:=(-589)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 3) 211777 192 (-1602) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 3) 211969 192 2704 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 3) 212161 192 5016 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 3) 211969 384 7720 := join (a:=211969) (n:=192) (m:=192) (z:=2704) (w:=5016) s80_81 s81_82
private theorem s79_82 : Sum (candidate 3) 211777 576 6118 := join (a:=211777) (n:=192) (m:=384) (z:=(-1602)) (w:=7720) s79_80 s80_82
private theorem s82_83 : Sum (candidate 3) 212353 192 7442 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 3) 212545 192 (-2389) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 3) 212737 192 (-4485) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 3) 212545 384 (-6874) := join (a:=212545) (n:=192) (m:=192) (z:=(-2389)) (w:=(-4485)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 3) 212353 576 568 := join (a:=212353) (n:=192) (m:=384) (z:=7442) (w:=(-6874)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 3) 211777 1152 6686 := join (a:=211777) (n:=576) (m:=576) (z:=6118) (w:=568) s79_82 s82_85
private theorem s74_85 : Sum (candidate 3) 210817 2112 33603 := join (a:=210817) (n:=960) (m:=1152) (z:=26917) (w:=6686) s74_79 s79_85
private theorem s63_85 : Sum (candidate 3) 208705 4224 307314 := join (a:=208705) (n:=2112) (m:=2112) (z:=273711) (w:=33603) s63_74 s74_85
private theorem s42_85 : Sum (candidate 3) 204673 8256 1001268 := join (a:=204673) (n:=4032) (m:=4224) (z:=693954) (w:=307314) s42_63 s63_85
private theorem s0_85 : Sum (candidate 3) 196609 16320 2241185 := join (a:=196609) (n:=8064) (m:=8256) (z:=1239917) (w:=1001268) s0_42 s42_85
private theorem s85_86 : Sum (candidate 3) 212929 192 969 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 3) 213121 192 879 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 3) 212929 384 1848 := join (a:=212929) (n:=192) (m:=192) (z:=969) (w:=879) s85_86 s86_87
private theorem s87_88 : Sum (candidate 3) 213313 192 (-5598) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 3) 213505 192 (-11226) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 3) 213697 192 (-9790) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 3) 213505 384 (-21016) := join (a:=213505) (n:=192) (m:=192) (z:=(-11226)) (w:=(-9790)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 3) 213313 576 (-26614) := join (a:=213313) (n:=192) (m:=384) (z:=(-5598)) (w:=(-21016)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 3) 212929 960 (-24766) := join (a:=212929) (n:=384) (m:=576) (z:=1848) (w:=(-26614)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 3) 213889 192 (-9849) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 3) 214081 192 (-15121) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 3) 213889 384 (-24970) := join (a:=213889) (n:=192) (m:=192) (z:=(-9849)) (w:=(-15121)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 3) 214273 192 (-11559) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 3) 214465 192 (-18004) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 3) 214657 192 (-13150) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 3) 214465 384 (-31154) := join (a:=214465) (n:=192) (m:=192) (z:=(-18004)) (w:=(-13150)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 3) 214273 576 (-42713) := join (a:=214273) (n:=192) (m:=384) (z:=(-11559)) (w:=(-31154)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 3) 213889 960 (-67683) := join (a:=213889) (n:=384) (m:=576) (z:=(-24970)) (w:=(-42713)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 3) 212929 1920 (-92449) := join (a:=212929) (n:=960) (m:=960) (z:=(-24766)) (w:=(-67683)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 3) 214849 192 (-18837) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 3) 215041 192 (-22640) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 3) 214849 384 (-41477) := join (a:=214849) (n:=192) (m:=192) (z:=(-18837)) (w:=(-22640)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 3) 215233 192 (-20752) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 3) 215425 192 (-24438) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 3) 215617 192 (-23592) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 3) 215425 384 (-48030) := join (a:=215425) (n:=192) (m:=192) (z:=(-24438)) (w:=(-23592)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 3) 215233 576 (-68782) := join (a:=215233) (n:=192) (m:=384) (z:=(-20752)) (w:=(-48030)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 3) 214849 960 (-110259) := join (a:=214849) (n:=384) (m:=576) (z:=(-41477)) (w:=(-68782)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 3) 215809 192 (-25043) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 3) 216001 192 (-24136) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 3) 216193 192 (-29467) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 3) 216001 384 (-53603) := join (a:=216001) (n:=192) (m:=192) (z:=(-24136)) (w:=(-29467)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 3) 215809 576 (-78646) := join (a:=215809) (n:=192) (m:=384) (z:=(-25043)) (w:=(-53603)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 3) 216385 192 (-31029) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 3) 216577 192 (-33452) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 3) 216769 192 (-37084) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 3) 216577 384 (-70536) := join (a:=216577) (n:=192) (m:=192) (z:=(-33452)) (w:=(-37084)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 3) 216385 576 (-101565) := join (a:=216385) (n:=192) (m:=384) (z:=(-31029)) (w:=(-70536)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 3) 215809 1152 (-180211) := join (a:=215809) (n:=576) (m:=576) (z:=(-78646)) (w:=(-101565)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 3) 214849 2112 (-290470) := join (a:=214849) (n:=960) (m:=1152) (z:=(-110259)) (w:=(-180211)) s95_100 s100_106
private theorem s85_106 : Sum (candidate 3) 212929 4032 (-382919) := join (a:=212929) (n:=1920) (m:=2112) (z:=(-92449)) (w:=(-290470)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 3) 216961 192 (-34310) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 3) 217153 192 (-29275) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 3) 216961 384 (-63585) := join (a:=216961) (n:=192) (m:=192) (z:=(-34310)) (w:=(-29275)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 3) 217345 192 (-33295) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 3) 217537 192 (-38611) := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 3) 217729 192 (-42128) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 3) 217537 384 (-80739) := join (a:=217537) (n:=192) (m:=192) (z:=(-38611)) (w:=(-42128)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 3) 217345 576 (-114034) := join (a:=217345) (n:=192) (m:=384) (z:=(-33295)) (w:=(-80739)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 3) 216961 960 (-177619) := join (a:=216961) (n:=384) (m:=576) (z:=(-63585)) (w:=(-114034)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 3) 217921 192 (-45943) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 3) 218113 192 (-46302) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 3) 218305 192 (-52373) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 3) 218113 384 (-98675) := join (a:=218113) (n:=192) (m:=192) (z:=(-46302)) (w:=(-52373)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 3) 217921 576 (-144618) := join (a:=217921) (n:=192) (m:=384) (z:=(-45943)) (w:=(-98675)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 3) 218497 192 (-51497) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 3) 218689 192 (-49596) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 3) 218881 192 (-47169) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 3) 218689 384 (-96765) := join (a:=218689) (n:=192) (m:=192) (z:=(-49596)) (w:=(-47169)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 3) 218497 576 (-148262) := join (a:=218497) (n:=192) (m:=384) (z:=(-51497)) (w:=(-96765)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 3) 217921 1152 (-292880) := join (a:=217921) (n:=576) (m:=576) (z:=(-144618)) (w:=(-148262)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 3) 216961 2112 (-470499) := join (a:=216961) (n:=960) (m:=1152) (z:=(-177619)) (w:=(-292880)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 3) 219073 192 (-53339) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 3) 219265 192 (-56587) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 3) 219073 384 (-109926) := join (a:=219073) (n:=192) (m:=192) (z:=(-53339)) (w:=(-56587)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 3) 219457 192 (-63394) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 3) 219649 192 (-63157) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 3) 219841 192 (-59477) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 3) 219649 384 (-122634) := join (a:=219649) (n:=192) (m:=192) (z:=(-63157)) (w:=(-59477)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 3) 219457 576 (-186028) := join (a:=219457) (n:=192) (m:=384) (z:=(-63394)) (w:=(-122634)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 3) 219073 960 (-295954) := join (a:=219073) (n:=384) (m:=576) (z:=(-109926)) (w:=(-186028)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 3) 220033 192 (-63591) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 3) 220225 192 (-59913) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 3) 220417 192 (-62537) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 3) 220225 384 (-122450) := join (a:=220225) (n:=192) (m:=192) (z:=(-59913)) (w:=(-62537)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 3) 220033 576 (-186041) := join (a:=220033) (n:=192) (m:=384) (z:=(-63591)) (w:=(-122450)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 3) 220609 192 (-65930) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 3) 220801 192 (-62421) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 3) 220993 192 (-59998) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 3) 220801 384 (-122419) := join (a:=220801) (n:=192) (m:=192) (z:=(-62421)) (w:=(-59998)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 3) 220609 576 (-188349) := join (a:=220609) (n:=192) (m:=384) (z:=(-65930)) (w:=(-122419)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 3) 220033 1152 (-374390) := join (a:=220033) (n:=576) (m:=576) (z:=(-186041)) (w:=(-188349)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 3) 219073 2112 (-670344) := join (a:=219073) (n:=960) (m:=1152) (z:=(-295954)) (w:=(-374390)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 3) 216961 4224 (-1140843) := join (a:=216961) (n:=2112) (m:=2112) (z:=(-470499)) (w:=(-670344)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 3) 212929 8256 (-1523762) := join (a:=212929) (n:=4032) (m:=4224) (z:=(-382919)) (w:=(-1140843)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 3) 221185 192 (-57689) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 3) 221377 192 (-54873) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 3) 221185 384 (-112562) := join (a:=221185) (n:=192) (m:=192) (z:=(-57689)) (w:=(-54873)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 3) 221569 192 (-55314) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 3) 221761 192 (-62678) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 3) 221953 192 (-65335) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 3) 221761 384 (-128013) := join (a:=221761) (n:=192) (m:=192) (z:=(-62678)) (w:=(-65335)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 3) 221569 576 (-183327) := join (a:=221569) (n:=192) (m:=384) (z:=(-55314)) (w:=(-128013)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 3) 221185 960 (-295889) := join (a:=221185) (n:=384) (m:=576) (z:=(-112562)) (w:=(-183327)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 3) 222145 192 (-59047) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 3) 222337 192 (-61734) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 3) 222145 384 (-120781) := join (a:=222145) (n:=192) (m:=192) (z:=(-59047)) (w:=(-61734)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 3) 222529 192 (-71514) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 3) 222721 192 (-68343) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 3) 222913 192 (-63643) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 3) 222721 384 (-131986) := join (a:=222721) (n:=192) (m:=192) (z:=(-68343)) (w:=(-63643)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 3) 222529 576 (-203500) := join (a:=222529) (n:=192) (m:=384) (z:=(-71514)) (w:=(-131986)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 3) 222145 960 (-324281) := join (a:=222145) (n:=384) (m:=576) (z:=(-120781)) (w:=(-203500)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 3) 221185 1920 (-620170) := join (a:=221185) (n:=960) (m:=960) (z:=(-295889)) (w:=(-324281)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 3) 223105 192 (-52641) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 3) 223297 192 (-52381) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 3) 223105 384 (-105022) := join (a:=223105) (n:=192) (m:=192) (z:=(-52641)) (w:=(-52381)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 3) 223489 192 (-50976) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 3) 223681 192 (-43957) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 3) 223873 192 (-30004) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 3) 223681 384 (-73961) := join (a:=223681) (n:=192) (m:=192) (z:=(-43957)) (w:=(-30004)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 3) 223489 576 (-124937) := join (a:=223489) (n:=192) (m:=384) (z:=(-50976)) (w:=(-73961)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 3) 223105 960 (-229959) := join (a:=223105) (n:=384) (m:=576) (z:=(-105022)) (w:=(-124937)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 3) 224065 192 (-23309) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 3) 224257 192 (-23461) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 3) 224449 192 (-24437) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 3) 224257 384 (-47898) := join (a:=224257) (n:=192) (m:=192) (z:=(-23461)) (w:=(-24437)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 3) 224065 576 (-71207) := join (a:=224065) (n:=192) (m:=384) (z:=(-23309)) (w:=(-47898)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 3) 224641 192 (-22995) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 3) 224833 192 (-23920) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 3) 225025 192 (-20171) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 3) 224833 384 (-44091) := join (a:=224833) (n:=192) (m:=192) (z:=(-23920)) (w:=(-20171)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 3) 224641 576 (-67086) := join (a:=224641) (n:=192) (m:=384) (z:=(-22995)) (w:=(-44091)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 3) 224065 1152 (-138293) := join (a:=224065) (n:=576) (m:=576) (z:=(-71207)) (w:=(-67086)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 3) 223105 2112 (-368252) := join (a:=223105) (n:=960) (m:=1152) (z:=(-229959)) (w:=(-138293)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 3) 221185 4032 (-988422) := join (a:=221185) (n:=1920) (m:=2112) (z:=(-620170)) (w:=(-368252)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 3) 225217 192 (-14096) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 3) 225409 192 (-13690) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 3) 225217 384 (-27786) := join (a:=225217) (n:=192) (m:=192) (z:=(-14096)) (w:=(-13690)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 3) 225601 192 (-7273) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 3) 225793 192 (-7367) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 3) 225985 192 (-13116) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 3) 225793 384 (-20483) := join (a:=225793) (n:=192) (m:=192) (z:=(-7367)) (w:=(-13116)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 3) 225601 576 (-27756) := join (a:=225601) (n:=192) (m:=384) (z:=(-7273)) (w:=(-20483)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 3) 225217 960 (-55542) := join (a:=225217) (n:=384) (m:=576) (z:=(-27786)) (w:=(-27756)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 3) 226177 192 (-9524) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 3) 226369 192 146 := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 3) 226561 192 (-5377) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 3) 226369 384 (-5231) := join (a:=226369) (n:=192) (m:=192) (z:=146) (w:=(-5377)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 3) 226177 576 (-14755) := join (a:=226177) (n:=192) (m:=384) (z:=(-9524)) (w:=(-5231)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 3) 226753 192 (-13273) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 3) 226945 192 (-14196) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 3) 227137 192 (-16902) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 3) 226945 384 (-31098) := join (a:=226945) (n:=192) (m:=192) (z:=(-14196)) (w:=(-16902)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 3) 226753 576 (-44371) := join (a:=226753) (n:=192) (m:=384) (z:=(-13273)) (w:=(-31098)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 3) 226177 1152 (-59126) := join (a:=226177) (n:=576) (m:=576) (z:=(-14755)) (w:=(-44371)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 3) 225217 2112 (-114668) := join (a:=225217) (n:=960) (m:=1152) (z:=(-55542)) (w:=(-59126)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 3) 227329 192 (-14523) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 3) 227521 192 (-12846) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 3) 227329 384 (-27369) := join (a:=227329) (n:=192) (m:=192) (z:=(-14523)) (w:=(-12846)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 3) 227713 192 (-15881) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 3) 227905 192 (-16907) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 3) 228097 192 (-11504) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 3) 227905 384 (-28411) := join (a:=227905) (n:=192) (m:=192) (z:=(-16907)) (w:=(-11504)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 3) 227713 576 (-44292) := join (a:=227713) (n:=192) (m:=384) (z:=(-15881)) (w:=(-28411)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 3) 227329 960 (-71661) := join (a:=227329) (n:=384) (m:=576) (z:=(-27369)) (w:=(-44292)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 3) 228289 192 (-12926) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 3) 228481 192 (-18503) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 3) 228673 192 (-23721) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 3) 228481 384 (-42224) := join (a:=228481) (n:=192) (m:=192) (z:=(-18503)) (w:=(-23721)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 3) 228289 576 (-55150) := join (a:=228289) (n:=192) (m:=384) (z:=(-12926)) (w:=(-42224)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 3) 228865 192 (-18784) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 3) 229057 192 (-8570) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 3) 229249 128 (-2494) := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 3) 229057 320 (-11064) := join (a:=229057) (n:=192) (m:=128) (z:=(-8570)) (w:=(-2494)) s169_170 s170_171
private theorem s168_171 : Sum (candidate 3) 228865 512 (-29848) := join (a:=228865) (n:=192) (m:=320) (z:=(-18784)) (w:=(-11064)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 3) 228289 1088 (-84998) := join (a:=228289) (n:=576) (m:=512) (z:=(-55150)) (w:=(-29848)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 3) 227329 2048 (-156659) := join (a:=227329) (n:=960) (m:=1088) (z:=(-71661)) (w:=(-84998)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 3) 225217 4160 (-271327) := join (a:=225217) (n:=2112) (m:=2048) (z:=(-114668)) (w:=(-156659)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 3) 221185 8192 (-1259749) := join (a:=221185) (n:=4032) (m:=4160) (z:=(-988422)) (w:=(-271327)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 3) 212929 16448 (-2783511) := join (a:=212929) (n:=8256) (m:=8192) (z:=(-1523762)) (w:=(-1259749)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 3) 196609 32768 (-542326) := join (a:=196609) (n:=16320) (m:=16448) (z:=2241185) (w:=(-2783511)) s0_85 s85_171
public theorem bound : Sum (candidate 3) 196609 32768 (-542326) := s0_171
end ButheNumeric.Rect.RectHead3Part06
