module
public import RectOps
namespace ButheNumeric.Rect.RectHead13Part02
private theorem s0_1 : Sum (candidate 13) 65537 192 (-6427) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 13) 65729 192 (-10428) := checked (by decide +kernel)
private theorem s2_3 : Sum (candidate 13) 65921 192 (-11183) := checked (by decide +kernel)
private theorem s1_3 : Sum (candidate 13) 65729 384 (-21611) := join (a:=65729) (n:=192) (m:=192) (z:=(-10428)) (w:=(-11183)) s1_2 s2_3
private theorem s0_3 : Sum (candidate 13) 65537 576 (-28038) := join (a:=65537) (n:=192) (m:=384) (z:=(-6427)) (w:=(-21611)) s0_1 s1_3
private theorem s3_4 : Sum (candidate 13) 66113 192 (-502) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 13) 66305 192 11424 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 13) 66113 384 10922 := join (a:=66113) (n:=192) (m:=192) (z:=(-502)) (w:=11424) s3_4 s4_5
private theorem s5_6 : Sum (candidate 13) 66497 192 15331 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 13) 66689 192 12025 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 13) 66497 384 27356 := join (a:=66497) (n:=192) (m:=192) (z:=15331) (w:=12025) s5_6 s6_7
private theorem s3_7 : Sum (candidate 13) 66113 768 38278 := join (a:=66113) (n:=384) (m:=384) (z:=10922) (w:=27356) s3_5 s5_7
private theorem s0_7 : Sum (candidate 13) 65537 1344 10240 := join (a:=65537) (n:=576) (m:=768) (z:=(-28038)) (w:=38278) s0_3 s3_7
private theorem s7_8 : Sum (candidate 13) 66881 192 9544 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 13) 67073 192 6278 := checked (by decide +kernel)
private theorem s7_9 : Sum (candidate 13) 66881 384 15822 := join (a:=66881) (n:=192) (m:=192) (z:=9544) (w:=6278) s7_8 s8_9
private theorem s9_10 : Sum (candidate 13) 67265 192 (-1459) := checked (by decide +kernel)
private theorem s10_11 : Sum (candidate 13) 67457 192 (-7211) := checked (by decide +kernel)
private theorem s9_11 : Sum (candidate 13) 67265 384 (-8670) := join (a:=67265) (n:=192) (m:=192) (z:=(-1459)) (w:=(-7211)) s9_10 s10_11
private theorem s7_11 : Sum (candidate 13) 66881 768 7152 := join (a:=66881) (n:=384) (m:=384) (z:=15822) (w:=(-8670)) s7_9 s9_11
private theorem s11_12 : Sum (candidate 13) 67649 192 (-6614) := checked (by decide +kernel)
private theorem s12_13 : Sum (candidate 13) 67841 192 4564 := checked (by decide +kernel)
private theorem s11_13 : Sum (candidate 13) 67649 384 (-2050) := join (a:=67649) (n:=192) (m:=192) (z:=(-6614)) (w:=4564) s11_12 s12_13
private theorem s13_14 : Sum (candidate 13) 68033 192 11691 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 13) 68225 192 11068 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 13) 68033 384 22759 := join (a:=68033) (n:=192) (m:=192) (z:=11691) (w:=11068) s13_14 s14_15
private theorem s11_15 : Sum (candidate 13) 67649 768 20709 := join (a:=67649) (n:=384) (m:=384) (z:=(-2050)) (w:=22759) s11_13 s13_15
private theorem s7_15 : Sum (candidate 13) 66881 1536 27861 := join (a:=66881) (n:=768) (m:=768) (z:=7152) (w:=20709) s7_11 s11_15
private theorem s0_15 : Sum (candidate 13) 65537 2880 38101 := join (a:=65537) (n:=1344) (m:=1536) (z:=10240) (w:=27861) s0_7 s7_15
private theorem s15_16 : Sum (candidate 13) 68417 192 8077 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 13) 68609 192 4980 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 13) 68801 192 (-4291) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 13) 68609 384 689 := join (a:=68609) (n:=192) (m:=192) (z:=4980) (w:=(-4291)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 13) 68417 576 8766 := join (a:=68417) (n:=192) (m:=384) (z:=8077) (w:=689) s15_16 s16_18
private theorem s18_19 : Sum (candidate 13) 68993 192 3715 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 13) 69185 192 16751 := checked (by decide +kernel)
private theorem s18_20 : Sum (candidate 13) 68993 384 20466 := join (a:=68993) (n:=192) (m:=192) (z:=3715) (w:=16751) s18_19 s19_20
private theorem s20_21 : Sum (candidate 13) 69377 192 27274 := checked (by decide +kernel)
private theorem s21_22 : Sum (candidate 13) 69569 192 33454 := checked (by decide +kernel)
private theorem s20_22 : Sum (candidate 13) 69377 384 60728 := join (a:=69377) (n:=192) (m:=192) (z:=27274) (w:=33454) s20_21 s21_22
private theorem s18_22 : Sum (candidate 13) 68993 768 81194 := join (a:=68993) (n:=384) (m:=384) (z:=20466) (w:=60728) s18_20 s20_22
private theorem s15_22 : Sum (candidate 13) 68417 1344 89960 := join (a:=68417) (n:=576) (m:=768) (z:=8766) (w:=81194) s15_18 s18_22
private theorem s22_23 : Sum (candidate 13) 69761 192 38692 := checked (by decide +kernel)
private theorem s23_24 : Sum (candidate 13) 69953 192 36132 := checked (by decide +kernel)
private theorem s22_24 : Sum (candidate 13) 69761 384 74824 := join (a:=69761) (n:=192) (m:=192) (z:=38692) (w:=36132) s22_23 s23_24
private theorem s24_25 : Sum (candidate 13) 70145 192 28590 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 13) 70337 192 43918 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 13) 70145 384 72508 := join (a:=70145) (n:=192) (m:=192) (z:=28590) (w:=43918) s24_25 s25_26
private theorem s22_26 : Sum (candidate 13) 69761 768 147332 := join (a:=69761) (n:=384) (m:=384) (z:=74824) (w:=72508) s22_24 s24_26
private theorem s26_27 : Sum (candidate 13) 70529 192 53239 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 13) 70721 192 53547 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 13) 70529 384 106786 := join (a:=70529) (n:=192) (m:=192) (z:=53239) (w:=53547) s26_27 s27_28
private theorem s28_29 : Sum (candidate 13) 70913 192 48071 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 13) 71105 192 56375 := checked (by decide +kernel)
private theorem s28_30 : Sum (candidate 13) 70913 384 104446 := join (a:=70913) (n:=192) (m:=192) (z:=48071) (w:=56375) s28_29 s29_30
private theorem s26_30 : Sum (candidate 13) 70529 768 211232 := join (a:=70529) (n:=384) (m:=384) (z:=106786) (w:=104446) s26_28 s28_30
private theorem s22_30 : Sum (candidate 13) 69761 1536 358564 := join (a:=69761) (n:=768) (m:=768) (z:=147332) (w:=211232) s22_26 s26_30
private theorem s15_30 : Sum (candidate 13) 68417 2880 448524 := join (a:=68417) (n:=1344) (m:=1536) (z:=89960) (w:=358564) s15_22 s22_30
private theorem s0_30 : Sum (candidate 13) 65537 5760 486625 := join (a:=65537) (n:=2880) (m:=2880) (z:=38101) (w:=448524) s0_15 s15_30
private theorem s30_31 : Sum (candidate 13) 71297 192 66707 := checked (by decide +kernel)
private theorem s31_32 : Sum (candidate 13) 71489 192 68379 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 13) 71681 192 64580 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 13) 71489 384 132959 := join (a:=71489) (n:=192) (m:=192) (z:=68379) (w:=64580) s31_32 s32_33
private theorem s30_33 : Sum (candidate 13) 71297 576 199666 := join (a:=71297) (n:=192) (m:=384) (z:=66707) (w:=132959) s30_31 s31_33
private theorem s33_34 : Sum (candidate 13) 71873 192 72611 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 13) 72065 192 78822 := checked (by decide +kernel)
private theorem s33_35 : Sum (candidate 13) 71873 384 151433 := join (a:=71873) (n:=192) (m:=192) (z:=72611) (w:=78822) s33_34 s34_35
private theorem s35_36 : Sum (candidate 13) 72257 192 74314 := checked (by decide +kernel)
private theorem s36_37 : Sum (candidate 13) 72449 192 67335 := checked (by decide +kernel)
private theorem s35_37 : Sum (candidate 13) 72257 384 141649 := join (a:=72257) (n:=192) (m:=192) (z:=74314) (w:=67335) s35_36 s36_37
private theorem s33_37 : Sum (candidate 13) 71873 768 293082 := join (a:=71873) (n:=384) (m:=384) (z:=151433) (w:=141649) s33_35 s35_37
private theorem s30_37 : Sum (candidate 13) 71297 1344 492748 := join (a:=71297) (n:=576) (m:=768) (z:=199666) (w:=293082) s30_33 s33_37
private theorem s37_38 : Sum (candidate 13) 72641 192 67273 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 13) 72833 192 70835 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 13) 72641 384 138108 := join (a:=72641) (n:=192) (m:=192) (z:=67273) (w:=70835) s37_38 s38_39
private theorem s39_40 : Sum (candidate 13) 73025 192 64121 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 13) 73217 192 51447 := checked (by decide +kernel)
private theorem s39_41 : Sum (candidate 13) 73025 384 115568 := join (a:=73025) (n:=192) (m:=192) (z:=64121) (w:=51447) s39_40 s40_41
private theorem s37_41 : Sum (candidate 13) 72641 768 253676 := join (a:=72641) (n:=384) (m:=384) (z:=138108) (w:=115568) s37_39 s39_41
private theorem s41_42 : Sum (candidate 13) 73409 192 50924 := checked (by decide +kernel)
private theorem s42_43 : Sum (candidate 13) 73601 192 46964 := checked (by decide +kernel)
private theorem s41_43 : Sum (candidate 13) 73409 384 97888 := join (a:=73409) (n:=192) (m:=192) (z:=50924) (w:=46964) s41_42 s42_43
private theorem s43_44 : Sum (candidate 13) 73793 192 46526 := checked (by decide +kernel)
private theorem s44_45 : Sum (candidate 13) 73985 192 40446 := checked (by decide +kernel)
private theorem s43_45 : Sum (candidate 13) 73793 384 86972 := join (a:=73793) (n:=192) (m:=192) (z:=46526) (w:=40446) s43_44 s44_45
private theorem s41_45 : Sum (candidate 13) 73409 768 184860 := join (a:=73409) (n:=384) (m:=384) (z:=97888) (w:=86972) s41_43 s43_45
private theorem s37_45 : Sum (candidate 13) 72641 1536 438536 := join (a:=72641) (n:=768) (m:=768) (z:=253676) (w:=184860) s37_41 s41_45
private theorem s30_45 : Sum (candidate 13) 71297 2880 931284 := join (a:=71297) (n:=1344) (m:=1536) (z:=492748) (w:=438536) s30_37 s37_45
private theorem s45_46 : Sum (candidate 13) 74177 192 32513 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 13) 74369 192 23366 := checked (by decide +kernel)
private theorem s47_48 : Sum (candidate 13) 74561 192 10902 := checked (by decide +kernel)
private theorem s46_48 : Sum (candidate 13) 74369 384 34268 := join (a:=74369) (n:=192) (m:=192) (z:=23366) (w:=10902) s46_47 s47_48
private theorem s45_48 : Sum (candidate 13) 74177 576 66781 := join (a:=74177) (n:=192) (m:=384) (z:=32513) (w:=34268) s45_46 s46_48
private theorem s48_49 : Sum (candidate 13) 74753 192 16694 := checked (by decide +kernel)
private theorem s49_50 : Sum (candidate 13) 74945 192 12030 := checked (by decide +kernel)
private theorem s48_50 : Sum (candidate 13) 74753 384 28724 := join (a:=74753) (n:=192) (m:=192) (z:=16694) (w:=12030) s48_49 s49_50
private theorem s50_51 : Sum (candidate 13) 75137 192 11512 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 13) 75329 192 20317 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 13) 75137 384 31829 := join (a:=75137) (n:=192) (m:=192) (z:=11512) (w:=20317) s50_51 s51_52
private theorem s48_52 : Sum (candidate 13) 74753 768 60553 := join (a:=74753) (n:=384) (m:=384) (z:=28724) (w:=31829) s48_50 s50_52
private theorem s45_52 : Sum (candidate 13) 74177 1344 127334 := join (a:=74177) (n:=576) (m:=768) (z:=66781) (w:=60553) s45_48 s48_52
private theorem s52_53 : Sum (candidate 13) 75521 192 27375 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 13) 75713 192 34202 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 13) 75521 384 61577 := join (a:=75521) (n:=192) (m:=192) (z:=27375) (w:=34202) s52_53 s53_54
private theorem s54_55 : Sum (candidate 13) 75905 192 33988 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 13) 76097 192 27993 := checked (by decide +kernel)
private theorem s54_56 : Sum (candidate 13) 75905 384 61981 := join (a:=75905) (n:=192) (m:=192) (z:=33988) (w:=27993) s54_55 s55_56
private theorem s52_56 : Sum (candidate 13) 75521 768 123558 := join (a:=75521) (n:=384) (m:=384) (z:=61577) (w:=61981) s52_54 s54_56
private theorem s56_57 : Sum (candidate 13) 76289 192 28373 := checked (by decide +kernel)
private theorem s57_58 : Sum (candidate 13) 76481 192 34996 := checked (by decide +kernel)
private theorem s56_58 : Sum (candidate 13) 76289 384 63369 := join (a:=76289) (n:=192) (m:=192) (z:=28373) (w:=34996) s56_57 s57_58
private theorem s58_59 : Sum (candidate 13) 76673 192 41415 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 13) 76865 103 22469 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 13) 76673 295 63884 := join (a:=76673) (n:=192) (m:=103) (z:=41415) (w:=22469) s58_59 s59_60
private theorem s56_60 : Sum (candidate 13) 76289 679 127253 := join (a:=76289) (n:=384) (m:=295) (z:=63369) (w:=63884) s56_58 s58_60
private theorem s52_60 : Sum (candidate 13) 75521 1447 250811 := join (a:=75521) (n:=768) (m:=679) (z:=123558) (w:=127253) s52_56 s56_60
private theorem s45_60 : Sum (candidate 13) 74177 2791 378145 := join (a:=74177) (n:=1344) (m:=1447) (z:=127334) (w:=250811) s45_52 s52_60
private theorem s30_60 : Sum (candidate 13) 71297 5671 1309429 := join (a:=71297) (n:=2880) (m:=2791) (z:=931284) (w:=378145) s30_45 s45_60
private theorem s0_60 : Sum (candidate 13) 65537 11431 1796054 := join (a:=65537) (n:=5760) (m:=5671) (z:=486625) (w:=1309429) s0_30 s30_60
public theorem bound : Sum (candidate 13) 65537 11431 1796054 := s0_60
end ButheNumeric.Rect.RectHead13Part02
