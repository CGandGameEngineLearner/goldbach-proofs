module
public import RectOps
namespace ButheNumeric.Rect.RectHead23Part01
private theorem s0_1 : Sum (candidate 23) 32769 192 (-22563) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 23) 32961 192 (-21080) := checked (by decide +kernel)
private theorem s2_3 : Sum (candidate 23) 33153 192 (-19022) := checked (by decide +kernel)
private theorem s1_3 : Sum (candidate 23) 32961 384 (-40102) := join (a:=32961) (n:=192) (m:=192) (z:=(-21080)) (w:=(-19022)) s1_2 s2_3
private theorem s0_3 : Sum (candidate 23) 32769 576 (-62665) := join (a:=32769) (n:=192) (m:=384) (z:=(-22563)) (w:=(-40102)) s0_1 s1_3
private theorem s3_4 : Sum (candidate 23) 33345 192 (-20638) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 23) 33537 192 (-30263) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 23) 33345 384 (-50901) := join (a:=33345) (n:=192) (m:=192) (z:=(-20638)) (w:=(-30263)) s3_4 s4_5
private theorem s5_6 : Sum (candidate 23) 33729 192 (-36122) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 23) 33921 192 (-25614) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 23) 33729 384 (-61736) := join (a:=33729) (n:=192) (m:=192) (z:=(-36122)) (w:=(-25614)) s5_6 s6_7
private theorem s3_7 : Sum (candidate 23) 33345 768 (-112637) := join (a:=33345) (n:=384) (m:=384) (z:=(-50901)) (w:=(-61736)) s3_5 s5_7
private theorem s0_7 : Sum (candidate 23) 32769 1344 (-175302) := join (a:=32769) (n:=576) (m:=768) (z:=(-62665)) (w:=(-112637)) s0_3 s3_7
private theorem s7_8 : Sum (candidate 23) 34113 192 (-35577) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 23) 34305 192 (-29385) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 23) 34497 192 (-14324) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 23) 34305 384 (-43709) := join (a:=34305) (n:=192) (m:=192) (z:=(-29385)) (w:=(-14324)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 23) 34113 576 (-79286) := join (a:=34113) (n:=192) (m:=384) (z:=(-35577)) (w:=(-43709)) s7_8 s8_10
private theorem s10_11 : Sum (candidate 23) 34689 192 (-3249) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 23) 34881 192 8545 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 23) 34689 384 5296 := join (a:=34689) (n:=192) (m:=192) (z:=(-3249)) (w:=8545) s10_11 s11_12
private theorem s12_13 : Sum (candidate 23) 35073 192 7333 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 23) 35265 192 (-14039) := checked (by decide +kernel)
private theorem s12_14 : Sum (candidate 23) 35073 384 (-6706) := join (a:=35073) (n:=192) (m:=192) (z:=7333) (w:=(-14039)) s12_13 s13_14
private theorem s10_14 : Sum (candidate 23) 34689 768 (-1410) := join (a:=34689) (n:=384) (m:=384) (z:=5296) (w:=(-6706)) s10_12 s12_14
private theorem s7_14 : Sum (candidate 23) 34113 1344 (-80696) := join (a:=34113) (n:=576) (m:=768) (z:=(-79286)) (w:=(-1410)) s7_10 s10_14
private theorem s0_14 : Sum (candidate 23) 32769 2688 (-255998) := join (a:=32769) (n:=1344) (m:=1344) (z:=(-175302)) (w:=(-80696)) s0_7 s7_14
private theorem s14_15 : Sum (candidate 23) 35457 192 (-15119) := checked (by decide +kernel)
private theorem s15_16 : Sum (candidate 23) 35649 192 (-17158) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 23) 35841 192 (-5897) := checked (by decide +kernel)
private theorem s15_17 : Sum (candidate 23) 35649 384 (-23055) := join (a:=35649) (n:=192) (m:=192) (z:=(-17158)) (w:=(-5897)) s15_16 s16_17
private theorem s14_17 : Sum (candidate 23) 35457 576 (-38174) := join (a:=35457) (n:=192) (m:=384) (z:=(-15119)) (w:=(-23055)) s14_15 s15_17
private theorem s17_18 : Sum (candidate 23) 36033 192 (-19278) := checked (by decide +kernel)
private theorem s18_19 : Sum (candidate 23) 36225 192 (-28972) := checked (by decide +kernel)
private theorem s17_19 : Sum (candidate 23) 36033 384 (-48250) := join (a:=36033) (n:=192) (m:=192) (z:=(-19278)) (w:=(-28972)) s17_18 s18_19
private theorem s19_20 : Sum (candidate 23) 36417 192 (-31364) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 23) 36609 192 (-26991) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 23) 36417 384 (-58355) := join (a:=36417) (n:=192) (m:=192) (z:=(-31364)) (w:=(-26991)) s19_20 s20_21
private theorem s17_21 : Sum (candidate 23) 36033 768 (-106605) := join (a:=36033) (n:=384) (m:=384) (z:=(-48250)) (w:=(-58355)) s17_19 s19_21
private theorem s14_21 : Sum (candidate 23) 35457 1344 (-144779) := join (a:=35457) (n:=576) (m:=768) (z:=(-38174)) (w:=(-106605)) s14_17 s17_21
private theorem s21_22 : Sum (candidate 23) 36801 192 (-4344) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 23) 36993 192 (-4620) := checked (by decide +kernel)
private theorem s23_24 : Sum (candidate 23) 37185 192 (-10624) := checked (by decide +kernel)
private theorem s22_24 : Sum (candidate 23) 36993 384 (-15244) := join (a:=36993) (n:=192) (m:=192) (z:=(-4620)) (w:=(-10624)) s22_23 s23_24
private theorem s21_24 : Sum (candidate 23) 36801 576 (-19588) := join (a:=36801) (n:=192) (m:=384) (z:=(-4344)) (w:=(-15244)) s21_22 s22_24
private theorem s24_25 : Sum (candidate 23) 37377 192 5562 := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 23) 37569 192 14480 := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 23) 37377 384 20042 := join (a:=37377) (n:=192) (m:=192) (z:=5562) (w:=14480) s24_25 s25_26
private theorem s26_27 : Sum (candidate 23) 37761 192 10102 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 23) 37953 192 (-253) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 23) 37761 384 9849 := join (a:=37761) (n:=192) (m:=192) (z:=10102) (w:=(-253)) s26_27 s27_28
private theorem s24_28 : Sum (candidate 23) 37377 768 29891 := join (a:=37377) (n:=384) (m:=384) (z:=20042) (w:=9849) s24_26 s26_28
private theorem s21_28 : Sum (candidate 23) 36801 1344 10303 := join (a:=36801) (n:=576) (m:=768) (z:=(-19588)) (w:=29891) s21_24 s24_28
private theorem s14_28 : Sum (candidate 23) 35457 2688 (-134476) := join (a:=35457) (n:=1344) (m:=1344) (z:=(-144779)) (w:=10303) s14_21 s21_28
private theorem s0_28 : Sum (candidate 23) 32769 5376 (-390474) := join (a:=32769) (n:=2688) (m:=2688) (z:=(-255998)) (w:=(-134476)) s0_14 s14_28
private theorem s28_29 : Sum (candidate 23) 38145 192 (-7408) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 23) 38337 192 6996 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 23) 38529 192 10246 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 23) 38337 384 17242 := join (a:=38337) (n:=192) (m:=192) (z:=6996) (w:=10246) s29_30 s30_31
private theorem s28_31 : Sum (candidate 23) 38145 576 9834 := join (a:=38145) (n:=192) (m:=384) (z:=(-7408)) (w:=17242) s28_29 s29_31
private theorem s31_32 : Sum (candidate 23) 38721 192 5180 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 23) 38913 192 (-28) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 23) 38721 384 5152 := join (a:=38721) (n:=192) (m:=192) (z:=5180) (w:=(-28)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 23) 39105 192 21208 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 23) 39297 192 34660 := checked (by decide +kernel)
private theorem s33_35 : Sum (candidate 23) 39105 384 55868 := join (a:=39105) (n:=192) (m:=192) (z:=21208) (w:=34660) s33_34 s34_35
private theorem s31_35 : Sum (candidate 23) 38721 768 61020 := join (a:=38721) (n:=384) (m:=384) (z:=5152) (w:=55868) s31_33 s33_35
private theorem s28_35 : Sum (candidate 23) 38145 1344 70854 := join (a:=38145) (n:=576) (m:=768) (z:=9834) (w:=61020) s28_31 s31_35
private theorem s35_36 : Sum (candidate 23) 39489 192 34685 := checked (by decide +kernel)
private theorem s36_37 : Sum (candidate 23) 39681 192 38878 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 23) 39873 192 53490 := checked (by decide +kernel)
private theorem s36_38 : Sum (candidate 23) 39681 384 92368 := join (a:=39681) (n:=192) (m:=192) (z:=38878) (w:=53490) s36_37 s37_38
private theorem s35_38 : Sum (candidate 23) 39489 576 127053 := join (a:=39489) (n:=192) (m:=384) (z:=34685) (w:=92368) s35_36 s36_38
private theorem s38_39 : Sum (candidate 23) 40065 192 50168 := checked (by decide +kernel)
private theorem s39_40 : Sum (candidate 23) 40257 192 65095 := checked (by decide +kernel)
private theorem s38_40 : Sum (candidate 23) 40065 384 115263 := join (a:=40065) (n:=192) (m:=192) (z:=50168) (w:=65095) s38_39 s39_40
private theorem s40_41 : Sum (candidate 23) 40449 192 67202 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 23) 40641 192 76320 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 23) 40449 384 143522 := join (a:=40449) (n:=192) (m:=192) (z:=67202) (w:=76320) s40_41 s41_42
private theorem s38_42 : Sum (candidate 23) 40065 768 258785 := join (a:=40065) (n:=384) (m:=384) (z:=115263) (w:=143522) s38_40 s40_42
private theorem s35_42 : Sum (candidate 23) 39489 1344 385838 := join (a:=39489) (n:=576) (m:=768) (z:=127053) (w:=258785) s35_38 s38_42
private theorem s28_42 : Sum (candidate 23) 38145 2688 456692 := join (a:=38145) (n:=1344) (m:=1344) (z:=70854) (w:=385838) s28_35 s35_42
private theorem s42_43 : Sum (candidate 23) 40833 192 71821 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 23) 41025 192 67921 := checked (by decide +kernel)
private theorem s44_45 : Sum (candidate 23) 41217 192 64908 := checked (by decide +kernel)
private theorem s43_45 : Sum (candidate 23) 41025 384 132829 := join (a:=41025) (n:=192) (m:=192) (z:=67921) (w:=64908) s43_44 s44_45
private theorem s42_45 : Sum (candidate 23) 40833 576 204650 := join (a:=40833) (n:=192) (m:=384) (z:=71821) (w:=132829) s42_43 s43_45
private theorem s45_46 : Sum (candidate 23) 41409 192 50781 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 23) 41601 192 46448 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 23) 41409 384 97229 := join (a:=41409) (n:=192) (m:=192) (z:=50781) (w:=46448) s45_46 s46_47
private theorem s47_48 : Sum (candidate 23) 41793 192 39519 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 23) 41985 192 23436 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 23) 41793 384 62955 := join (a:=41793) (n:=192) (m:=192) (z:=39519) (w:=23436) s47_48 s48_49
private theorem s45_49 : Sum (candidate 23) 41409 768 160184 := join (a:=41409) (n:=384) (m:=384) (z:=97229) (w:=62955) s45_47 s47_49
private theorem s42_49 : Sum (candidate 23) 40833 1344 364834 := join (a:=40833) (n:=576) (m:=768) (z:=204650) (w:=160184) s42_45 s45_49
private theorem s49_50 : Sum (candidate 23) 42177 192 13953 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 23) 42369 192 11588 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 23) 42561 192 21947 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 23) 42369 384 33535 := join (a:=42369) (n:=192) (m:=192) (z:=11588) (w:=21947) s50_51 s51_52
private theorem s49_52 : Sum (candidate 23) 42177 576 47488 := join (a:=42177) (n:=192) (m:=384) (z:=13953) (w:=33535) s49_50 s50_52
private theorem s52_53 : Sum (candidate 23) 42753 192 32454 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 23) 42945 192 30430 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 23) 42753 384 62884 := join (a:=42753) (n:=192) (m:=192) (z:=32454) (w:=30430) s52_53 s53_54
private theorem s54_55 : Sum (candidate 23) 43137 192 31796 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 23) 43329 175 37778 := checked (by decide +kernel)
private theorem s54_56 : Sum (candidate 23) 43137 367 69574 := join (a:=43137) (n:=192) (m:=175) (z:=31796) (w:=37778) s54_55 s55_56
private theorem s52_56 : Sum (candidate 23) 42753 751 132458 := join (a:=42753) (n:=384) (m:=367) (z:=62884) (w:=69574) s52_54 s54_56
private theorem s49_56 : Sum (candidate 23) 42177 1327 179946 := join (a:=42177) (n:=576) (m:=751) (z:=47488) (w:=132458) s49_52 s52_56
private theorem s42_56 : Sum (candidate 23) 40833 2671 544780 := join (a:=40833) (n:=1344) (m:=1327) (z:=364834) (w:=179946) s42_49 s49_56
private theorem s28_56 : Sum (candidate 23) 38145 5359 1001472 := join (a:=38145) (n:=2688) (m:=2671) (z:=456692) (w:=544780) s28_42 s42_56
private theorem s0_56 : Sum (candidate 23) 32769 10735 610998 := join (a:=32769) (n:=5376) (m:=5359) (z:=(-390474)) (w:=1001472) s0_28 s28_56
public theorem bound : Sum (candidate 23) 32769 10735 610998 := s0_56
end ButheNumeric.Rect.RectHead23Part01
