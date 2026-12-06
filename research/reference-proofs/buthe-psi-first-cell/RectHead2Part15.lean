module
public import RectOps
namespace ButheNumeric.Rect.RectHead2Part15
private theorem s0_1 : Sum (candidate 2) 491521 192 28436 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 2) 491713 192 29456 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 2) 491521 384 57892 := join (a:=491521) (n:=192) (m:=192) (z:=28436) (w:=29456) s0_1 s1_2
private theorem s2_3 : Sum (candidate 2) 491905 192 27015 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 2) 492097 192 31488 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 2) 492289 192 35088 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 2) 492097 384 66576 := join (a:=492097) (n:=192) (m:=192) (z:=31488) (w:=35088) s3_4 s4_5
private theorem s2_5 : Sum (candidate 2) 491905 576 93591 := join (a:=491905) (n:=192) (m:=384) (z:=27015) (w:=66576) s2_3 s3_5
private theorem s0_5 : Sum (candidate 2) 491521 960 151483 := join (a:=491521) (n:=384) (m:=576) (z:=57892) (w:=93591) s0_2 s2_5
private theorem s5_6 : Sum (candidate 2) 492481 192 36404 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 2) 492673 192 34941 := checked (by decide +kernel)
private theorem s7_8 : Sum (candidate 2) 492865 192 34042 := checked (by decide +kernel)
private theorem s6_8 : Sum (candidate 2) 492673 384 68983 := join (a:=492673) (n:=192) (m:=192) (z:=34941) (w:=34042) s6_7 s7_8
private theorem s5_8 : Sum (candidate 2) 492481 576 105387 := join (a:=492481) (n:=192) (m:=384) (z:=36404) (w:=68983) s5_6 s6_8
private theorem s8_9 : Sum (candidate 2) 493057 192 33337 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 2) 493249 192 32834 := checked (by decide +kernel)
private theorem s10_11 : Sum (candidate 2) 493441 192 32719 := checked (by decide +kernel)
private theorem s9_11 : Sum (candidate 2) 493249 384 65553 := join (a:=493249) (n:=192) (m:=192) (z:=32834) (w:=32719) s9_10 s10_11
private theorem s8_11 : Sum (candidate 2) 493057 576 98890 := join (a:=493057) (n:=192) (m:=384) (z:=33337) (w:=65553) s8_9 s9_11
private theorem s5_11 : Sum (candidate 2) 492481 1152 204277 := join (a:=492481) (n:=576) (m:=576) (z:=105387) (w:=98890) s5_8 s8_11
private theorem s0_11 : Sum (candidate 2) 491521 2112 355760 := join (a:=491521) (n:=960) (m:=1152) (z:=151483) (w:=204277) s0_5 s5_11
private theorem s11_12 : Sum (candidate 2) 493633 192 30939 := checked (by decide +kernel)
private theorem s12_13 : Sum (candidate 2) 493825 192 32193 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 2) 494017 192 36612 := checked (by decide +kernel)
private theorem s12_14 : Sum (candidate 2) 493825 384 68805 := join (a:=493825) (n:=192) (m:=192) (z:=32193) (w:=36612) s12_13 s13_14
private theorem s11_14 : Sum (candidate 2) 493633 576 99744 := join (a:=493633) (n:=192) (m:=384) (z:=30939) (w:=68805) s11_12 s12_14
private theorem s14_15 : Sum (candidate 2) 494209 192 37227 := checked (by decide +kernel)
private theorem s15_16 : Sum (candidate 2) 494401 192 34598 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 2) 494593 192 35820 := checked (by decide +kernel)
private theorem s15_17 : Sum (candidate 2) 494401 384 70418 := join (a:=494401) (n:=192) (m:=192) (z:=34598) (w:=35820) s15_16 s16_17
private theorem s14_17 : Sum (candidate 2) 494209 576 107645 := join (a:=494209) (n:=192) (m:=384) (z:=37227) (w:=70418) s14_15 s15_17
private theorem s11_17 : Sum (candidate 2) 493633 1152 207389 := join (a:=493633) (n:=576) (m:=576) (z:=99744) (w:=107645) s11_14 s14_17
private theorem s17_18 : Sum (candidate 2) 494785 192 33591 := checked (by decide +kernel)
private theorem s18_19 : Sum (candidate 2) 494977 192 27241 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 2) 495169 192 24139 := checked (by decide +kernel)
private theorem s18_20 : Sum (candidate 2) 494977 384 51380 := join (a:=494977) (n:=192) (m:=192) (z:=27241) (w:=24139) s18_19 s19_20
private theorem s17_20 : Sum (candidate 2) 494785 576 84971 := join (a:=494785) (n:=192) (m:=384) (z:=33591) (w:=51380) s17_18 s18_20
private theorem s20_21 : Sum (candidate 2) 495361 192 25588 := checked (by decide +kernel)
private theorem s21_22 : Sum (candidate 2) 495553 192 24210 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 2) 495745 192 25768 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 2) 495553 384 49978 := join (a:=495553) (n:=192) (m:=192) (z:=24210) (w:=25768) s21_22 s22_23
private theorem s20_23 : Sum (candidate 2) 495361 576 75566 := join (a:=495361) (n:=192) (m:=384) (z:=25588) (w:=49978) s20_21 s21_23
private theorem s17_23 : Sum (candidate 2) 494785 1152 160537 := join (a:=494785) (n:=576) (m:=576) (z:=84971) (w:=75566) s17_20 s20_23
private theorem s11_23 : Sum (candidate 2) 493633 2304 367926 := join (a:=493633) (n:=1152) (m:=1152) (z:=207389) (w:=160537) s11_17 s17_23
private theorem s0_23 : Sum (candidate 2) 491521 4416 723686 := join (a:=491521) (n:=2112) (m:=2304) (z:=355760) (w:=367926) s0_11 s11_23
private theorem s23_24 : Sum (candidate 2) 495937 192 27340 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 2) 496129 192 27792 := checked (by decide +kernel)
private theorem s23_25 : Sum (candidate 2) 495937 384 55132 := join (a:=495937) (n:=192) (m:=192) (z:=27340) (w:=27792) s23_24 s24_25
private theorem s25_26 : Sum (candidate 2) 496321 192 26964 := checked (by decide +kernel)
private theorem s26_27 : Sum (candidate 2) 496513 192 27896 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 2) 496705 192 27885 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 2) 496513 384 55781 := join (a:=496513) (n:=192) (m:=192) (z:=27896) (w:=27885) s26_27 s27_28
private theorem s25_28 : Sum (candidate 2) 496321 576 82745 := join (a:=496321) (n:=192) (m:=384) (z:=26964) (w:=55781) s25_26 s26_28
private theorem s23_28 : Sum (candidate 2) 495937 960 137877 := join (a:=495937) (n:=384) (m:=576) (z:=55132) (w:=82745) s23_25 s25_28
private theorem s28_29 : Sum (candidate 2) 496897 192 32083 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 2) 497089 192 32549 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 2) 497281 192 32838 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 2) 497089 384 65387 := join (a:=497089) (n:=192) (m:=192) (z:=32549) (w:=32838) s29_30 s30_31
private theorem s28_31 : Sum (candidate 2) 496897 576 97470 := join (a:=496897) (n:=192) (m:=384) (z:=32083) (w:=65387) s28_29 s29_31
private theorem s31_32 : Sum (candidate 2) 497473 192 34113 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 2) 497665 192 36531 := checked (by decide +kernel)
private theorem s33_34 : Sum (candidate 2) 497857 192 33256 := checked (by decide +kernel)
private theorem s32_34 : Sum (candidate 2) 497665 384 69787 := join (a:=497665) (n:=192) (m:=192) (z:=36531) (w:=33256) s32_33 s33_34
private theorem s31_34 : Sum (candidate 2) 497473 576 103900 := join (a:=497473) (n:=192) (m:=384) (z:=34113) (w:=69787) s31_32 s32_34
private theorem s28_34 : Sum (candidate 2) 496897 1152 201370 := join (a:=496897) (n:=576) (m:=576) (z:=97470) (w:=103900) s28_31 s31_34
private theorem s23_34 : Sum (candidate 2) 495937 2112 339247 := join (a:=495937) (n:=960) (m:=1152) (z:=137877) (w:=201370) s23_28 s28_34
private theorem s34_35 : Sum (candidate 2) 498049 192 38079 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 2) 498241 192 38539 := checked (by decide +kernel)
private theorem s36_37 : Sum (candidate 2) 498433 192 38898 := checked (by decide +kernel)
private theorem s35_37 : Sum (candidate 2) 498241 384 77437 := join (a:=498241) (n:=192) (m:=192) (z:=38539) (w:=38898) s35_36 s36_37
private theorem s34_37 : Sum (candidate 2) 498049 576 115516 := join (a:=498049) (n:=192) (m:=384) (z:=38079) (w:=77437) s34_35 s35_37
private theorem s37_38 : Sum (candidate 2) 498625 192 42817 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 2) 498817 192 43794 := checked (by decide +kernel)
private theorem s39_40 : Sum (candidate 2) 499009 192 43279 := checked (by decide +kernel)
private theorem s38_40 : Sum (candidate 2) 498817 384 87073 := join (a:=498817) (n:=192) (m:=192) (z:=43794) (w:=43279) s38_39 s39_40
private theorem s37_40 : Sum (candidate 2) 498625 576 129890 := join (a:=498625) (n:=192) (m:=384) (z:=42817) (w:=87073) s37_38 s38_40
private theorem s34_40 : Sum (candidate 2) 498049 1152 245406 := join (a:=498049) (n:=576) (m:=576) (z:=115516) (w:=129890) s34_37 s37_40
private theorem s40_41 : Sum (candidate 2) 499201 192 41222 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 2) 499393 192 39702 := checked (by decide +kernel)
private theorem s42_43 : Sum (candidate 2) 499585 192 39508 := checked (by decide +kernel)
private theorem s41_43 : Sum (candidate 2) 499393 384 79210 := join (a:=499393) (n:=192) (m:=192) (z:=39702) (w:=39508) s41_42 s42_43
private theorem s40_43 : Sum (candidate 2) 499201 576 120432 := join (a:=499201) (n:=192) (m:=384) (z:=41222) (w:=79210) s40_41 s41_43
private theorem s43_44 : Sum (candidate 2) 499777 192 42527 := checked (by decide +kernel)
private theorem s44_45 : Sum (candidate 2) 499969 192 41792 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 2) 500161 128 29271 := checked (by decide +kernel)
private theorem s44_46 : Sum (candidate 2) 499969 320 71063 := join (a:=499969) (n:=192) (m:=128) (z:=41792) (w:=29271) s44_45 s45_46
private theorem s43_46 : Sum (candidate 2) 499777 512 113590 := join (a:=499777) (n:=192) (m:=320) (z:=42527) (w:=71063) s43_44 s44_46
private theorem s40_46 : Sum (candidate 2) 499201 1088 234022 := join (a:=499201) (n:=576) (m:=512) (z:=120432) (w:=113590) s40_43 s43_46
private theorem s34_46 : Sum (candidate 2) 498049 2240 479428 := join (a:=498049) (n:=1152) (m:=1088) (z:=245406) (w:=234022) s34_40 s40_46
private theorem s23_46 : Sum (candidate 2) 495937 4352 818675 := join (a:=495937) (n:=2112) (m:=2240) (z:=339247) (w:=479428) s23_34 s34_46
private theorem s0_46 : Sum (candidate 2) 491521 8768 1542361 := join (a:=491521) (n:=4416) (m:=4352) (z:=723686) (w:=818675) s0_23 s23_46
public theorem bound : Sum (candidate 2) 491521 8768 1542361 := s0_46
end ButheNumeric.Rect.RectHead2Part15
