module
public import RectOps
namespace ButheNumeric.Rect.RectHead7Part04
private theorem s0_1 : Sum (candidate 7) 131073 192 53461 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 7) 131265 192 55382 := checked (by decide +kernel)
private theorem s2_3 : Sum (candidate 7) 131457 192 52570 := checked (by decide +kernel)
private theorem s1_3 : Sum (candidate 7) 131265 384 107952 := join (a:=131265) (n:=192) (m:=192) (z:=55382) (w:=52570) s1_2 s2_3
private theorem s0_3 : Sum (candidate 7) 131073 576 161413 := join (a:=131073) (n:=192) (m:=384) (z:=53461) (w:=107952) s0_1 s1_3
private theorem s3_4 : Sum (candidate 7) 131649 192 51705 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 7) 131841 192 45561 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 7) 131649 384 97266 := join (a:=131649) (n:=192) (m:=192) (z:=51705) (w:=45561) s3_4 s4_5
private theorem s5_6 : Sum (candidate 7) 132033 192 51778 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 7) 132225 192 60516 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 7) 132033 384 112294 := join (a:=132033) (n:=192) (m:=192) (z:=51778) (w:=60516) s5_6 s6_7
private theorem s3_7 : Sum (candidate 7) 131649 768 209560 := join (a:=131649) (n:=384) (m:=384) (z:=97266) (w:=112294) s3_5 s5_7
private theorem s0_7 : Sum (candidate 7) 131073 1344 370973 := join (a:=131073) (n:=576) (m:=768) (z:=161413) (w:=209560) s0_3 s3_7
private theorem s7_8 : Sum (candidate 7) 132417 192 67443 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 7) 132609 192 65110 := checked (by decide +kernel)
private theorem s7_9 : Sum (candidate 7) 132417 384 132553 := join (a:=132417) (n:=192) (m:=192) (z:=67443) (w:=65110) s7_8 s8_9
private theorem s9_10 : Sum (candidate 7) 132801 192 69084 := checked (by decide +kernel)
private theorem s10_11 : Sum (candidate 7) 132993 192 67642 := checked (by decide +kernel)
private theorem s9_11 : Sum (candidate 7) 132801 384 136726 := join (a:=132801) (n:=192) (m:=192) (z:=69084) (w:=67642) s9_10 s10_11
private theorem s7_11 : Sum (candidate 7) 132417 768 269279 := join (a:=132417) (n:=384) (m:=384) (z:=132553) (w:=136726) s7_9 s9_11
private theorem s11_12 : Sum (candidate 7) 133185 192 63826 := checked (by decide +kernel)
private theorem s12_13 : Sum (candidate 7) 133377 192 67534 := checked (by decide +kernel)
private theorem s11_13 : Sum (candidate 7) 133185 384 131360 := join (a:=133185) (n:=192) (m:=192) (z:=63826) (w:=67534) s11_12 s12_13
private theorem s13_14 : Sum (candidate 7) 133569 192 73363 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 7) 133761 192 78055 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 7) 133569 384 151418 := join (a:=133569) (n:=192) (m:=192) (z:=73363) (w:=78055) s13_14 s14_15
private theorem s11_15 : Sum (candidate 7) 133185 768 282778 := join (a:=133185) (n:=384) (m:=384) (z:=131360) (w:=151418) s11_13 s13_15
private theorem s7_15 : Sum (candidate 7) 132417 1536 552057 := join (a:=132417) (n:=768) (m:=768) (z:=269279) (w:=282778) s7_11 s11_15
private theorem s0_15 : Sum (candidate 7) 131073 2880 923030 := join (a:=131073) (n:=1344) (m:=1536) (z:=370973) (w:=552057) s0_7 s7_15
private theorem s15_16 : Sum (candidate 7) 133953 192 78920 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 7) 134145 192 72963 := checked (by decide +kernel)
private theorem s15_17 : Sum (candidate 7) 133953 384 151883 := join (a:=133953) (n:=192) (m:=192) (z:=78920) (w:=72963) s15_16 s16_17
private theorem s17_18 : Sum (candidate 7) 134337 192 76250 := checked (by decide +kernel)
private theorem s18_19 : Sum (candidate 7) 134529 192 69260 := checked (by decide +kernel)
private theorem s17_19 : Sum (candidate 7) 134337 384 145510 := join (a:=134337) (n:=192) (m:=192) (z:=76250) (w:=69260) s17_18 s18_19
private theorem s15_19 : Sum (candidate 7) 133953 768 297393 := join (a:=133953) (n:=384) (m:=384) (z:=151883) (w:=145510) s15_17 s17_19
private theorem s19_20 : Sum (candidate 7) 134721 192 65618 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 7) 134913 192 66950 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 7) 134721 384 132568 := join (a:=134721) (n:=192) (m:=192) (z:=65618) (w:=66950) s19_20 s20_21
private theorem s21_22 : Sum (candidate 7) 135105 192 68085 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 7) 135297 192 71192 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 7) 135105 384 139277 := join (a:=135105) (n:=192) (m:=192) (z:=68085) (w:=71192) s21_22 s22_23
private theorem s19_23 : Sum (candidate 7) 134721 768 271845 := join (a:=134721) (n:=384) (m:=384) (z:=132568) (w:=139277) s19_21 s21_23
private theorem s15_23 : Sum (candidate 7) 133953 1536 569238 := join (a:=133953) (n:=768) (m:=768) (z:=297393) (w:=271845) s15_19 s19_23
private theorem s23_24 : Sum (candidate 7) 135489 192 69518 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 7) 135681 192 65107 := checked (by decide +kernel)
private theorem s23_25 : Sum (candidate 7) 135489 384 134625 := join (a:=135489) (n:=192) (m:=192) (z:=69518) (w:=65107) s23_24 s24_25
private theorem s25_26 : Sum (candidate 7) 135873 192 57390 := checked (by decide +kernel)
private theorem s26_27 : Sum (candidate 7) 136065 192 50574 := checked (by decide +kernel)
private theorem s25_27 : Sum (candidate 7) 135873 384 107964 := join (a:=135873) (n:=192) (m:=192) (z:=57390) (w:=50574) s25_26 s26_27
private theorem s23_27 : Sum (candidate 7) 135489 768 242589 := join (a:=135489) (n:=384) (m:=384) (z:=134625) (w:=107964) s23_25 s25_27
private theorem s27_28 : Sum (candidate 7) 136257 192 51516 := checked (by decide +kernel)
private theorem s28_29 : Sum (candidate 7) 136449 192 50663 := checked (by decide +kernel)
private theorem s27_29 : Sum (candidate 7) 136257 384 102179 := join (a:=136257) (n:=192) (m:=192) (z:=51516) (w:=50663) s27_28 s28_29
private theorem s29_30 : Sum (candidate 7) 136641 192 48938 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 7) 136833 192 46130 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 7) 136641 384 95068 := join (a:=136641) (n:=192) (m:=192) (z:=48938) (w:=46130) s29_30 s30_31
private theorem s27_31 : Sum (candidate 7) 136257 768 197247 := join (a:=136257) (n:=384) (m:=384) (z:=102179) (w:=95068) s27_29 s29_31
private theorem s23_31 : Sum (candidate 7) 135489 1536 439836 := join (a:=135489) (n:=768) (m:=768) (z:=242589) (w:=197247) s23_27 s27_31
private theorem s15_31 : Sum (candidate 7) 133953 3072 1009074 := join (a:=133953) (n:=1536) (m:=1536) (z:=569238) (w:=439836) s15_23 s23_31
private theorem s0_31 : Sum (candidate 7) 131073 5952 1932104 := join (a:=131073) (n:=2880) (m:=3072) (z:=923030) (w:=1009074) s0_15 s15_31
private theorem s31_32 : Sum (candidate 7) 137025 192 44496 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 7) 137217 192 47827 := checked (by decide +kernel)
private theorem s33_34 : Sum (candidate 7) 137409 192 43129 := checked (by decide +kernel)
private theorem s32_34 : Sum (candidate 7) 137217 384 90956 := join (a:=137217) (n:=192) (m:=192) (z:=47827) (w:=43129) s32_33 s33_34
private theorem s31_34 : Sum (candidate 7) 137025 576 135452 := join (a:=137025) (n:=192) (m:=384) (z:=44496) (w:=90956) s31_32 s32_34
private theorem s34_35 : Sum (candidate 7) 137601 192 36287 := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 7) 137793 192 33854 := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 7) 137601 384 70141 := join (a:=137601) (n:=192) (m:=192) (z:=36287) (w:=33854) s34_35 s35_36
private theorem s36_37 : Sum (candidate 7) 137985 192 29216 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 7) 138177 192 25178 := checked (by decide +kernel)
private theorem s36_38 : Sum (candidate 7) 137985 384 54394 := join (a:=137985) (n:=192) (m:=192) (z:=29216) (w:=25178) s36_37 s37_38
private theorem s34_38 : Sum (candidate 7) 137601 768 124535 := join (a:=137601) (n:=384) (m:=384) (z:=70141) (w:=54394) s34_36 s36_38
private theorem s31_38 : Sum (candidate 7) 137025 1344 259987 := join (a:=137025) (n:=576) (m:=768) (z:=135452) (w:=124535) s31_34 s34_38
private theorem s38_39 : Sum (candidate 7) 138369 192 15442 := checked (by decide +kernel)
private theorem s39_40 : Sum (candidate 7) 138561 192 8918 := checked (by decide +kernel)
private theorem s38_40 : Sum (candidate 7) 138369 384 24360 := join (a:=138369) (n:=192) (m:=192) (z:=15442) (w:=8918) s38_39 s39_40
private theorem s40_41 : Sum (candidate 7) 138753 192 15835 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 7) 138945 192 17227 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 7) 138753 384 33062 := join (a:=138753) (n:=192) (m:=192) (z:=15835) (w:=17227) s40_41 s41_42
private theorem s38_42 : Sum (candidate 7) 138369 768 57422 := join (a:=138369) (n:=384) (m:=384) (z:=24360) (w:=33062) s38_40 s40_42
private theorem s42_43 : Sum (candidate 7) 139137 192 12192 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 7) 139329 192 12118 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 7) 139137 384 24310 := join (a:=139137) (n:=192) (m:=192) (z:=12192) (w:=12118) s42_43 s43_44
private theorem s44_45 : Sum (candidate 7) 139521 192 11409 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 7) 139713 192 11576 := checked (by decide +kernel)
private theorem s44_46 : Sum (candidate 7) 139521 384 22985 := join (a:=139521) (n:=192) (m:=192) (z:=11409) (w:=11576) s44_45 s45_46
private theorem s42_46 : Sum (candidate 7) 139137 768 47295 := join (a:=139137) (n:=384) (m:=384) (z:=24310) (w:=22985) s42_44 s44_46
private theorem s38_46 : Sum (candidate 7) 138369 1536 104717 := join (a:=138369) (n:=768) (m:=768) (z:=57422) (w:=47295) s38_42 s42_46
private theorem s31_46 : Sum (candidate 7) 137025 2880 364704 := join (a:=137025) (n:=1344) (m:=1536) (z:=259987) (w:=104717) s31_38 s38_46
private theorem s46_47 : Sum (candidate 7) 139905 192 17957 := checked (by decide +kernel)
private theorem s47_48 : Sum (candidate 7) 140097 192 24255 := checked (by decide +kernel)
private theorem s46_48 : Sum (candidate 7) 139905 384 42212 := join (a:=139905) (n:=192) (m:=192) (z:=17957) (w:=24255) s46_47 s47_48
private theorem s48_49 : Sum (candidate 7) 140289 192 26642 := checked (by decide +kernel)
private theorem s49_50 : Sum (candidate 7) 140481 192 29682 := checked (by decide +kernel)
private theorem s48_50 : Sum (candidate 7) 140289 384 56324 := join (a:=140289) (n:=192) (m:=192) (z:=26642) (w:=29682) s48_49 s49_50
private theorem s46_50 : Sum (candidate 7) 139905 768 98536 := join (a:=139905) (n:=384) (m:=384) (z:=42212) (w:=56324) s46_48 s48_50
private theorem s50_51 : Sum (candidate 7) 140673 192 35337 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 7) 140865 192 32763 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 7) 140673 384 68100 := join (a:=140673) (n:=192) (m:=192) (z:=35337) (w:=32763) s50_51 s51_52
private theorem s52_53 : Sum (candidate 7) 141057 192 34629 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 7) 141249 192 34095 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 7) 141057 384 68724 := join (a:=141057) (n:=192) (m:=192) (z:=34629) (w:=34095) s52_53 s53_54
private theorem s50_54 : Sum (candidate 7) 140673 768 136824 := join (a:=140673) (n:=384) (m:=384) (z:=68100) (w:=68724) s50_52 s52_54
private theorem s46_54 : Sum (candidate 7) 139905 1536 235360 := join (a:=139905) (n:=768) (m:=768) (z:=98536) (w:=136824) s46_50 s50_54
private theorem s54_55 : Sum (candidate 7) 141441 192 25115 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 7) 141633 192 26754 := checked (by decide +kernel)
private theorem s54_56 : Sum (candidate 7) 141441 384 51869 := join (a:=141441) (n:=192) (m:=192) (z:=25115) (w:=26754) s54_55 s55_56
private theorem s56_57 : Sum (candidate 7) 141825 192 28641 := checked (by decide +kernel)
private theorem s57_58 : Sum (candidate 7) 142017 192 33515 := checked (by decide +kernel)
private theorem s56_58 : Sum (candidate 7) 141825 384 62156 := join (a:=141825) (n:=192) (m:=192) (z:=28641) (w:=33515) s56_57 s57_58
private theorem s54_58 : Sum (candidate 7) 141441 768 114025 := join (a:=141441) (n:=384) (m:=384) (z:=51869) (w:=62156) s54_56 s56_58
private theorem s58_59 : Sum (candidate 7) 142209 192 36548 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 7) 142401 192 41875 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 7) 142209 384 78423 := join (a:=142209) (n:=192) (m:=192) (z:=36548) (w:=41875) s58_59 s59_60
private theorem s60_61 : Sum (candidate 7) 142593 192 40608 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 7) 142785 155 34333 := checked (by decide +kernel)
private theorem s60_62 : Sum (candidate 7) 142593 347 74941 := join (a:=142593) (n:=192) (m:=155) (z:=40608) (w:=34333) s60_61 s61_62
private theorem s58_62 : Sum (candidate 7) 142209 731 153364 := join (a:=142209) (n:=384) (m:=347) (z:=78423) (w:=74941) s58_60 s60_62
private theorem s54_62 : Sum (candidate 7) 141441 1499 267389 := join (a:=141441) (n:=768) (m:=731) (z:=114025) (w:=153364) s54_58 s58_62
private theorem s46_62 : Sum (candidate 7) 139905 3035 502749 := join (a:=139905) (n:=1536) (m:=1499) (z:=235360) (w:=267389) s46_54 s54_62
private theorem s31_62 : Sum (candidate 7) 137025 5915 867453 := join (a:=137025) (n:=2880) (m:=3035) (z:=364704) (w:=502749) s31_46 s46_62
private theorem s0_62 : Sum (candidate 7) 131073 11867 2799557 := join (a:=131073) (n:=5952) (m:=5915) (z:=1932104) (w:=867453) s0_31 s31_62
public theorem bound : Sum (candidate 7) 131073 11867 2799557 := s0_62
end ButheNumeric.Rect.RectHead7Part04
