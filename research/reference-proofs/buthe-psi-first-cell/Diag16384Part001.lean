import DiagonalCheck
namespace ButheAnchor.Seven.Diag16384Part001
private theorem b32768_0_1 : rowSum 30517578 32768 5524 1 128=(-6275) := run_cert (by decide +kernel)
private theorem b32768_1_2 : rowSum 30517578 32768 5524 129 128=150061 := run_cert (by decide +kernel)
private theorem b32768_0_2 : rowSum 30517578 32768 5524 1 256=143786 := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=1) (n:=128) (m:=128) (l:=(-6275)) (r:=150061) b32768_0_1 b32768_1_2
private theorem b32768_2_3 : rowSum 30517578 32768 5524 257 128=(-128721) := run_cert (by decide +kernel)
private theorem b32768_3_4 : rowSum 30517578 32768 5524 385 128=(-133722) := run_cert (by decide +kernel)
private theorem b32768_4_5 : rowSum 30517578 32768 5524 513 128=192329 := run_cert (by decide +kernel)
private theorem b32768_3_5 : rowSum 30517578 32768 5524 385 256=58607 := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=385) (n:=128) (m:=128) (l:=(-133722)) (r:=192329) b32768_3_4 b32768_4_5
private theorem b32768_2_5 : rowSum 30517578 32768 5524 257 384=(-70114) := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=257) (n:=128) (m:=256) (l:=(-128721)) (r:=58607) b32768_2_3 b32768_3_5
private theorem b32768_0_5 : rowSum 30517578 32768 5524 1 640=73672 := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=1) (n:=256) (m:=384) (l:=143786) (r:=(-70114)) b32768_0_2 b32768_2_5
private theorem b32768_5_6 : rowSum 30517578 32768 5524 641 128=(-74101) := run_cert (by decide +kernel)
private theorem b32768_6_7 : rowSum 30517578 32768 5524 769 128=62897 := run_cert (by decide +kernel)
private theorem b32768_7_8 : rowSum 30517578 32768 5524 897 128=(-86472) := run_cert (by decide +kernel)
private theorem b32768_6_8 : rowSum 30517578 32768 5524 769 256=(-23575) := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=769) (n:=128) (m:=128) (l:=62897) (r:=(-86472)) b32768_6_7 b32768_7_8
private theorem b32768_5_8 : rowSum 30517578 32768 5524 641 384=(-97676) := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=641) (n:=128) (m:=256) (l:=(-74101)) (r:=(-23575)) b32768_5_6 b32768_6_8
private theorem b32768_8_9 : rowSum 30517578 32768 5524 1025 128=(-56576) := run_cert (by decide +kernel)
private theorem b32768_9_10 : rowSum 30517578 32768 5524 1153 128=114971 := run_cert (by decide +kernel)
private theorem b32768_10_11 : rowSum 30517578 32768 5524 1281 128=165404 := run_cert (by decide +kernel)
private theorem b32768_9_11 : rowSum 30517578 32768 5524 1153 256=280375 := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=1153) (n:=128) (m:=128) (l:=114971) (r:=165404) b32768_9_10 b32768_10_11
private theorem b32768_8_11 : rowSum 30517578 32768 5524 1025 384=223799 := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=1025) (n:=128) (m:=256) (l:=(-56576)) (r:=280375) b32768_8_9 b32768_9_11
private theorem b32768_5_11 : rowSum 30517578 32768 5524 641 768=126123 := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=641) (n:=384) (m:=384) (l:=(-97676)) (r:=223799) b32768_5_8 b32768_8_11
private theorem b32768_0_11 : rowSum 30517578 32768 5524 1 1408=199795 := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=1) (n:=640) (m:=768) (l:=73672) (r:=126123) b32768_0_5 b32768_5_11
private theorem b32768_11_12 : rowSum 30517578 32768 5524 1409 128=(-165423) := run_cert (by decide +kernel)
private theorem b32768_12_13 : rowSum 30517578 32768 5524 1537 128=(-134959) := run_cert (by decide +kernel)
private theorem b32768_11_13 : rowSum 30517578 32768 5524 1409 256=(-300382) := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=1409) (n:=128) (m:=128) (l:=(-165423)) (r:=(-134959)) b32768_11_12 b32768_12_13
private theorem b32768_13_14 : rowSum 30517578 32768 5524 1665 128=11141 := run_cert (by decide +kernel)
private theorem b32768_14_15 : rowSum 30517578 32768 5524 1793 128=66068 := run_cert (by decide +kernel)
private theorem b32768_15_16 : rowSum 30517578 32768 5524 1921 128=108543 := run_cert (by decide +kernel)
private theorem b32768_14_16 : rowSum 30517578 32768 5524 1793 256=174611 := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=1793) (n:=128) (m:=128) (l:=66068) (r:=108543) b32768_14_15 b32768_15_16
private theorem b32768_13_16 : rowSum 30517578 32768 5524 1665 384=185752 := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=1665) (n:=128) (m:=256) (l:=11141) (r:=174611) b32768_13_14 b32768_14_16
private theorem b32768_11_16 : rowSum 30517578 32768 5524 1409 640=(-114630) := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=1409) (n:=256) (m:=384) (l:=(-300382)) (r:=185752) b32768_11_13 b32768_13_16
private theorem b32768_16_17 : rowSum 30517578 32768 5524 2049 128=(-45671) := run_cert (by decide +kernel)
private theorem b32768_17_18 : rowSum 30517578 32768 5524 2177 128=(-27615) := run_cert (by decide +kernel)
private theorem b32768_18_19 : rowSum 30517578 32768 5524 2305 128=(-79784) := run_cert (by decide +kernel)
private theorem b32768_17_19 : rowSum 30517578 32768 5524 2177 256=(-107399) := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=2177) (n:=128) (m:=128) (l:=(-27615)) (r:=(-79784)) b32768_17_18 b32768_18_19
private theorem b32768_16_19 : rowSum 30517578 32768 5524 2049 384=(-153070) := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=2049) (n:=128) (m:=256) (l:=(-45671)) (r:=(-107399)) b32768_16_17 b32768_17_19
private theorem b32768_19_20 : rowSum 30517578 32768 5524 2433 128=58089 := run_cert (by decide +kernel)
private theorem b32768_20_21 : rowSum 30517578 32768 5524 2561 128=43790 := run_cert (by decide +kernel)
private theorem b32768_21_22 : rowSum 30517578 32768 5524 2689 128=(-125054) := run_cert (by decide +kernel)
private theorem b32768_20_22 : rowSum 30517578 32768 5524 2561 256=(-81264) := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=2561) (n:=128) (m:=128) (l:=43790) (r:=(-125054)) b32768_20_21 b32768_21_22
private theorem b32768_19_22 : rowSum 30517578 32768 5524 2433 384=(-23175) := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=2433) (n:=128) (m:=256) (l:=58089) (r:=(-81264)) b32768_19_20 b32768_20_22
private theorem b32768_16_22 : rowSum 30517578 32768 5524 2049 768=(-176245) := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=2049) (n:=384) (m:=384) (l:=(-153070)) (r:=(-23175)) b32768_16_19 b32768_19_22
private theorem b32768_11_22 : rowSum 30517578 32768 5524 1409 1408=(-290875) := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=1409) (n:=640) (m:=768) (l:=(-114630)) (r:=(-176245)) b32768_11_16 b32768_16_22
private theorem b32768_0_22 : rowSum 30517578 32768 5524 1 2816=(-91080) := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=1) (n:=1408) (m:=1408) (l:=199795) (r:=(-290875)) b32768_0_11 b32768_11_22
private theorem b32768_22_23 : rowSum 30517578 32768 5524 2817 128=27029 := run_cert (by decide +kernel)
private theorem b32768_23_24 : rowSum 30517578 32768 5524 2945 128=52641 := run_cert (by decide +kernel)
private theorem b32768_22_24 : rowSum 30517578 32768 5524 2817 256=79670 := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=2817) (n:=128) (m:=128) (l:=27029) (r:=52641) b32768_22_23 b32768_23_24
private theorem b32768_24_25 : rowSum 30517578 32768 5524 3073 128=55553 := run_cert (by decide +kernel)
private theorem b32768_25_26 : rowSum 30517578 32768 5524 3201 128=33878 := run_cert (by decide +kernel)
private theorem b32768_26_27 : rowSum 30517578 32768 5524 3329 128=(-17644) := run_cert (by decide +kernel)
private theorem b32768_25_27 : rowSum 30517578 32768 5524 3201 256=16234 := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=3201) (n:=128) (m:=128) (l:=33878) (r:=(-17644)) b32768_25_26 b32768_26_27
private theorem b32768_24_27 : rowSum 30517578 32768 5524 3073 384=71787 := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=3073) (n:=128) (m:=256) (l:=55553) (r:=16234) b32768_24_25 b32768_25_27
private theorem b32768_22_27 : rowSum 30517578 32768 5524 2817 640=151457 := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=2817) (n:=256) (m:=384) (l:=79670) (r:=71787) b32768_22_24 b32768_24_27
private theorem b32768_27_28 : rowSum 30517578 32768 5524 3457 128=(-35013) := run_cert (by decide +kernel)
private theorem b32768_28_29 : rowSum 30517578 32768 5524 3585 128=(-26497) := run_cert (by decide +kernel)
private theorem b32768_29_30 : rowSum 30517578 32768 5524 3713 128=1122 := run_cert (by decide +kernel)
private theorem b32768_28_30 : rowSum 30517578 32768 5524 3585 256=(-25375) := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=3585) (n:=128) (m:=128) (l:=(-26497)) (r:=1122) b32768_28_29 b32768_29_30
private theorem b32768_27_30 : rowSum 30517578 32768 5524 3457 384=(-60388) := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=3457) (n:=128) (m:=256) (l:=(-35013)) (r:=(-25375)) b32768_27_28 b32768_28_30
private theorem b32768_30_31 : rowSum 30517578 32768 5524 3841 128=(-18604) := run_cert (by decide +kernel)
private theorem b32768_31_32 : rowSum 30517578 32768 5524 3969 128=(-6261) := run_cert (by decide +kernel)
private theorem b32768_32_33 : rowSum 30517578 32768 5524 4097 128=15783 := run_cert (by decide +kernel)
private theorem b32768_31_33 : rowSum 30517578 32768 5524 3969 256=9522 := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=3969) (n:=128) (m:=128) (l:=(-6261)) (r:=15783) b32768_31_32 b32768_32_33
private theorem b32768_30_33 : rowSum 30517578 32768 5524 3841 384=(-9082) := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=3841) (n:=128) (m:=256) (l:=(-18604)) (r:=9522) b32768_30_31 b32768_31_33
private theorem b32768_27_33 : rowSum 30517578 32768 5524 3457 768=(-69470) := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=3457) (n:=384) (m:=384) (l:=(-60388)) (r:=(-9082)) b32768_27_30 b32768_30_33
private theorem b32768_22_33 : rowSum 30517578 32768 5524 2817 1408=81987 := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=2817) (n:=640) (m:=768) (l:=151457) (r:=(-69470)) b32768_22_27 b32768_27_33
private theorem b32768_33_34 : rowSum 30517578 32768 5524 4225 128=1179 := run_cert (by decide +kernel)
private theorem b32768_34_35 : rowSum 30517578 32768 5524 4353 128=4169 := run_cert (by decide +kernel)
private theorem b32768_33_35 : rowSum 30517578 32768 5524 4225 256=5348 := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=4225) (n:=128) (m:=128) (l:=1179) (r:=4169) b32768_33_34 b32768_34_35
private theorem b32768_35_36 : rowSum 30517578 32768 5524 4481 128=2474 := run_cert (by decide +kernel)
private theorem b32768_36_37 : rowSum 30517578 32768 5524 4609 128=(-3328) := run_cert (by decide +kernel)
private theorem b32768_37_38 : rowSum 30517578 32768 5524 4737 128=15016 := run_cert (by decide +kernel)
private theorem b32768_36_38 : rowSum 30517578 32768 5524 4609 256=11688 := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=4609) (n:=128) (m:=128) (l:=(-3328)) (r:=15016) b32768_36_37 b32768_37_38
private theorem b32768_35_38 : rowSum 30517578 32768 5524 4481 384=14162 := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=4481) (n:=128) (m:=256) (l:=2474) (r:=11688) b32768_35_36 b32768_36_38
private theorem b32768_33_38 : rowSum 30517578 32768 5524 4225 640=19510 := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=4225) (n:=256) (m:=384) (l:=5348) (r:=14162) b32768_33_35 b32768_35_38
private theorem b32768_38_39 : rowSum 30517578 32768 5524 4865 128=(-11038) := run_cert (by decide +kernel)
private theorem b32768_39_40 : rowSum 30517578 32768 5524 4993 128=(-3077) := run_cert (by decide +kernel)
private theorem b32768_40_41 : rowSum 30517578 32768 5524 5121 128=(-470) := run_cert (by decide +kernel)
private theorem b32768_39_41 : rowSum 30517578 32768 5524 4993 256=(-3547) := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=4993) (n:=128) (m:=128) (l:=(-3077)) (r:=(-470)) b32768_39_40 b32768_40_41
private theorem b32768_38_41 : rowSum 30517578 32768 5524 4865 384=(-14585) := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=4865) (n:=128) (m:=256) (l:=(-11038)) (r:=(-3547)) b32768_38_39 b32768_39_41
private theorem b32768_41_42 : rowSum 30517578 32768 5524 5249 128=2974 := run_cert (by decide +kernel)
private theorem b32768_42_43 : rowSum 30517578 32768 5524 5377 128=1101 := run_cert (by decide +kernel)
private theorem b32768_43_44 : rowSum 30517578 32768 5524 5505 20=94 := run_cert (by decide +kernel)
private theorem b32768_42_44 : rowSum 30517578 32768 5524 5377 148=1195 := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=5377) (n:=128) (m:=20) (l:=1101) (r:=94) b32768_42_43 b32768_43_44
private theorem b32768_41_44 : rowSum 30517578 32768 5524 5249 276=4169 := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=5249) (n:=128) (m:=148) (l:=2974) (r:=1195) b32768_41_42 b32768_42_44
private theorem b32768_38_44 : rowSum 30517578 32768 5524 4865 660=(-10416) := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=4865) (n:=384) (m:=276) (l:=(-14585)) (r:=4169) b32768_38_41 b32768_41_44
private theorem b32768_33_44 : rowSum 30517578 32768 5524 4225 1300=9094 := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=4225) (n:=640) (m:=660) (l:=19510) (r:=(-10416)) b32768_33_38 b32768_38_44
private theorem b32768_22_44 : rowSum 30517578 32768 5524 2817 2708=91081 := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=2817) (n:=1408) (m:=1300) (l:=81987) (r:=9094) b32768_22_33 b32768_33_44
private theorem b32768_0_44 : rowSum 30517578 32768 5524 1 5524=1 := row_join (v:=30517578) (i:=32768) (s:=5524) (a:=1) (n:=2816) (m:=2708) (l:=(-91080)) (r:=91081) b32768_0_22 b32768_22_44
theorem r32768 : ValidRow 32768 := by
  have root : 5524 = (A/32768).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b32768_0_44
private theorem b49152_0_1 : rowSum 20345052 49152 4510 1 128=(-2068) := run_cert (by decide +kernel)
private theorem b49152_1_2 : rowSum 20345052 49152 4510 129 128=98199 := run_cert (by decide +kernel)
private theorem b49152_0_2 : rowSum 20345052 49152 4510 1 256=96131 := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=1) (n:=128) (m:=128) (l:=(-2068)) (r:=98199) b49152_0_1 b49152_1_2
private theorem b49152_2_3 : rowSum 20345052 49152 4510 257 128=(-85336) := run_cert (by decide +kernel)
private theorem b49152_3_4 : rowSum 20345052 49152 4510 385 128=(-86516) := run_cert (by decide +kernel)
private theorem b49152_2_4 : rowSum 20345052 49152 4510 257 256=(-171852) := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=257) (n:=128) (m:=128) (l:=(-85336)) (r:=(-86516)) b49152_2_3 b49152_3_4
private theorem b49152_0_4 : rowSum 20345052 49152 4510 1 512=(-75721) := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=1) (n:=256) (m:=256) (l:=96131) (r:=(-171852)) b49152_0_2 b49152_2_4
private theorem b49152_4_5 : rowSum 20345052 49152 4510 513 128=124131 := run_cert (by decide +kernel)
private theorem b49152_5_6 : rowSum 20345052 49152 4510 641 128=(-46589) := run_cert (by decide +kernel)
private theorem b49152_4_6 : rowSum 20345052 49152 4510 513 256=77542 := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=513) (n:=128) (m:=128) (l:=124131) (r:=(-46589)) b49152_4_5 b49152_5_6
private theorem b49152_6_7 : rowSum 20345052 49152 4510 769 128=38571 := run_cert (by decide +kernel)
private theorem b49152_7_8 : rowSum 20345052 49152 4510 897 128=(-54532) := run_cert (by decide +kernel)
private theorem b49152_8_9 : rowSum 20345052 49152 4510 1025 128=(-34604) := run_cert (by decide +kernel)
private theorem b49152_7_9 : rowSum 20345052 49152 4510 897 256=(-89136) := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=897) (n:=128) (m:=128) (l:=(-54532)) (r:=(-34604)) b49152_7_8 b49152_8_9
private theorem b49152_6_9 : rowSum 20345052 49152 4510 769 384=(-50565) := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=769) (n:=128) (m:=256) (l:=38571) (r:=(-89136)) b49152_6_7 b49152_7_9
private theorem b49152_4_9 : rowSum 20345052 49152 4510 513 640=26977 := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=513) (n:=256) (m:=384) (l:=77542) (r:=(-50565)) b49152_4_6 b49152_6_9
private theorem b49152_0_9 : rowSum 20345052 49152 4510 1 1152=(-48744) := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=1) (n:=512) (m:=640) (l:=(-75721)) (r:=26977) b49152_0_4 b49152_4_9
private theorem b49152_9_10 : rowSum 20345052 49152 4510 1153 128=70700 := run_cert (by decide +kernel)
private theorem b49152_10_11 : rowSum 20345052 49152 4510 1281 128=102939 := run_cert (by decide +kernel)
private theorem b49152_9_11 : rowSum 20345052 49152 4510 1153 256=173639 := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=1153) (n:=128) (m:=128) (l:=70700) (r:=102939) b49152_9_10 b49152_10_11
private theorem b49152_11_12 : rowSum 20345052 49152 4510 1409 128=(-103155) := run_cert (by decide +kernel)
private theorem b49152_12_13 : rowSum 20345052 49152 4510 1537 128=(-82892) := run_cert (by decide +kernel)
private theorem b49152_11_13 : rowSum 20345052 49152 4510 1409 256=(-186047) := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=1409) (n:=128) (m:=128) (l:=(-103155)) (r:=(-82892)) b49152_11_12 b49152_12_13
private theorem b49152_9_13 : rowSum 20345052 49152 4510 1153 512=(-12408) := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=1153) (n:=256) (m:=256) (l:=173639) (r:=(-186047)) b49152_9_11 b49152_11_13
private theorem b49152_13_14 : rowSum 20345052 49152 4510 1665 128=10280 := run_cert (by decide +kernel)
private theorem b49152_14_15 : rowSum 20345052 49152 4510 1793 128=40202 := run_cert (by decide +kernel)
private theorem b49152_13_15 : rowSum 20345052 49152 4510 1665 256=50482 := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=1665) (n:=128) (m:=128) (l:=10280) (r:=40202) b49152_13_14 b49152_14_15
private theorem b49152_15_16 : rowSum 20345052 49152 4510 1921 128=61165 := run_cert (by decide +kernel)
private theorem b49152_16_17 : rowSum 20345052 49152 4510 2049 128=(-30061) := run_cert (by decide +kernel)
private theorem b49152_17_18 : rowSum 20345052 49152 4510 2177 128=(-14737) := run_cert (by decide +kernel)
private theorem b49152_16_18 : rowSum 20345052 49152 4510 2049 256=(-44798) := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=2049) (n:=128) (m:=128) (l:=(-30061)) (r:=(-14737)) b49152_16_17 b49152_17_18
private theorem b49152_15_18 : rowSum 20345052 49152 4510 1921 384=16367 := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=1921) (n:=128) (m:=256) (l:=61165) (r:=(-44798)) b49152_15_16 b49152_16_18
private theorem b49152_13_18 : rowSum 20345052 49152 4510 1665 640=66849 := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=1665) (n:=256) (m:=384) (l:=50482) (r:=16367) b49152_13_15 b49152_15_18
private theorem b49152_9_18 : rowSum 20345052 49152 4510 1153 1152=54441 := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=1153) (n:=512) (m:=640) (l:=(-12408)) (r:=66849) b49152_9_13 b49152_13_18
private theorem b49152_0_18 : rowSum 20345052 49152 4510 1 2304=5697 := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=1) (n:=1152) (m:=1152) (l:=(-48744)) (r:=54441) b49152_0_9 b49152_9_18
private theorem b49152_18_19 : rowSum 20345052 49152 4510 2305 128=(-41102) := run_cert (by decide +kernel)
private theorem b49152_19_20 : rowSum 20345052 49152 4510 2433 128=32204 := run_cert (by decide +kernel)
private theorem b49152_18_20 : rowSum 20345052 49152 4510 2305 256=(-8898) := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=2305) (n:=128) (m:=128) (l:=(-41102)) (r:=32204) b49152_18_19 b49152_19_20
private theorem b49152_20_21 : rowSum 20345052 49152 4510 2561 128=22387 := run_cert (by decide +kernel)
private theorem b49152_21_22 : rowSum 20345052 49152 4510 2689 128=(-63635) := run_cert (by decide +kernel)
private theorem b49152_20_22 : rowSum 20345052 49152 4510 2561 256=(-41248) := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=2561) (n:=128) (m:=128) (l:=22387) (r:=(-63635)) b49152_20_21 b49152_21_22
private theorem b49152_18_22 : rowSum 20345052 49152 4510 2305 512=(-50146) := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=2305) (n:=256) (m:=256) (l:=(-8898)) (r:=(-41248)) b49152_18_20 b49152_20_22
private theorem b49152_22_23 : rowSum 20345052 49152 4510 2817 128=12873 := run_cert (by decide +kernel)
private theorem b49152_23_24 : rowSum 20345052 49152 4510 2945 128=25132 := run_cert (by decide +kernel)
private theorem b49152_22_24 : rowSum 20345052 49152 4510 2817 256=38005 := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=2817) (n:=128) (m:=128) (l:=12873) (r:=25132) b49152_22_23 b49152_23_24
private theorem b49152_24_25 : rowSum 20345052 49152 4510 3073 128=25597 := run_cert (by decide +kernel)
private theorem b49152_25_26 : rowSum 20345052 49152 4510 3201 128=14613 := run_cert (by decide +kernel)
private theorem b49152_26_27 : rowSum 20345052 49152 4510 3329 128=(-8243) := run_cert (by decide +kernel)
private theorem b49152_25_27 : rowSum 20345052 49152 4510 3201 256=6370 := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=3201) (n:=128) (m:=128) (l:=14613) (r:=(-8243)) b49152_25_26 b49152_26_27
private theorem b49152_24_27 : rowSum 20345052 49152 4510 3073 384=31967 := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=3073) (n:=128) (m:=256) (l:=25597) (r:=6370) b49152_24_25 b49152_25_27
private theorem b49152_22_27 : rowSum 20345052 49152 4510 2817 640=69972 := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=2817) (n:=256) (m:=384) (l:=38005) (r:=31967) b49152_22_24 b49152_24_27
private theorem b49152_18_27 : rowSum 20345052 49152 4510 2305 1152=19826 := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=2305) (n:=512) (m:=640) (l:=(-50146)) (r:=69972) b49152_18_22 b49152_22_27
private theorem b49152_27_28 : rowSum 20345052 49152 4510 3457 128=(-14773) := run_cert (by decide +kernel)
private theorem b49152_28_29 : rowSum 20345052 49152 4510 3585 128=(-9879) := run_cert (by decide +kernel)
private theorem b49152_27_29 : rowSum 20345052 49152 4510 3457 256=(-24652) := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=3457) (n:=128) (m:=128) (l:=(-14773)) (r:=(-9879)) b49152_27_28 b49152_28_29
private theorem b49152_29_30 : rowSum 20345052 49152 4510 3713 128=758 := run_cert (by decide +kernel)
private theorem b49152_30_31 : rowSum 20345052 49152 4510 3841 128=(-5719) := run_cert (by decide +kernel)
private theorem b49152_29_31 : rowSum 20345052 49152 4510 3713 256=(-4961) := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=3713) (n:=128) (m:=128) (l:=758) (r:=(-5719)) b49152_29_30 b49152_30_31
private theorem b49152_27_31 : rowSum 20345052 49152 4510 3457 512=(-29613) := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=3457) (n:=256) (m:=256) (l:=(-24652)) (r:=(-4961)) b49152_27_29 b49152_29_31
private theorem b49152_31_32 : rowSum 20345052 49152 4510 3969 128=(-1522) := run_cert (by decide +kernel)
private theorem b49152_32_33 : rowSum 20345052 49152 4510 4097 128=5222 := run_cert (by decide +kernel)
private theorem b49152_31_33 : rowSum 20345052 49152 4510 3969 256=3700 := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=3969) (n:=128) (m:=128) (l:=(-1522)) (r:=5222) b49152_31_32 b49152_32_33
private theorem b49152_33_34 : rowSum 20345052 49152 4510 4225 128=669 := run_cert (by decide +kernel)
private theorem b49152_34_35 : rowSum 20345052 49152 4510 4353 128=(-97) := run_cert (by decide +kernel)
private theorem b49152_35_36 : rowSum 20345052 49152 4510 4481 30=(-181) := run_cert (by decide +kernel)
private theorem b49152_34_36 : rowSum 20345052 49152 4510 4353 158=(-278) := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=4353) (n:=128) (m:=30) (l:=(-97)) (r:=(-181)) b49152_34_35 b49152_35_36
private theorem b49152_33_36 : rowSum 20345052 49152 4510 4225 286=391 := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=4225) (n:=128) (m:=158) (l:=669) (r:=(-278)) b49152_33_34 b49152_34_36
private theorem b49152_31_36 : rowSum 20345052 49152 4510 3969 542=4091 := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=3969) (n:=256) (m:=286) (l:=3700) (r:=391) b49152_31_33 b49152_33_36
private theorem b49152_27_36 : rowSum 20345052 49152 4510 3457 1054=(-25522) := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=3457) (n:=512) (m:=542) (l:=(-29613)) (r:=4091) b49152_27_31 b49152_31_36
private theorem b49152_18_36 : rowSum 20345052 49152 4510 2305 2206=(-5696) := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=2305) (n:=1152) (m:=1054) (l:=19826) (r:=(-25522)) b49152_18_27 b49152_27_36
private theorem b49152_0_36 : rowSum 20345052 49152 4510 1 4510=1 := row_join (v:=20345052) (i:=49152) (s:=4510) (a:=1) (n:=2304) (m:=2206) (l:=5697) (r:=(-5696)) b49152_0_18 b49152_18_36
theorem r49152 : ValidRow 49152 := by
  have root : 4510 = (A/49152).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b49152_0_36
private theorem b65536_0_1 : rowSum 15258789 65536 3906 1 128=(-1189) := run_cert (by decide +kernel)
private theorem b65536_1_2 : rowSum 15258789 65536 3906 129 128=73724 := run_cert (by decide +kernel)
private theorem b65536_2_3 : rowSum 15258789 65536 3906 257 128=(-62711) := run_cert (by decide +kernel)
private theorem b65536_1_3 : rowSum 15258789 65536 3906 129 256=11013 := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=129) (n:=128) (m:=128) (l:=73724) (r:=(-62711)) b65536_1_2 b65536_2_3
private theorem b65536_0_3 : rowSum 15258789 65536 3906 1 384=9824 := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=1) (n:=128) (m:=256) (l:=(-1189)) (r:=11013) b65536_0_1 b65536_1_3
private theorem b65536_3_4 : rowSum 15258789 65536 3906 385 128=(-64101) := run_cert (by decide +kernel)
private theorem b65536_4_5 : rowSum 15258789 65536 3906 513 128=90442 := run_cert (by decide +kernel)
private theorem b65536_3_5 : rowSum 15258789 65536 3906 385 256=26341 := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=385) (n:=128) (m:=128) (l:=(-64101)) (r:=90442) b65536_3_4 b65536_4_5
private theorem b65536_5_6 : rowSum 15258789 65536 3906 641 128=(-34773) := run_cert (by decide +kernel)
private theorem b65536_6_7 : rowSum 15258789 65536 3906 769 128=30790 := run_cert (by decide +kernel)
private theorem b65536_5_7 : rowSum 15258789 65536 3906 641 256=(-3983) := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=641) (n:=128) (m:=128) (l:=(-34773)) (r:=30790) b65536_5_6 b65536_6_7
private theorem b65536_3_7 : rowSum 15258789 65536 3906 385 512=22358 := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=385) (n:=256) (m:=256) (l:=26341) (r:=(-3983)) b65536_3_5 b65536_5_7
private theorem b65536_0_7 : rowSum 15258789 65536 3906 1 896=32182 := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=1) (n:=384) (m:=512) (l:=9824) (r:=22358) b65536_0_3 b65536_3_7
private theorem b65536_7_8 : rowSum 15258789 65536 3906 897 128=(-42705) := run_cert (by decide +kernel)
private theorem b65536_8_9 : rowSum 15258789 65536 3906 1025 128=(-25416) := run_cert (by decide +kernel)
private theorem b65536_7_9 : rowSum 15258789 65536 3906 897 256=(-68121) := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=897) (n:=128) (m:=128) (l:=(-42705)) (r:=(-25416)) b65536_7_8 b65536_8_9
private theorem b65536_9_10 : rowSum 15258789 65536 3906 1153 128=53164 := run_cert (by decide +kernel)
private theorem b65536_10_11 : rowSum 15258789 65536 3906 1281 128=73662 := run_cert (by decide +kernel)
private theorem b65536_9_11 : rowSum 15258789 65536 3906 1153 256=126826 := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=1153) (n:=128) (m:=128) (l:=53164) (r:=73662) b65536_9_10 b65536_10_11
private theorem b65536_7_11 : rowSum 15258789 65536 3906 897 512=58705 := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=897) (n:=256) (m:=256) (l:=(-68121)) (r:=126826) b65536_7_9 b65536_9_11
private theorem b65536_11_12 : rowSum 15258789 65536 3906 1409 128=(-74909) := run_cert (by decide +kernel)
private theorem b65536_12_13 : rowSum 15258789 65536 3906 1537 128=(-59637) := run_cert (by decide +kernel)
private theorem b65536_11_13 : rowSum 15258789 65536 3906 1409 256=(-134546) := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=1409) (n:=128) (m:=128) (l:=(-74909)) (r:=(-59637)) b65536_11_12 b65536_12_13
private theorem b65536_13_14 : rowSum 15258789 65536 3906 1665 128=7006 := run_cert (by decide +kernel)
private theorem b65536_14_15 : rowSum 15258789 65536 3906 1793 128=29697 := run_cert (by decide +kernel)
private theorem b65536_13_15 : rowSum 15258789 65536 3906 1665 256=36703 := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=1665) (n:=128) (m:=128) (l:=7006) (r:=29697) b65536_13_14 b65536_14_15
private theorem b65536_11_15 : rowSum 15258789 65536 3906 1409 512=(-97843) := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=1409) (n:=256) (m:=256) (l:=(-134546)) (r:=36703) b65536_11_13 b65536_13_15
private theorem b65536_7_15 : rowSum 15258789 65536 3906 897 1024=(-39138) := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=897) (n:=512) (m:=512) (l:=58705) (r:=(-97843)) b65536_7_11 b65536_11_15
private theorem b65536_0_15 : rowSum 15258789 65536 3906 1 1920=(-6956) := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=1) (n:=896) (m:=1024) (l:=32182) (r:=(-39138)) b65536_0_7 b65536_7_15
private theorem b65536_15_16 : rowSum 15258789 65536 3906 1921 128=42727 := run_cert (by decide +kernel)
private theorem b65536_16_17 : rowSum 15258789 65536 3906 2049 128=(-18067) := run_cert (by decide +kernel)
private theorem b65536_15_17 : rowSum 15258789 65536 3906 1921 256=24660 := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=1921) (n:=128) (m:=128) (l:=42727) (r:=(-18067)) b65536_15_16 b65536_16_17
private theorem b65536_17_18 : rowSum 15258789 65536 3906 2177 128=(-11323) := run_cert (by decide +kernel)
private theorem b65536_18_19 : rowSum 15258789 65536 3906 2305 128=(-29459) := run_cert (by decide +kernel)
private theorem b65536_17_19 : rowSum 15258789 65536 3906 2177 256=(-40782) := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=2177) (n:=128) (m:=128) (l:=(-11323)) (r:=(-29459)) b65536_17_18 b65536_18_19
private theorem b65536_15_19 : rowSum 15258789 65536 3906 1921 512=(-16122) := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=1921) (n:=256) (m:=256) (l:=24660) (r:=(-40782)) b65536_15_17 b65536_17_19
private theorem b65536_19_20 : rowSum 15258789 65536 3906 2433 128=18452 := run_cert (by decide +kernel)
private theorem b65536_20_21 : rowSum 15258789 65536 3906 2561 128=13966 := run_cert (by decide +kernel)
private theorem b65536_19_21 : rowSum 15258789 65536 3906 2433 256=32418 := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=2433) (n:=128) (m:=128) (l:=18452) (r:=13966) b65536_19_20 b65536_20_21
private theorem b65536_21_22 : rowSum 15258789 65536 3906 2689 128=(-35923) := run_cert (by decide +kernel)
private theorem b65536_22_23 : rowSum 15258789 65536 3906 2817 128=8325 := run_cert (by decide +kernel)
private theorem b65536_21_23 : rowSum 15258789 65536 3906 2689 256=(-27598) := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=2689) (n:=128) (m:=128) (l:=(-35923)) (r:=8325) b65536_21_22 b65536_22_23
private theorem b65536_19_23 : rowSum 15258789 65536 3906 2433 512=4820 := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=2433) (n:=256) (m:=256) (l:=32418) (r:=(-27598)) b65536_19_21 b65536_21_23
private theorem b65536_15_23 : rowSum 15258789 65536 3906 1921 1024=(-11302) := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=1921) (n:=512) (m:=512) (l:=(-16122)) (r:=4820) b65536_15_19 b65536_19_23
private theorem b65536_23_24 : rowSum 15258789 65536 3906 2945 128=13986 := run_cert (by decide +kernel)
private theorem b65536_24_25 : rowSum 15258789 65536 3906 3073 128=15331 := run_cert (by decide +kernel)
private theorem b65536_23_25 : rowSum 15258789 65536 3906 2945 256=29317 := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=2945) (n:=128) (m:=128) (l:=13986) (r:=15331) b65536_23_24 b65536_24_25
private theorem b65536_25_26 : rowSum 15258789 65536 3906 3201 128=6993 := run_cert (by decide +kernel)
private theorem b65536_26_27 : rowSum 15258789 65536 3906 3329 128=(-4046) := run_cert (by decide +kernel)
private theorem b65536_25_27 : rowSum 15258789 65536 3906 3201 256=2947 := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=3201) (n:=128) (m:=128) (l:=6993) (r:=(-4046)) b65536_25_26 b65536_26_27
private theorem b65536_23_27 : rowSum 15258789 65536 3906 2945 512=32264 := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=2945) (n:=256) (m:=256) (l:=29317) (r:=2947) b65536_23_25 b65536_25_27
private theorem b65536_27_28 : rowSum 15258789 65536 3906 3457 128=(-6523) := run_cert (by decide +kernel)
private theorem b65536_28_29 : rowSum 15258789 65536 3906 3585 128=(-4734) := run_cert (by decide +kernel)
private theorem b65536_27_29 : rowSum 15258789 65536 3906 3457 256=(-11257) := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=3457) (n:=128) (m:=128) (l:=(-6523)) (r:=(-4734)) b65536_27_28 b65536_28_29
private theorem b65536_29_30 : rowSum 15258789 65536 3906 3713 128=(-1730) := run_cert (by decide +kernel)
private theorem b65536_30_31 : rowSum 15258789 65536 3906 3841 66=(-1018) := run_cert (by decide +kernel)
private theorem b65536_29_31 : rowSum 15258789 65536 3906 3713 194=(-2748) := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=3713) (n:=128) (m:=66) (l:=(-1730)) (r:=(-1018)) b65536_29_30 b65536_30_31
private theorem b65536_27_31 : rowSum 15258789 65536 3906 3457 450=(-14005) := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=3457) (n:=256) (m:=194) (l:=(-11257)) (r:=(-2748)) b65536_27_29 b65536_29_31
private theorem b65536_23_31 : rowSum 15258789 65536 3906 2945 962=18259 := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=2945) (n:=512) (m:=450) (l:=32264) (r:=(-14005)) b65536_23_27 b65536_27_31
private theorem b65536_15_31 : rowSum 15258789 65536 3906 1921 1986=6957 := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=1921) (n:=1024) (m:=962) (l:=(-11302)) (r:=18259) b65536_15_23 b65536_23_31
private theorem b65536_0_31 : rowSum 15258789 65536 3906 1 3906=1 := row_join (v:=15258789) (i:=65536) (s:=3906) (a:=1) (n:=1920) (m:=1986) (l:=(-6956)) (r:=6957) b65536_0_15 b65536_15_31
theorem r65536 : ValidRow 65536 := by
  have root : 3906 = (A/65536).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b65536_0_31
private theorem b81920_0_1 : rowSum 12207031 81920 3493 1 128=(-325) := run_cert (by decide +kernel)
private theorem b81920_1_2 : rowSum 12207031 81920 3493 129 128=59349 := run_cert (by decide +kernel)
private theorem b81920_2_3 : rowSum 12207031 81920 3493 257 128=(-50840) := run_cert (by decide +kernel)
private theorem b81920_1_3 : rowSum 12207031 81920 3493 129 256=8509 := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=129) (n:=128) (m:=128) (l:=59349) (r:=(-50840)) b81920_1_2 b81920_2_3
private theorem b81920_0_3 : rowSum 12207031 81920 3493 1 384=8184 := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=1) (n:=128) (m:=256) (l:=(-325)) (r:=8509) b81920_0_1 b81920_1_3
private theorem b81920_3_4 : rowSum 12207031 81920 3493 385 128=(-51431) := run_cert (by decide +kernel)
private theorem b81920_4_5 : rowSum 12207031 81920 3493 513 128=74110 := run_cert (by decide +kernel)
private theorem b81920_3_5 : rowSum 12207031 81920 3493 385 256=22679 := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=385) (n:=128) (m:=128) (l:=(-51431)) (r:=74110) b81920_3_4 b81920_4_5
private theorem b81920_5_6 : rowSum 12207031 81920 3493 641 128=(-30001) := run_cert (by decide +kernel)
private theorem b81920_6_7 : rowSum 12207031 81920 3493 769 128=23552 := run_cert (by decide +kernel)
private theorem b81920_5_7 : rowSum 12207031 81920 3493 641 256=(-6449) := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=641) (n:=128) (m:=128) (l:=(-30001)) (r:=23552) b81920_5_6 b81920_6_7
private theorem b81920_3_7 : rowSum 12207031 81920 3493 385 512=16230 := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=385) (n:=256) (m:=256) (l:=22679) (r:=(-6449)) b81920_3_5 b81920_5_7
private theorem b81920_0_7 : rowSum 12207031 81920 3493 1 896=24414 := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=1) (n:=384) (m:=512) (l:=8184) (r:=16230) b81920_0_3 b81920_3_7
private theorem b81920_7_8 : rowSum 12207031 81920 3493 897 128=(-30136) := run_cert (by decide +kernel)
private theorem b81920_8_9 : rowSum 12207031 81920 3493 1025 128=(-19646) := run_cert (by decide +kernel)
private theorem b81920_9_10 : rowSum 12207031 81920 3493 1153 128=36256 := run_cert (by decide +kernel)
private theorem b81920_8_10 : rowSum 12207031 81920 3493 1025 256=16610 := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=1025) (n:=128) (m:=128) (l:=(-19646)) (r:=36256) b81920_8_9 b81920_9_10
private theorem b81920_7_10 : rowSum 12207031 81920 3493 897 384=(-13526) := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=897) (n:=128) (m:=256) (l:=(-30136)) (r:=16610) b81920_7_8 b81920_8_10
private theorem b81920_10_11 : rowSum 12207031 81920 3493 1281 128=54620 := run_cert (by decide +kernel)
private theorem b81920_11_12 : rowSum 12207031 81920 3493 1409 128=(-51343) := run_cert (by decide +kernel)
private theorem b81920_10_12 : rowSum 12207031 81920 3493 1281 256=3277 := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=1281) (n:=128) (m:=128) (l:=54620) (r:=(-51343)) b81920_10_11 b81920_11_12
private theorem b81920_12_13 : rowSum 12207031 81920 3493 1537 128=(-41677) := run_cert (by decide +kernel)
private theorem b81920_13_14 : rowSum 12207031 81920 3493 1665 128=2381 := run_cert (by decide +kernel)
private theorem b81920_12_14 : rowSum 12207031 81920 3493 1537 256=(-39296) := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=1537) (n:=128) (m:=128) (l:=(-41677)) (r:=2381) b81920_12_13 b81920_13_14
private theorem b81920_10_14 : rowSum 12207031 81920 3493 1281 512=(-36019) := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=1281) (n:=256) (m:=256) (l:=3277) (r:=(-39296)) b81920_10_12 b81920_12_14
private theorem b81920_7_14 : rowSum 12207031 81920 3493 897 896=(-49545) := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=897) (n:=384) (m:=512) (l:=(-13526)) (r:=(-36019)) b81920_7_10 b81920_10_14
private theorem b81920_0_14 : rowSum 12207031 81920 3493 1 1792=(-25131) := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=1) (n:=896) (m:=896) (l:=24414) (r:=(-49545)) b81920_0_7 b81920_7_14
private theorem b81920_14_15 : rowSum 12207031 81920 3493 1793 128=17892 := run_cert (by decide +kernel)
private theorem b81920_15_16 : rowSum 12207031 81920 3493 1921 128=29140 := run_cert (by decide +kernel)
private theorem b81920_16_17 : rowSum 12207031 81920 3493 2049 128=(-11790) := run_cert (by decide +kernel)
private theorem b81920_15_17 : rowSum 12207031 81920 3493 1921 256=17350 := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=1921) (n:=128) (m:=128) (l:=29140) (r:=(-11790)) b81920_15_16 b81920_16_17
private theorem b81920_14_17 : rowSum 12207031 81920 3493 1793 384=35242 := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=1793) (n:=128) (m:=256) (l:=17892) (r:=17350) b81920_14_15 b81920_15_17
private theorem b81920_17_18 : rowSum 12207031 81920 3493 2177 128=(-4973) := run_cert (by decide +kernel)
private theorem b81920_18_19 : rowSum 12207031 81920 3493 2305 128=(-17930) := run_cert (by decide +kernel)
private theorem b81920_17_19 : rowSum 12207031 81920 3493 2177 256=(-22903) := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=2177) (n:=128) (m:=128) (l:=(-4973)) (r:=(-17930)) b81920_17_18 b81920_18_19
private theorem b81920_19_20 : rowSum 12207031 81920 3493 2433 128=13616 := run_cert (by decide +kernel)
private theorem b81920_20_21 : rowSum 12207031 81920 3493 2561 128=8614 := run_cert (by decide +kernel)
private theorem b81920_19_21 : rowSum 12207031 81920 3493 2433 256=22230 := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=2433) (n:=128) (m:=128) (l:=13616) (r:=8614) b81920_19_20 b81920_20_21
private theorem b81920_17_21 : rowSum 12207031 81920 3493 2177 512=(-673) := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=2177) (n:=256) (m:=256) (l:=(-22903)) (r:=22230) b81920_17_19 b81920_19_21
private theorem b81920_14_21 : rowSum 12207031 81920 3493 1793 896=34569 := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=1793) (n:=384) (m:=512) (l:=35242) (r:=(-673)) b81920_14_17 b81920_17_21
private theorem b81920_21_22 : rowSum 12207031 81920 3493 2689 128=(-22536) := run_cert (by decide +kernel)
private theorem b81920_22_23 : rowSum 12207031 81920 3493 2817 128=2644 := run_cert (by decide +kernel)
private theorem b81920_23_24 : rowSum 12207031 81920 3493 2945 128=5134 := run_cert (by decide +kernel)
private theorem b81920_22_24 : rowSum 12207031 81920 3493 2817 256=7778 := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=2817) (n:=128) (m:=128) (l:=2644) (r:=5134) b81920_22_23 b81920_23_24
private theorem b81920_21_24 : rowSum 12207031 81920 3493 2689 384=(-14758) := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=2689) (n:=128) (m:=256) (l:=(-22536)) (r:=7778) b81920_21_22 b81920_22_24
private theorem b81920_24_25 : rowSum 12207031 81920 3493 3073 128=4369 := run_cert (by decide +kernel)
private theorem b81920_25_26 : rowSum 12207031 81920 3493 3201 128=1485 := run_cert (by decide +kernel)
private theorem b81920_24_26 : rowSum 12207031 81920 3493 3073 256=5854 := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=3073) (n:=128) (m:=128) (l:=4369) (r:=1485) b81920_24_25 b81920_25_26
private theorem b81920_26_27 : rowSum 12207031 81920 3493 3329 128=(-829) := run_cert (by decide +kernel)
private theorem b81920_27_28 : rowSum 12207031 81920 3493 3457 37=296 := run_cert (by decide +kernel)
private theorem b81920_26_28 : rowSum 12207031 81920 3493 3329 165=(-533) := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=3329) (n:=128) (m:=37) (l:=(-829)) (r:=296) b81920_26_27 b81920_27_28
private theorem b81920_24_28 : rowSum 12207031 81920 3493 3073 421=5321 := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=3073) (n:=256) (m:=165) (l:=5854) (r:=(-533)) b81920_24_26 b81920_26_28
private theorem b81920_21_28 : rowSum 12207031 81920 3493 2689 805=(-9437) := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=2689) (n:=384) (m:=421) (l:=(-14758)) (r:=5321) b81920_21_24 b81920_24_28
private theorem b81920_14_28 : rowSum 12207031 81920 3493 1793 1701=25132 := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=1793) (n:=896) (m:=805) (l:=34569) (r:=(-9437)) b81920_14_21 b81920_21_28
private theorem b81920_0_28 : rowSum 12207031 81920 3493 1 3493=1 := row_join (v:=12207031) (i:=81920) (s:=3493) (a:=1) (n:=1792) (m:=1701) (l:=(-25131)) (r:=25132) b81920_0_14 b81920_14_28
theorem r81920 : ValidRow 81920 := by
  have root : 3493 = (A/81920).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b81920_0_28
end ButheAnchor.Seven.Diag16384Part001
