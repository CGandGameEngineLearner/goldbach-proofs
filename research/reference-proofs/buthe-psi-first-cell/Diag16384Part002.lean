import DiagonalCheck
namespace ButheAnchor.Seven.Diag16384Part002
private theorem b98304_0_1 : rowSum 10172526 98304 3189 1 128=118 := run_cert (by decide +kernel)
private theorem b98304_1_2 : rowSum 10172526 98304 3189 129 128=48883 := run_cert (by decide +kernel)
private theorem b98304_2_3 : rowSum 10172526 98304 3189 257 128=(-41033) := run_cert (by decide +kernel)
private theorem b98304_1_3 : rowSum 10172526 98304 3189 129 256=7850 := row_join (v:=10172526) (i:=98304) (s:=3189) (a:=129) (n:=128) (m:=128) (l:=48883) (r:=(-41033)) b98304_1_2 b98304_2_3
private theorem b98304_0_3 : rowSum 10172526 98304 3189 1 384=7968 := row_join (v:=10172526) (i:=98304) (s:=3189) (a:=1) (n:=128) (m:=256) (l:=118) (r:=7850) b98304_0_1 b98304_1_3
private theorem b98304_3_4 : rowSum 10172526 98304 3189 385 128=(-42493) := run_cert (by decide +kernel)
private theorem b98304_4_5 : rowSum 10172526 98304 3189 513 128=58788 := run_cert (by decide +kernel)
private theorem b98304_5_6 : rowSum 10172526 98304 3189 641 128=(-23149) := run_cert (by decide +kernel)
private theorem b98304_4_6 : rowSum 10172526 98304 3189 513 256=35639 := row_join (v:=10172526) (i:=98304) (s:=3189) (a:=513) (n:=128) (m:=128) (l:=58788) (r:=(-23149)) b98304_4_5 b98304_5_6
private theorem b98304_3_6 : rowSum 10172526 98304 3189 385 384=(-6854) := row_join (v:=10172526) (i:=98304) (s:=3189) (a:=385) (n:=128) (m:=256) (l:=(-42493)) (r:=35639) b98304_3_4 b98304_4_6
private theorem b98304_0_6 : rowSum 10172526 98304 3189 1 768=1114 := row_join (v:=10172526) (i:=98304) (s:=3189) (a:=1) (n:=384) (m:=384) (l:=7968) (r:=(-6854)) b98304_0_3 b98304_3_6
private theorem b98304_6_7 : rowSum 10172526 98304 3189 769 128=20611 := run_cert (by decide +kernel)
private theorem b98304_7_8 : rowSum 10172526 98304 3189 897 128=(-26630) := run_cert (by decide +kernel)
private theorem b98304_8_9 : rowSum 10172526 98304 3189 1025 128=(-17447) := run_cert (by decide +kernel)
private theorem b98304_7_9 : rowSum 10172526 98304 3189 897 256=(-44077) := row_join (v:=10172526) (i:=98304) (s:=3189) (a:=897) (n:=128) (m:=128) (l:=(-26630)) (r:=(-17447)) b98304_7_8 b98304_8_9
private theorem b98304_6_9 : rowSum 10172526 98304 3189 769 384=(-23466) := row_join (v:=10172526) (i:=98304) (s:=3189) (a:=769) (n:=128) (m:=256) (l:=20611) (r:=(-44077)) b98304_6_7 b98304_7_9
private theorem b98304_9_10 : rowSum 10172526 98304 3189 1153 128=33455 := run_cert (by decide +kernel)
private theorem b98304_10_11 : rowSum 10172526 98304 3189 1281 128=43097 := run_cert (by decide +kernel)
private theorem b98304_11_12 : rowSum 10172526 98304 3189 1409 128=(-43613) := run_cert (by decide +kernel)
private theorem b98304_10_12 : rowSum 10172526 98304 3189 1281 256=(-516) := row_join (v:=10172526) (i:=98304) (s:=3189) (a:=1281) (n:=128) (m:=128) (l:=43097) (r:=(-43613)) b98304_10_11 b98304_11_12
private theorem b98304_9_12 : rowSum 10172526 98304 3189 1153 384=32939 := row_join (v:=10172526) (i:=98304) (s:=3189) (a:=1153) (n:=128) (m:=256) (l:=33455) (r:=(-516)) b98304_9_10 b98304_10_12
private theorem b98304_6_12 : rowSum 10172526 98304 3189 769 768=9473 := row_join (v:=10172526) (i:=98304) (s:=3189) (a:=769) (n:=384) (m:=384) (l:=(-23466)) (r:=32939) b98304_6_9 b98304_9_12
private theorem b98304_0_12 : rowSum 10172526 98304 3189 1 1536=10587 := row_join (v:=10172526) (i:=98304) (s:=3189) (a:=1) (n:=768) (m:=768) (l:=1114) (r:=9473) b98304_0_6 b98304_6_12
private theorem b98304_12_13 : rowSum 10172526 98304 3189 1537 128=(-34110) := run_cert (by decide +kernel)
private theorem b98304_13_14 : rowSum 10172526 98304 3189 1665 128=3094 := run_cert (by decide +kernel)
private theorem b98304_14_15 : rowSum 10172526 98304 3189 1793 128=16042 := run_cert (by decide +kernel)
private theorem b98304_13_15 : rowSum 10172526 98304 3189 1665 256=19136 := row_join (v:=10172526) (i:=98304) (s:=3189) (a:=1665) (n:=128) (m:=128) (l:=3094) (r:=16042) b98304_13_14 b98304_14_15
private theorem b98304_12_15 : rowSum 10172526 98304 3189 1537 384=(-14974) := row_join (v:=10172526) (i:=98304) (s:=3189) (a:=1537) (n:=128) (m:=256) (l:=(-34110)) (r:=19136) b98304_12_13 b98304_13_15
private theorem b98304_15_16 : rowSum 10172526 98304 3189 1921 128=21754 := run_cert (by decide +kernel)
private theorem b98304_16_17 : rowSum 10172526 98304 3189 2049 128=(-7685) := run_cert (by decide +kernel)
private theorem b98304_17_18 : rowSum 10172526 98304 3189 2177 128=(-4319) := run_cert (by decide +kernel)
private theorem b98304_16_18 : rowSum 10172526 98304 3189 2049 256=(-12004) := row_join (v:=10172526) (i:=98304) (s:=3189) (a:=2049) (n:=128) (m:=128) (l:=(-7685)) (r:=(-4319)) b98304_16_17 b98304_17_18
private theorem b98304_15_18 : rowSum 10172526 98304 3189 1921 384=9750 := row_join (v:=10172526) (i:=98304) (s:=3189) (a:=1921) (n:=128) (m:=256) (l:=21754) (r:=(-12004)) b98304_15_16 b98304_16_18
private theorem b98304_12_18 : rowSum 10172526 98304 3189 1537 768=(-5224) := row_join (v:=10172526) (i:=98304) (s:=3189) (a:=1537) (n:=384) (m:=384) (l:=(-14974)) (r:=9750) b98304_12_15 b98304_15_18
private theorem b98304_18_19 : rowSum 10172526 98304 3189 2305 128=(-13077) := run_cert (by decide +kernel)
private theorem b98304_19_20 : rowSum 10172526 98304 3189 2433 128=6113 := run_cert (by decide +kernel)
private theorem b98304_20_21 : rowSum 10172526 98304 3189 2561 128=4397 := run_cert (by decide +kernel)
private theorem b98304_19_21 : rowSum 10172526 98304 3189 2433 256=10510 := row_join (v:=10172526) (i:=98304) (s:=3189) (a:=2433) (n:=128) (m:=128) (l:=6113) (r:=4397) b98304_19_20 b98304_20_21
private theorem b98304_18_21 : rowSum 10172526 98304 3189 2305 384=(-2567) := row_join (v:=10172526) (i:=98304) (s:=3189) (a:=2305) (n:=128) (m:=256) (l:=(-13077)) (r:=10510) b98304_18_19 b98304_19_21
private theorem b98304_21_22 : rowSum 10172526 98304 3189 2689 128=(-12679) := run_cert (by decide +kernel)
private theorem b98304_22_23 : rowSum 10172526 98304 3189 2817 128=2796 := run_cert (by decide +kernel)
private theorem b98304_21_23 : rowSum 10172526 98304 3189 2689 256=(-9883) := row_join (v:=10172526) (i:=98304) (s:=3189) (a:=2689) (n:=128) (m:=128) (l:=(-12679)) (r:=2796) b98304_21_22 b98304_22_23
private theorem b98304_23_24 : rowSum 10172526 98304 3189 2945 128=4385 := run_cert (by decide +kernel)
private theorem b98304_24_25 : rowSum 10172526 98304 3189 3073 117=2703 := run_cert (by decide +kernel)
private theorem b98304_23_25 : rowSum 10172526 98304 3189 2945 245=7088 := row_join (v:=10172526) (i:=98304) (s:=3189) (a:=2945) (n:=128) (m:=117) (l:=4385) (r:=2703) b98304_23_24 b98304_24_25
private theorem b98304_21_25 : rowSum 10172526 98304 3189 2689 501=(-2795) := row_join (v:=10172526) (i:=98304) (s:=3189) (a:=2689) (n:=256) (m:=245) (l:=(-9883)) (r:=7088) b98304_21_23 b98304_23_25
private theorem b98304_18_25 : rowSum 10172526 98304 3189 2305 885=(-5362) := row_join (v:=10172526) (i:=98304) (s:=3189) (a:=2305) (n:=384) (m:=501) (l:=(-2567)) (r:=(-2795)) b98304_18_21 b98304_21_25
private theorem b98304_12_25 : rowSum 10172526 98304 3189 1537 1653=(-10586) := row_join (v:=10172526) (i:=98304) (s:=3189) (a:=1537) (n:=768) (m:=885) (l:=(-5224)) (r:=(-5362)) b98304_12_18 b98304_18_25
private theorem b98304_0_25 : rowSum 10172526 98304 3189 1 3189=1 := row_join (v:=10172526) (i:=98304) (s:=3189) (a:=1) (n:=1536) (m:=1653) (l:=10587) (r:=(-10586)) b98304_0_12 b98304_12_25
theorem r98304 : ValidRow 98304 := by
  have root : 3189 = (A/98304).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b98304_0_25
private theorem b114688_0_1 : rowSum 8719308 114688 2952 1 128=1155 := run_cert (by decide +kernel)
private theorem b114688_1_2 : rowSum 8719308 114688 2952 129 128=40378 := run_cert (by decide +kernel)
private theorem b114688_2_3 : rowSum 8719308 114688 2952 257 128=(-35712) := run_cert (by decide +kernel)
private theorem b114688_1_3 : rowSum 8719308 114688 2952 129 256=4666 := row_join (v:=8719308) (i:=114688) (s:=2952) (a:=129) (n:=128) (m:=128) (l:=40378) (r:=(-35712)) b114688_1_2 b114688_2_3
private theorem b114688_0_3 : rowSum 8719308 114688 2952 1 384=5821 := row_join (v:=8719308) (i:=114688) (s:=2952) (a:=1) (n:=128) (m:=256) (l:=1155) (r:=4666) b114688_0_1 b114688_1_3
private theorem b114688_3_4 : rowSum 8719308 114688 2952 385 128=(-34351) := run_cert (by decide +kernel)
private theorem b114688_4_5 : rowSum 8719308 114688 2952 513 128=49508 := run_cert (by decide +kernel)
private theorem b114688_5_6 : rowSum 8719308 114688 2952 641 128=(-18302) := run_cert (by decide +kernel)
private theorem b114688_4_6 : rowSum 8719308 114688 2952 513 256=31206 := row_join (v:=8719308) (i:=114688) (s:=2952) (a:=513) (n:=128) (m:=128) (l:=49508) (r:=(-18302)) b114688_4_5 b114688_5_6
private theorem b114688_3_6 : rowSum 8719308 114688 2952 385 384=(-3145) := row_join (v:=8719308) (i:=114688) (s:=2952) (a:=385) (n:=128) (m:=256) (l:=(-34351)) (r:=31206) b114688_3_4 b114688_4_6
private theorem b114688_0_6 : rowSum 8719308 114688 2952 1 768=2676 := row_join (v:=8719308) (i:=114688) (s:=2952) (a:=1) (n:=384) (m:=384) (l:=5821) (r:=(-3145)) b114688_0_3 b114688_3_6
private theorem b114688_6_7 : rowSum 8719308 114688 2952 769 128=13495 := run_cert (by decide +kernel)
private theorem b114688_7_8 : rowSum 8719308 114688 2952 897 128=(-19860) := run_cert (by decide +kernel)
private theorem b114688_8_9 : rowSum 8719308 114688 2952 1025 128=(-12364) := run_cert (by decide +kernel)
private theorem b114688_7_9 : rowSum 8719308 114688 2952 897 256=(-32224) := row_join (v:=8719308) (i:=114688) (s:=2952) (a:=897) (n:=128) (m:=128) (l:=(-19860)) (r:=(-12364)) b114688_7_8 b114688_8_9
private theorem b114688_6_9 : rowSum 8719308 114688 2952 769 384=(-18729) := row_join (v:=8719308) (i:=114688) (s:=2952) (a:=769) (n:=128) (m:=256) (l:=13495) (r:=(-32224)) b114688_6_7 b114688_7_9
private theorem b114688_9_10 : rowSum 8719308 114688 2952 1153 128=24836 := run_cert (by decide +kernel)
private theorem b114688_10_11 : rowSum 8719308 114688 2952 1281 128=32330 := run_cert (by decide +kernel)
private theorem b114688_11_12 : rowSum 8719308 114688 2952 1409 128=(-33204) := run_cert (by decide +kernel)
private theorem b114688_10_12 : rowSum 8719308 114688 2952 1281 256=(-874) := row_join (v:=8719308) (i:=114688) (s:=2952) (a:=1281) (n:=128) (m:=128) (l:=32330) (r:=(-33204)) b114688_10_11 b114688_11_12
private theorem b114688_9_12 : rowSum 8719308 114688 2952 1153 384=23962 := row_join (v:=8719308) (i:=114688) (s:=2952) (a:=1153) (n:=128) (m:=256) (l:=24836) (r:=(-874)) b114688_9_10 b114688_10_12
private theorem b114688_6_12 : rowSum 8719308 114688 2952 769 768=5233 := row_join (v:=8719308) (i:=114688) (s:=2952) (a:=769) (n:=384) (m:=384) (l:=(-18729)) (r:=23962) b114688_6_9 b114688_9_12
private theorem b114688_0_12 : rowSum 8719308 114688 2952 1 1536=7909 := row_join (v:=8719308) (i:=114688) (s:=2952) (a:=1) (n:=768) (m:=768) (l:=2676) (r:=5233) b114688_0_6 b114688_6_12
private theorem b114688_12_13 : rowSum 8719308 114688 2952 1537 128=(-24712) := run_cert (by decide +kernel)
private theorem b114688_13_14 : rowSum 8719308 114688 2952 1665 128=2861 := run_cert (by decide +kernel)
private theorem b114688_14_15 : rowSum 8719308 114688 2952 1793 128=11854 := run_cert (by decide +kernel)
private theorem b114688_13_15 : rowSum 8719308 114688 2952 1665 256=14715 := row_join (v:=8719308) (i:=114688) (s:=2952) (a:=1665) (n:=128) (m:=128) (l:=2861) (r:=11854) b114688_13_14 b114688_14_15
private theorem b114688_12_15 : rowSum 8719308 114688 2952 1537 384=(-9997) := row_join (v:=8719308) (i:=114688) (s:=2952) (a:=1537) (n:=128) (m:=256) (l:=(-24712)) (r:=14715) b114688_12_13 b114688_13_15
private theorem b114688_15_16 : rowSum 8719308 114688 2952 1921 128=15197 := run_cert (by decide +kernel)
private theorem b114688_16_17 : rowSum 8719308 114688 2952 2049 128=(-8214) := run_cert (by decide +kernel)
private theorem b114688_17_18 : rowSum 8719308 114688 2952 2177 128=(-3620) := run_cert (by decide +kernel)
private theorem b114688_16_18 : rowSum 8719308 114688 2952 2049 256=(-11834) := row_join (v:=8719308) (i:=114688) (s:=2952) (a:=2049) (n:=128) (m:=128) (l:=(-8214)) (r:=(-3620)) b114688_16_17 b114688_17_18
private theorem b114688_15_18 : rowSum 8719308 114688 2952 1921 384=3363 := row_join (v:=8719308) (i:=114688) (s:=2952) (a:=1921) (n:=128) (m:=256) (l:=15197) (r:=(-11834)) b114688_15_16 b114688_16_18
private theorem b114688_12_18 : rowSum 8719308 114688 2952 1537 768=(-6634) := row_join (v:=8719308) (i:=114688) (s:=2952) (a:=1537) (n:=384) (m:=384) (l:=(-9997)) (r:=3363) b114688_12_15 b114688_15_18
private theorem b114688_18_19 : rowSum 8719308 114688 2952 2305 128=(-8303) := run_cert (by decide +kernel)
private theorem b114688_19_20 : rowSum 8719308 114688 2952 2433 128=6343 := run_cert (by decide +kernel)
private theorem b114688_20_21 : rowSum 8719308 114688 2952 2561 128=5731 := run_cert (by decide +kernel)
private theorem b114688_19_21 : rowSum 8719308 114688 2952 2433 256=12074 := row_join (v:=8719308) (i:=114688) (s:=2952) (a:=2433) (n:=128) (m:=128) (l:=6343) (r:=5731) b114688_19_20 b114688_20_21
private theorem b114688_18_21 : rowSum 8719308 114688 2952 2305 384=3771 := row_join (v:=8719308) (i:=114688) (s:=2952) (a:=2305) (n:=128) (m:=256) (l:=(-8303)) (r:=12074) b114688_18_19 b114688_19_21
private theorem b114688_21_22 : rowSum 8719308 114688 2952 2689 128=(-4291) := run_cert (by decide +kernel)
private theorem b114688_22_23 : rowSum 8719308 114688 2952 2817 128=(-619) := run_cert (by decide +kernel)
private theorem b114688_23_24 : rowSum 8719308 114688 2952 2945 8=(-135) := run_cert (by decide +kernel)
private theorem b114688_22_24 : rowSum 8719308 114688 2952 2817 136=(-754) := row_join (v:=8719308) (i:=114688) (s:=2952) (a:=2817) (n:=128) (m:=8) (l:=(-619)) (r:=(-135)) b114688_22_23 b114688_23_24
private theorem b114688_21_24 : rowSum 8719308 114688 2952 2689 264=(-5045) := row_join (v:=8719308) (i:=114688) (s:=2952) (a:=2689) (n:=128) (m:=136) (l:=(-4291)) (r:=(-754)) b114688_21_22 b114688_22_24
private theorem b114688_18_24 : rowSum 8719308 114688 2952 2305 648=(-1274) := row_join (v:=8719308) (i:=114688) (s:=2952) (a:=2305) (n:=384) (m:=264) (l:=3771) (r:=(-5045)) b114688_18_21 b114688_21_24
private theorem b114688_12_24 : rowSum 8719308 114688 2952 1537 1416=(-7908) := row_join (v:=8719308) (i:=114688) (s:=2952) (a:=1537) (n:=768) (m:=648) (l:=(-6634)) (r:=(-1274)) b114688_12_18 b114688_18_24
private theorem b114688_0_24 : rowSum 8719308 114688 2952 1 2952=1 := row_join (v:=8719308) (i:=114688) (s:=2952) (a:=1) (n:=1536) (m:=1416) (l:=7909) (r:=(-7908)) b114688_0_12 b114688_12_24
theorem r114688 : ValidRow 114688 := by
  have root : 2952 = (A/114688).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b114688_0_24
private theorem b131072_0_1 : rowSum 7629394 131072 2762 1 128=783 := run_cert (by decide +kernel)
private theorem b131072_1_2 : rowSum 7629394 131072 2762 129 128=36532 := run_cert (by decide +kernel)
private theorem b131072_0_2 : rowSum 7629394 131072 2762 1 256=37315 := row_join (v:=7629394) (i:=131072) (s:=2762) (a:=1) (n:=128) (m:=128) (l:=783) (r:=36532) b131072_0_1 b131072_1_2
private theorem b131072_2_3 : rowSum 7629394 131072 2762 257 128=(-31091) := run_cert (by decide +kernel)
private theorem b131072_3_4 : rowSum 7629394 131072 2762 385 128=(-31645) := run_cert (by decide +kernel)
private theorem b131072_4_5 : rowSum 7629394 131072 2762 513 128=44388 := run_cert (by decide +kernel)
private theorem b131072_3_5 : rowSum 7629394 131072 2762 385 256=12743 := row_join (v:=7629394) (i:=131072) (s:=2762) (a:=385) (n:=128) (m:=128) (l:=(-31645)) (r:=44388) b131072_3_4 b131072_4_5
private theorem b131072_2_5 : rowSum 7629394 131072 2762 257 384=(-18348) := row_join (v:=7629394) (i:=131072) (s:=2762) (a:=257) (n:=128) (m:=256) (l:=(-31091)) (r:=12743) b131072_2_3 b131072_3_5
private theorem b131072_0_5 : rowSum 7629394 131072 2762 1 640=18967 := row_join (v:=7629394) (i:=131072) (s:=2762) (a:=1) (n:=256) (m:=384) (l:=37315) (r:=(-18348)) b131072_0_2 b131072_2_5
private theorem b131072_5_6 : rowSum 7629394 131072 2762 641 128=(-17796) := run_cert (by decide +kernel)
private theorem b131072_6_7 : rowSum 7629394 131072 2762 769 128=13288 := run_cert (by decide +kernel)
private theorem b131072_7_8 : rowSum 7629394 131072 2762 897 128=(-15838) := run_cert (by decide +kernel)
private theorem b131072_6_8 : rowSum 7629394 131072 2762 769 256=(-2550) := row_join (v:=7629394) (i:=131072) (s:=2762) (a:=769) (n:=128) (m:=128) (l:=13288) (r:=(-15838)) b131072_6_7 b131072_7_8
private theorem b131072_5_8 : rowSum 7629394 131072 2762 641 384=(-20346) := row_join (v:=7629394) (i:=131072) (s:=2762) (a:=641) (n:=128) (m:=256) (l:=(-17796)) (r:=(-2550)) b131072_5_6 b131072_6_8
private theorem b131072_8_9 : rowSum 7629394 131072 2762 1025 128=(-12617) := run_cert (by decide +kernel)
private theorem b131072_9_10 : rowSum 7629394 131072 2762 1153 128=19922 := run_cert (by decide +kernel)
private theorem b131072_10_11 : rowSum 7629394 131072 2762 1281 128=28917 := run_cert (by decide +kernel)
private theorem b131072_9_11 : rowSum 7629394 131072 2762 1153 256=48839 := row_join (v:=7629394) (i:=131072) (s:=2762) (a:=1153) (n:=128) (m:=128) (l:=19922) (r:=28917) b131072_9_10 b131072_10_11
private theorem b131072_8_11 : rowSum 7629394 131072 2762 1025 384=36222 := row_join (v:=7629394) (i:=131072) (s:=2762) (a:=1025) (n:=128) (m:=256) (l:=(-12617)) (r:=48839) b131072_8_9 b131072_9_11
private theorem b131072_5_11 : rowSum 7629394 131072 2762 641 768=15876 := row_join (v:=7629394) (i:=131072) (s:=2762) (a:=641) (n:=384) (m:=384) (l:=(-20346)) (r:=36222) b131072_5_8 b131072_8_11
private theorem b131072_0_11 : rowSum 7629394 131072 2762 1 1408=34843 := row_join (v:=7629394) (i:=131072) (s:=2762) (a:=1) (n:=640) (m:=768) (l:=18967) (r:=15876) b131072_0_5 b131072_5_11
private theorem b131072_11_12 : rowSum 7629394 131072 2762 1409 128=(-27013) := run_cert (by decide +kernel)
private theorem b131072_12_13 : rowSum 7629394 131072 2762 1537 128=(-19779) := run_cert (by decide +kernel)
private theorem b131072_11_13 : rowSum 7629394 131072 2762 1409 256=(-46792) := row_join (v:=7629394) (i:=131072) (s:=2762) (a:=1409) (n:=128) (m:=128) (l:=(-27013)) (r:=(-19779)) b131072_11_12 b131072_12_13
private theorem b131072_13_14 : rowSum 7629394 131072 2762 1665 128=842 := run_cert (by decide +kernel)
private theorem b131072_14_15 : rowSum 7629394 131072 2762 1793 128=7389 := run_cert (by decide +kernel)
private theorem b131072_15_16 : rowSum 7629394 131072 2762 1921 128=11098 := run_cert (by decide +kernel)
private theorem b131072_14_16 : rowSum 7629394 131072 2762 1793 256=18487 := row_join (v:=7629394) (i:=131072) (s:=2762) (a:=1793) (n:=128) (m:=128) (l:=7389) (r:=11098) b131072_14_15 b131072_15_16
private theorem b131072_13_16 : rowSum 7629394 131072 2762 1665 384=19329 := row_join (v:=7629394) (i:=131072) (s:=2762) (a:=1665) (n:=128) (m:=256) (l:=842) (r:=18487) b131072_13_14 b131072_14_16
private theorem b131072_11_16 : rowSum 7629394 131072 2762 1409 640=(-27463) := row_join (v:=7629394) (i:=131072) (s:=2762) (a:=1409) (n:=256) (m:=384) (l:=(-46792)) (r:=19329) b131072_11_13 b131072_13_16
private theorem b131072_16_17 : rowSum 7629394 131072 2762 2049 128=(-4826) := run_cert (by decide +kernel)
private theorem b131072_17_18 : rowSum 7629394 131072 2762 2177 128=557 := run_cert (by decide +kernel)
private theorem b131072_18_19 : rowSum 7629394 131072 2762 2305 128=(-3047) := run_cert (by decide +kernel)
private theorem b131072_17_19 : rowSum 7629394 131072 2762 2177 256=(-2490) := row_join (v:=7629394) (i:=131072) (s:=2762) (a:=2177) (n:=128) (m:=128) (l:=557) (r:=(-3047)) b131072_17_18 b131072_18_19
private theorem b131072_16_19 : rowSum 7629394 131072 2762 2049 384=(-7316) := row_join (v:=7629394) (i:=131072) (s:=2762) (a:=2049) (n:=128) (m:=256) (l:=(-4826)) (r:=(-2490)) b131072_16_17 b131072_17_19
private theorem b131072_19_20 : rowSum 7629394 131072 2762 2433 128=2559 := run_cert (by decide +kernel)
private theorem b131072_20_21 : rowSum 7629394 131072 2762 2561 128=(-287) := run_cert (by decide +kernel)
private theorem b131072_21_22 : rowSum 7629394 131072 2762 2689 74=(-2335) := run_cert (by decide +kernel)
private theorem b131072_20_22 : rowSum 7629394 131072 2762 2561 202=(-2622) := row_join (v:=7629394) (i:=131072) (s:=2762) (a:=2561) (n:=128) (m:=74) (l:=(-287)) (r:=(-2335)) b131072_20_21 b131072_21_22
private theorem b131072_19_22 : rowSum 7629394 131072 2762 2433 330=(-63) := row_join (v:=7629394) (i:=131072) (s:=2762) (a:=2433) (n:=128) (m:=202) (l:=2559) (r:=(-2622)) b131072_19_20 b131072_20_22
private theorem b131072_16_22 : rowSum 7629394 131072 2762 2049 714=(-7379) := row_join (v:=7629394) (i:=131072) (s:=2762) (a:=2049) (n:=384) (m:=330) (l:=(-7316)) (r:=(-63)) b131072_16_19 b131072_19_22
private theorem b131072_11_22 : rowSum 7629394 131072 2762 1409 1354=(-34842) := row_join (v:=7629394) (i:=131072) (s:=2762) (a:=1409) (n:=640) (m:=714) (l:=(-27463)) (r:=(-7379)) b131072_11_16 b131072_16_22
private theorem b131072_0_22 : rowSum 7629394 131072 2762 1 2762=1 := row_join (v:=7629394) (i:=131072) (s:=2762) (a:=1) (n:=1408) (m:=1354) (l:=34843) (r:=(-34842)) b131072_0_11 b131072_11_22
theorem r131072 : ValidRow 131072 := by
  have root : 2762 = (A/131072).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b131072_0_22
private theorem b147456_0_1 : rowSum 6781684 147456 2604 1 128=657 := run_cert (by decide +kernel)
private theorem b147456_1_2 : rowSum 6781684 147456 2604 129 128=32647 := run_cert (by decide +kernel)
private theorem b147456_0_2 : rowSum 6781684 147456 2604 1 256=33304 := row_join (v:=6781684) (i:=147456) (s:=2604) (a:=1) (n:=128) (m:=128) (l:=657) (r:=32647) b147456_0_1 b147456_1_2
private theorem b147456_2_3 : rowSum 6781684 147456 2604 257 128=(-27048) := run_cert (by decide +kernel)
private theorem b147456_3_4 : rowSum 6781684 147456 2604 385 128=(-28073) := run_cert (by decide +kernel)
private theorem b147456_4_5 : rowSum 6781684 147456 2604 513 128=38972 := run_cert (by decide +kernel)
private theorem b147456_3_5 : rowSum 6781684 147456 2604 385 256=10899 := row_join (v:=6781684) (i:=147456) (s:=2604) (a:=385) (n:=128) (m:=128) (l:=(-28073)) (r:=38972) b147456_3_4 b147456_4_5
private theorem b147456_2_5 : rowSum 6781684 147456 2604 257 384=(-16149) := row_join (v:=6781684) (i:=147456) (s:=2604) (a:=257) (n:=128) (m:=256) (l:=(-27048)) (r:=10899) b147456_2_3 b147456_3_5
private theorem b147456_0_5 : rowSum 6781684 147456 2604 1 640=17155 := row_join (v:=6781684) (i:=147456) (s:=2604) (a:=1) (n:=256) (m:=384) (l:=33304) (r:=(-16149)) b147456_0_2 b147456_2_5
private theorem b147456_5_6 : rowSum 6781684 147456 2604 641 128=(-16774) := run_cert (by decide +kernel)
private theorem b147456_6_7 : rowSum 6781684 147456 2604 769 128=13217 := run_cert (by decide +kernel)
private theorem b147456_5_7 : rowSum 6781684 147456 2604 641 256=(-3557) := row_join (v:=6781684) (i:=147456) (s:=2604) (a:=641) (n:=128) (m:=128) (l:=(-16774)) (r:=13217) b147456_5_6 b147456_6_7
private theorem b147456_7_8 : rowSum 6781684 147456 2604 897 128=(-15409) := run_cert (by decide +kernel)
private theorem b147456_8_9 : rowSum 6781684 147456 2604 1025 128=(-11013) := run_cert (by decide +kernel)
private theorem b147456_9_10 : rowSum 6781684 147456 2604 1153 128=18830 := run_cert (by decide +kernel)
private theorem b147456_8_10 : rowSum 6781684 147456 2604 1025 256=7817 := row_join (v:=6781684) (i:=147456) (s:=2604) (a:=1025) (n:=128) (m:=128) (l:=(-11013)) (r:=18830) b147456_8_9 b147456_9_10
private theorem b147456_7_10 : rowSum 6781684 147456 2604 897 384=(-7592) := row_join (v:=6781684) (i:=147456) (s:=2604) (a:=897) (n:=128) (m:=256) (l:=(-15409)) (r:=7817) b147456_7_8 b147456_8_10
private theorem b147456_5_10 : rowSum 6781684 147456 2604 641 640=(-11149) := row_join (v:=6781684) (i:=147456) (s:=2604) (a:=641) (n:=256) (m:=384) (l:=(-3557)) (r:=(-7592)) b147456_5_7 b147456_7_10
private theorem b147456_0_10 : rowSum 6781684 147456 2604 1 1280=6006 := row_join (v:=6781684) (i:=147456) (s:=2604) (a:=1) (n:=640) (m:=640) (l:=17155) (r:=(-11149)) b147456_0_5 b147456_5_10
private theorem b147456_10_11 : rowSum 6781684 147456 2604 1281 128=24207 := run_cert (by decide +kernel)
private theorem b147456_11_12 : rowSum 6781684 147456 2604 1409 128=(-22708) := run_cert (by decide +kernel)
private theorem b147456_10_12 : rowSum 6781684 147456 2604 1281 256=1499 := row_join (v:=6781684) (i:=147456) (s:=2604) (a:=1281) (n:=128) (m:=128) (l:=24207) (r:=(-22708)) b147456_10_11 b147456_11_12
private theorem b147456_12_13 : rowSum 6781684 147456 2604 1537 128=(-18361) := run_cert (by decide +kernel)
private theorem b147456_13_14 : rowSum 6781684 147456 2604 1665 128=135 := run_cert (by decide +kernel)
private theorem b147456_14_15 : rowSum 6781684 147456 2604 1793 128=6768 := run_cert (by decide +kernel)
private theorem b147456_13_15 : rowSum 6781684 147456 2604 1665 256=6903 := row_join (v:=6781684) (i:=147456) (s:=2604) (a:=1665) (n:=128) (m:=128) (l:=135) (r:=6768) b147456_13_14 b147456_14_15
private theorem b147456_12_15 : rowSum 6781684 147456 2604 1537 384=(-11458) := row_join (v:=6781684) (i:=147456) (s:=2604) (a:=1537) (n:=128) (m:=256) (l:=(-18361)) (r:=6903) b147456_12_13 b147456_13_15
private theorem b147456_10_15 : rowSum 6781684 147456 2604 1281 640=(-9959) := row_join (v:=6781684) (i:=147456) (s:=2604) (a:=1281) (n:=256) (m:=384) (l:=1499) (r:=(-11458)) b147456_10_12 b147456_12_15
private theorem b147456_15_16 : rowSum 6781684 147456 2604 1921 128=11128 := run_cert (by decide +kernel)
private theorem b147456_16_17 : rowSum 6781684 147456 2604 2049 128=(-1978) := run_cert (by decide +kernel)
private theorem b147456_17_18 : rowSum 6781684 147456 2604 2177 128=(-1428) := run_cert (by decide +kernel)
private theorem b147456_16_18 : rowSum 6781684 147456 2604 2049 256=(-3406) := row_join (v:=6781684) (i:=147456) (s:=2604) (a:=2049) (n:=128) (m:=128) (l:=(-1978)) (r:=(-1428)) b147456_16_17 b147456_17_18
private theorem b147456_15_18 : rowSum 6781684 147456 2604 1921 384=7722 := row_join (v:=6781684) (i:=147456) (s:=2604) (a:=1921) (n:=128) (m:=256) (l:=11128) (r:=(-3406)) b147456_15_16 b147456_16_18
private theorem b147456_18_19 : rowSum 6781684 147456 2604 2305 128=(-5120) := run_cert (by decide +kernel)
private theorem b147456_19_20 : rowSum 6781684 147456 2604 2433 128=670 := run_cert (by decide +kernel)
private theorem b147456_20_21 : rowSum 6781684 147456 2604 2561 44=682 := run_cert (by decide +kernel)
private theorem b147456_19_21 : rowSum 6781684 147456 2604 2433 172=1352 := row_join (v:=6781684) (i:=147456) (s:=2604) (a:=2433) (n:=128) (m:=44) (l:=670) (r:=682) b147456_19_20 b147456_20_21
private theorem b147456_18_21 : rowSum 6781684 147456 2604 2305 300=(-3768) := row_join (v:=6781684) (i:=147456) (s:=2604) (a:=2305) (n:=128) (m:=172) (l:=(-5120)) (r:=1352) b147456_18_19 b147456_19_21
private theorem b147456_15_21 : rowSum 6781684 147456 2604 1921 684=3954 := row_join (v:=6781684) (i:=147456) (s:=2604) (a:=1921) (n:=384) (m:=300) (l:=7722) (r:=(-3768)) b147456_15_18 b147456_18_21
private theorem b147456_10_21 : rowSum 6781684 147456 2604 1281 1324=(-6005) := row_join (v:=6781684) (i:=147456) (s:=2604) (a:=1281) (n:=640) (m:=684) (l:=(-9959)) (r:=3954) b147456_10_15 b147456_15_21
private theorem b147456_0_21 : rowSum 6781684 147456 2604 1 2604=1 := row_join (v:=6781684) (i:=147456) (s:=2604) (a:=1) (n:=1280) (m:=1324) (l:=6006) (r:=(-6005)) b147456_0_10 b147456_10_21
theorem r147456 : ValidRow 147456 := by
  have root : 2604 = (A/147456).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b147456_0_21
private theorem b163840_0_1 : rowSum 6103515 163840 2470 1 128=1415 := run_cert (by decide +kernel)
private theorem b163840_1_2 : rowSum 6103515 163840 2470 129 128=28018 := run_cert (by decide +kernel)
private theorem b163840_0_2 : rowSum 6103515 163840 2470 1 256=29433 := row_join (v:=6103515) (i:=163840) (s:=2470) (a:=1) (n:=128) (m:=128) (l:=1415) (r:=28018) b163840_0_1 b163840_1_2
private theorem b163840_2_3 : rowSum 6103515 163840 2470 257 128=(-24494) := run_cert (by decide +kernel)
private theorem b163840_3_4 : rowSum 6103515 163840 2470 385 128=(-23645) := run_cert (by decide +kernel)
private theorem b163840_4_5 : rowSum 6103515 163840 2470 513 128=32645 := run_cert (by decide +kernel)
private theorem b163840_3_5 : rowSum 6103515 163840 2470 385 256=9000 := row_join (v:=6103515) (i:=163840) (s:=2470) (a:=385) (n:=128) (m:=128) (l:=(-23645)) (r:=32645) b163840_3_4 b163840_4_5
private theorem b163840_2_5 : rowSum 6103515 163840 2470 257 384=(-15494) := row_join (v:=6103515) (i:=163840) (s:=2470) (a:=257) (n:=128) (m:=256) (l:=(-24494)) (r:=9000) b163840_2_3 b163840_3_5
private theorem b163840_0_5 : rowSum 6103515 163840 2470 1 640=13939 := row_join (v:=6103515) (i:=163840) (s:=2470) (a:=1) (n:=256) (m:=384) (l:=29433) (r:=(-15494)) b163840_0_2 b163840_2_5
private theorem b163840_5_6 : rowSum 6103515 163840 2470 641 128=(-12001) := run_cert (by decide +kernel)
private theorem b163840_6_7 : rowSum 6103515 163840 2470 769 128=9840 := run_cert (by decide +kernel)
private theorem b163840_5_7 : rowSum 6103515 163840 2470 641 256=(-2161) := row_join (v:=6103515) (i:=163840) (s:=2470) (a:=641) (n:=128) (m:=128) (l:=(-12001)) (r:=9840) b163840_5_6 b163840_6_7
private theorem b163840_7_8 : rowSum 6103515 163840 2470 897 128=(-13934) := run_cert (by decide +kernel)
private theorem b163840_8_9 : rowSum 6103515 163840 2470 1025 128=(-7846) := run_cert (by decide +kernel)
private theorem b163840_9_10 : rowSum 6103515 163840 2470 1153 128=16074 := run_cert (by decide +kernel)
private theorem b163840_8_10 : rowSum 6103515 163840 2470 1025 256=8228 := row_join (v:=6103515) (i:=163840) (s:=2470) (a:=1025) (n:=128) (m:=128) (l:=(-7846)) (r:=16074) b163840_8_9 b163840_9_10
private theorem b163840_7_10 : rowSum 6103515 163840 2470 897 384=(-5706) := row_join (v:=6103515) (i:=163840) (s:=2470) (a:=897) (n:=128) (m:=256) (l:=(-13934)) (r:=8228) b163840_7_8 b163840_8_10
private theorem b163840_5_10 : rowSum 6103515 163840 2470 641 640=(-7867) := row_join (v:=6103515) (i:=163840) (s:=2470) (a:=641) (n:=256) (m:=384) (l:=(-2161)) (r:=(-5706)) b163840_5_7 b163840_7_10
private theorem b163840_0_10 : rowSum 6103515 163840 2470 1 1280=6072 := row_join (v:=6103515) (i:=163840) (s:=2470) (a:=1) (n:=640) (m:=640) (l:=13939) (r:=(-7867)) b163840_0_5 b163840_5_10
private theorem b163840_10_11 : rowSum 6103515 163840 2470 1281 128=19402 := run_cert (by decide +kernel)
private theorem b163840_11_12 : rowSum 6103515 163840 2470 1409 128=(-20464) := run_cert (by decide +kernel)
private theorem b163840_10_12 : rowSum 6103515 163840 2470 1281 256=(-1062) := row_join (v:=6103515) (i:=163840) (s:=2470) (a:=1281) (n:=128) (m:=128) (l:=19402) (r:=(-20464)) b163840_10_11 b163840_11_12
private theorem b163840_12_13 : rowSum 6103515 163840 2470 1537 128=(-14978) := run_cert (by decide +kernel)
private theorem b163840_13_14 : rowSum 6103515 163840 2470 1665 128=2066 := run_cert (by decide +kernel)
private theorem b163840_14_15 : rowSum 6103515 163840 2470 1793 128=7639 := run_cert (by decide +kernel)
private theorem b163840_13_15 : rowSum 6103515 163840 2470 1665 256=9705 := row_join (v:=6103515) (i:=163840) (s:=2470) (a:=1665) (n:=128) (m:=128) (l:=2066) (r:=7639) b163840_13_14 b163840_14_15
private theorem b163840_12_15 : rowSum 6103515 163840 2470 1537 384=(-5273) := row_join (v:=6103515) (i:=163840) (s:=2470) (a:=1537) (n:=128) (m:=256) (l:=(-14978)) (r:=9705) b163840_12_13 b163840_13_15
private theorem b163840_10_15 : rowSum 6103515 163840 2470 1281 640=(-6335) := row_join (v:=6103515) (i:=163840) (s:=2470) (a:=1281) (n:=256) (m:=384) (l:=(-1062)) (r:=(-5273)) b163840_10_12 b163840_12_15
private theorem b163840_15_16 : rowSum 6103515 163840 2470 1921 128=6871 := run_cert (by decide +kernel)
private theorem b163840_16_17 : rowSum 6103515 163840 2470 2049 128=(-4971) := run_cert (by decide +kernel)
private theorem b163840_15_17 : rowSum 6103515 163840 2470 1921 256=1900 := row_join (v:=6103515) (i:=163840) (s:=2470) (a:=1921) (n:=128) (m:=128) (l:=6871) (r:=(-4971)) b163840_15_16 b163840_16_17
private theorem b163840_17_18 : rowSum 6103515 163840 2470 2177 128=(-978) := run_cert (by decide +kernel)
private theorem b163840_18_19 : rowSum 6103515 163840 2470 2305 128=(-584) := run_cert (by decide +kernel)
private theorem b163840_19_20 : rowSum 6103515 163840 2470 2433 38=(-74) := run_cert (by decide +kernel)
private theorem b163840_18_20 : rowSum 6103515 163840 2470 2305 166=(-658) := row_join (v:=6103515) (i:=163840) (s:=2470) (a:=2305) (n:=128) (m:=38) (l:=(-584)) (r:=(-74)) b163840_18_19 b163840_19_20
private theorem b163840_17_20 : rowSum 6103515 163840 2470 2177 294=(-1636) := row_join (v:=6103515) (i:=163840) (s:=2470) (a:=2177) (n:=128) (m:=166) (l:=(-978)) (r:=(-658)) b163840_17_18 b163840_18_20
private theorem b163840_15_20 : rowSum 6103515 163840 2470 1921 550=264 := row_join (v:=6103515) (i:=163840) (s:=2470) (a:=1921) (n:=256) (m:=294) (l:=1900) (r:=(-1636)) b163840_15_17 b163840_17_20
private theorem b163840_10_20 : rowSum 6103515 163840 2470 1281 1190=(-6071) := row_join (v:=6103515) (i:=163840) (s:=2470) (a:=1281) (n:=640) (m:=550) (l:=(-6335)) (r:=264) b163840_10_15 b163840_15_20
private theorem b163840_0_20 : rowSum 6103515 163840 2470 1 2470=1 := row_join (v:=6103515) (i:=163840) (s:=2470) (a:=1) (n:=1280) (m:=1190) (l:=6072) (r:=(-6071)) b163840_0_10 b163840_10_20
theorem r163840 : ValidRow 163840 := by
  have root : 2470 = (A/163840).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b163840_0_20
private theorem b180224_0_1 : rowSum 5548650 180224 2355 1 128=1637 := run_cert (by decide +kernel)
private theorem b180224_1_2 : rowSum 5548650 180224 2355 129 128=24835 := run_cert (by decide +kernel)
private theorem b180224_0_2 : rowSum 5548650 180224 2355 1 256=26472 := row_join (v:=5548650) (i:=180224) (s:=2355) (a:=1) (n:=128) (m:=128) (l:=1637) (r:=24835) b180224_0_1 b180224_1_2
private theorem b180224_2_3 : rowSum 5548650 180224 2355 257 128=(-21912) := run_cert (by decide +kernel)
private theorem b180224_3_4 : rowSum 5548650 180224 2355 385 128=(-20721) := run_cert (by decide +kernel)
private theorem b180224_2_4 : rowSum 5548650 180224 2355 257 256=(-42633) := row_join (v:=5548650) (i:=180224) (s:=2355) (a:=257) (n:=128) (m:=128) (l:=(-21912)) (r:=(-20721)) b180224_2_3 b180224_3_4
private theorem b180224_0_4 : rowSum 5548650 180224 2355 1 512=(-16161) := row_join (v:=5548650) (i:=180224) (s:=2355) (a:=1) (n:=256) (m:=256) (l:=26472) (r:=(-42633)) b180224_0_2 b180224_2_4
private theorem b180224_4_5 : rowSum 5548650 180224 2355 513 128=29084 := run_cert (by decide +kernel)
private theorem b180224_5_6 : rowSum 5548650 180224 2355 641 128=(-10641) := run_cert (by decide +kernel)
private theorem b180224_4_6 : rowSum 5548650 180224 2355 513 256=18443 := row_join (v:=5548650) (i:=180224) (s:=2355) (a:=513) (n:=128) (m:=128) (l:=29084) (r:=(-10641)) b180224_4_5 b180224_5_6
private theorem b180224_6_7 : rowSum 5548650 180224 2355 769 128=7179 := run_cert (by decide +kernel)
private theorem b180224_7_8 : rowSum 5548650 180224 2355 897 128=(-10463) := run_cert (by decide +kernel)
private theorem b180224_8_9 : rowSum 5548650 180224 2355 1025 128=(-6950) := run_cert (by decide +kernel)
private theorem b180224_7_9 : rowSum 5548650 180224 2355 897 256=(-17413) := row_join (v:=5548650) (i:=180224) (s:=2355) (a:=897) (n:=128) (m:=128) (l:=(-10463)) (r:=(-6950)) b180224_7_8 b180224_8_9
private theorem b180224_6_9 : rowSum 5548650 180224 2355 769 384=(-10234) := row_join (v:=5548650) (i:=180224) (s:=2355) (a:=769) (n:=128) (m:=256) (l:=7179) (r:=(-17413)) b180224_6_7 b180224_7_9
private theorem b180224_4_9 : rowSum 5548650 180224 2355 513 640=8209 := row_join (v:=5548650) (i:=180224) (s:=2355) (a:=513) (n:=256) (m:=384) (l:=18443) (r:=(-10234)) b180224_4_6 b180224_6_9
private theorem b180224_0_9 : rowSum 5548650 180224 2355 1 1152=(-7952) := row_join (v:=5548650) (i:=180224) (s:=2355) (a:=1) (n:=512) (m:=640) (l:=(-16161)) (r:=8209) b180224_0_4 b180224_4_9
private theorem b180224_9_10 : rowSum 5548650 180224 2355 1153 128=12952 := run_cert (by decide +kernel)
private theorem b180224_10_11 : rowSum 5548650 180224 2355 1281 128=15402 := run_cert (by decide +kernel)
private theorem b180224_9_11 : rowSum 5548650 180224 2355 1153 256=28354 := row_join (v:=5548650) (i:=180224) (s:=2355) (a:=1153) (n:=128) (m:=128) (l:=12952) (r:=15402) b180224_9_10 b180224_10_11
private theorem b180224_11_12 : rowSum 5548650 180224 2355 1409 128=(-16879) := run_cert (by decide +kernel)
private theorem b180224_12_13 : rowSum 5548650 180224 2355 1537 128=(-10098) := run_cert (by decide +kernel)
private theorem b180224_13_14 : rowSum 5548650 180224 2355 1665 128=2543 := run_cert (by decide +kernel)
private theorem b180224_12_14 : rowSum 5548650 180224 2355 1537 256=(-7555) := row_join (v:=5548650) (i:=180224) (s:=2355) (a:=1537) (n:=128) (m:=128) (l:=(-10098)) (r:=2543) b180224_12_13 b180224_13_14
private theorem b180224_11_14 : rowSum 5548650 180224 2355 1409 384=(-24434) := row_join (v:=5548650) (i:=180224) (s:=2355) (a:=1409) (n:=128) (m:=256) (l:=(-16879)) (r:=(-7555)) b180224_11_12 b180224_12_14
private theorem b180224_9_14 : rowSum 5548650 180224 2355 1153 640=3920 := row_join (v:=5548650) (i:=180224) (s:=2355) (a:=1153) (n:=256) (m:=384) (l:=28354) (r:=(-24434)) b180224_9_11 b180224_11_14
private theorem b180224_14_15 : rowSum 5548650 180224 2355 1793 128=3181 := run_cert (by decide +kernel)
private theorem b180224_15_16 : rowSum 5548650 180224 2355 1921 128=2819 := run_cert (by decide +kernel)
private theorem b180224_14_16 : rowSum 5548650 180224 2355 1793 256=6000 := row_join (v:=5548650) (i:=180224) (s:=2355) (a:=1793) (n:=128) (m:=128) (l:=3181) (r:=2819) b180224_14_15 b180224_15_16
private theorem b180224_16_17 : rowSum 5548650 180224 2355 2049 128=(-1240) := run_cert (by decide +kernel)
private theorem b180224_17_18 : rowSum 5548650 180224 2355 2177 128=(-465) := run_cert (by decide +kernel)
private theorem b180224_18_19 : rowSum 5548650 180224 2355 2305 51=(-262) := run_cert (by decide +kernel)
private theorem b180224_17_19 : rowSum 5548650 180224 2355 2177 179=(-727) := row_join (v:=5548650) (i:=180224) (s:=2355) (a:=2177) (n:=128) (m:=51) (l:=(-465)) (r:=(-262)) b180224_17_18 b180224_18_19
private theorem b180224_16_19 : rowSum 5548650 180224 2355 2049 307=(-1967) := row_join (v:=5548650) (i:=180224) (s:=2355) (a:=2049) (n:=128) (m:=179) (l:=(-1240)) (r:=(-727)) b180224_16_17 b180224_17_19
private theorem b180224_14_19 : rowSum 5548650 180224 2355 1793 563=4033 := row_join (v:=5548650) (i:=180224) (s:=2355) (a:=1793) (n:=256) (m:=307) (l:=6000) (r:=(-1967)) b180224_14_16 b180224_16_19
private theorem b180224_9_19 : rowSum 5548650 180224 2355 1153 1203=7953 := row_join (v:=5548650) (i:=180224) (s:=2355) (a:=1153) (n:=640) (m:=563) (l:=3920) (r:=4033) b180224_9_14 b180224_14_19
private theorem b180224_0_19 : rowSum 5548650 180224 2355 1 2355=1 := row_join (v:=5548650) (i:=180224) (s:=2355) (a:=1) (n:=1152) (m:=1203) (l:=(-7952)) (r:=7953) b180224_0_9 b180224_9_19
theorem r180224 : ValidRow 180224 := by
  have root : 2355 = (A/180224).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b180224_0_19
private theorem b196608_0_1 : rowSum 5086263 196608 2255 1 128=1340 := run_cert (by decide +kernel)
private theorem b196608_1_2 : rowSum 5086263 196608 2255 129 128=23615 := run_cert (by decide +kernel)
private theorem b196608_0_2 : rowSum 5086263 196608 2255 1 256=24955 := row_join (v:=5086263) (i:=196608) (s:=2255) (a:=1) (n:=128) (m:=128) (l:=1340) (r:=23615) b196608_0_1 b196608_1_2
private theorem b196608_2_3 : rowSum 5086263 196608 2255 257 128=(-20487) := run_cert (by decide +kernel)
private theorem b196608_3_4 : rowSum 5086263 196608 2255 385 128=(-19910) := run_cert (by decide +kernel)
private theorem b196608_2_4 : rowSum 5086263 196608 2255 257 256=(-40397) := row_join (v:=5086263) (i:=196608) (s:=2255) (a:=257) (n:=128) (m:=128) (l:=(-20487)) (r:=(-19910)) b196608_2_3 b196608_3_4
private theorem b196608_0_4 : rowSum 5086263 196608 2255 1 512=(-15442) := row_join (v:=5086263) (i:=196608) (s:=2255) (a:=1) (n:=256) (m:=256) (l:=24955) (r:=(-40397)) b196608_0_2 b196608_2_4
private theorem b196608_4_5 : rowSum 5086263 196608 2255 513 128=28281 := run_cert (by decide +kernel)
private theorem b196608_5_6 : rowSum 5086263 196608 2255 641 128=(-11573) := run_cert (by decide +kernel)
private theorem b196608_4_6 : rowSum 5086263 196608 2255 513 256=16708 := row_join (v:=5086263) (i:=196608) (s:=2255) (a:=513) (n:=128) (m:=128) (l:=28281) (r:=(-11573)) b196608_4_5 b196608_5_6
private theorem b196608_6_7 : rowSum 5086263 196608 2255 769 128=7434 := run_cert (by decide +kernel)
private theorem b196608_7_8 : rowSum 5086263 196608 2255 897 128=(-9168) := run_cert (by decide +kernel)
private theorem b196608_8_9 : rowSum 5086263 196608 2255 1025 128=(-6426) := run_cert (by decide +kernel)
private theorem b196608_7_9 : rowSum 5086263 196608 2255 897 256=(-15594) := row_join (v:=5086263) (i:=196608) (s:=2255) (a:=897) (n:=128) (m:=128) (l:=(-9168)) (r:=(-6426)) b196608_7_8 b196608_8_9
private theorem b196608_6_9 : rowSum 5086263 196608 2255 769 384=(-8160) := row_join (v:=5086263) (i:=196608) (s:=2255) (a:=769) (n:=128) (m:=256) (l:=7434) (r:=(-15594)) b196608_6_7 b196608_7_9
private theorem b196608_4_9 : rowSum 5086263 196608 2255 513 640=8548 := row_join (v:=5086263) (i:=196608) (s:=2255) (a:=513) (n:=256) (m:=384) (l:=16708) (r:=(-8160)) b196608_4_6 b196608_6_9
private theorem b196608_0_9 : rowSum 5086263 196608 2255 1 1152=(-6894) := row_join (v:=5086263) (i:=196608) (s:=2255) (a:=1) (n:=512) (m:=640) (l:=(-15442)) (r:=8548) b196608_0_4 b196608_4_9
private theorem b196608_9_10 : rowSum 5086263 196608 2255 1153 128=10108 := run_cert (by decide +kernel)
private theorem b196608_10_11 : rowSum 5086263 196608 2255 1281 128=13645 := run_cert (by decide +kernel)
private theorem b196608_9_11 : rowSum 5086263 196608 2255 1153 256=23753 := row_join (v:=5086263) (i:=196608) (s:=2255) (a:=1153) (n:=128) (m:=128) (l:=10108) (r:=13645) b196608_9_10 b196608_10_11
private theorem b196608_11_12 : rowSum 5086263 196608 2255 1409 128=(-12039) := run_cert (by decide +kernel)
private theorem b196608_12_13 : rowSum 5086263 196608 2255 1537 128=(-8453) := run_cert (by decide +kernel)
private theorem b196608_11_13 : rowSum 5086263 196608 2255 1409 256=(-20492) := row_join (v:=5086263) (i:=196608) (s:=2255) (a:=1409) (n:=128) (m:=128) (l:=(-12039)) (r:=(-8453)) b196608_11_12 b196608_12_13
private theorem b196608_9_13 : rowSum 5086263 196608 2255 1153 512=3261 := row_join (v:=5086263) (i:=196608) (s:=2255) (a:=1153) (n:=256) (m:=256) (l:=23753) (r:=(-20492)) b196608_9_11 b196608_11_13
private theorem b196608_13_14 : rowSum 5086263 196608 2255 1665 128=(-990) := run_cert (by decide +kernel)
private theorem b196608_14_15 : rowSum 5086263 196608 2255 1793 128=2292 := run_cert (by decide +kernel)
private theorem b196608_13_15 : rowSum 5086263 196608 2255 1665 256=1302 := row_join (v:=5086263) (i:=196608) (s:=2255) (a:=1665) (n:=128) (m:=128) (l:=(-990)) (r:=2292) b196608_13_14 b196608_14_15
private theorem b196608_15_16 : rowSum 5086263 196608 2255 1921 128=3844 := run_cert (by decide +kernel)
private theorem b196608_16_17 : rowSum 5086263 196608 2255 2049 128=(-2191) := run_cert (by decide +kernel)
private theorem b196608_17_18 : rowSum 5086263 196608 2255 2177 79=679 := run_cert (by decide +kernel)
private theorem b196608_16_18 : rowSum 5086263 196608 2255 2049 207=(-1512) := row_join (v:=5086263) (i:=196608) (s:=2255) (a:=2049) (n:=128) (m:=79) (l:=(-2191)) (r:=679) b196608_16_17 b196608_17_18
private theorem b196608_15_18 : rowSum 5086263 196608 2255 1921 335=2332 := row_join (v:=5086263) (i:=196608) (s:=2255) (a:=1921) (n:=128) (m:=207) (l:=3844) (r:=(-1512)) b196608_15_16 b196608_16_18
private theorem b196608_13_18 : rowSum 5086263 196608 2255 1665 591=3634 := row_join (v:=5086263) (i:=196608) (s:=2255) (a:=1665) (n:=256) (m:=335) (l:=1302) (r:=2332) b196608_13_15 b196608_15_18
private theorem b196608_9_18 : rowSum 5086263 196608 2255 1153 1103=6895 := row_join (v:=5086263) (i:=196608) (s:=2255) (a:=1153) (n:=512) (m:=591) (l:=3261) (r:=3634) b196608_9_13 b196608_13_18
private theorem b196608_0_18 : rowSum 5086263 196608 2255 1 2255=1 := row_join (v:=5086263) (i:=196608) (s:=2255) (a:=1) (n:=1152) (m:=1103) (l:=(-6894)) (r:=6895) b196608_0_9 b196608_9_18
theorem r196608 : ValidRow 196608 := by
  have root : 2255 = (A/196608).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b196608_0_18
end ButheAnchor.Seven.Diag16384Part002
