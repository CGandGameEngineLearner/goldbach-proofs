import DiagonalCheck
namespace ButheAnchor.Seven.Diag16384Part004
private theorem b376832_0_1 : rowSum 2653702 376832 1629 1 128=1388 := run_cert (by decide +kernel)
private theorem b376832_1_2 : rowSum 2653702 376832 1629 129 128=11949 := run_cert (by decide +kernel)
private theorem b376832_2_3 : rowSum 2653702 376832 1629 257 128=(-10146) := run_cert (by decide +kernel)
private theorem b376832_1_3 : rowSum 2653702 376832 1629 129 256=1803 := row_join (v:=2653702) (i:=376832) (s:=1629) (a:=129) (n:=128) (m:=128) (l:=11949) (r:=(-10146)) b376832_1_2 b376832_2_3
private theorem b376832_0_3 : rowSum 2653702 376832 1629 1 384=3191 := row_join (v:=2653702) (i:=376832) (s:=1629) (a:=1) (n:=128) (m:=256) (l:=1388) (r:=1803) b376832_0_1 b376832_1_3
private theorem b376832_3_4 : rowSum 2653702 376832 1629 385 128=(-9745) := run_cert (by decide +kernel)
private theorem b376832_4_5 : rowSum 2653702 376832 1629 513 128=12861 := run_cert (by decide +kernel)
private theorem b376832_5_6 : rowSum 2653702 376832 1629 641 128=(-5860) := run_cert (by decide +kernel)
private theorem b376832_4_6 : rowSum 2653702 376832 1629 513 256=7001 := row_join (v:=2653702) (i:=376832) (s:=1629) (a:=513) (n:=128) (m:=128) (l:=12861) (r:=(-5860)) b376832_4_5 b376832_5_6
private theorem b376832_3_6 : rowSum 2653702 376832 1629 385 384=(-2744) := row_join (v:=2653702) (i:=376832) (s:=1629) (a:=385) (n:=128) (m:=256) (l:=(-9745)) (r:=7001) b376832_3_4 b376832_4_6
private theorem b376832_0_6 : rowSum 2653702 376832 1629 1 768=447 := row_join (v:=2653702) (i:=376832) (s:=1629) (a:=1) (n:=384) (m:=384) (l:=3191) (r:=(-2744)) b376832_0_3 b376832_3_6
private theorem b376832_6_7 : rowSum 2653702 376832 1629 769 128=4273 := run_cert (by decide +kernel)
private theorem b376832_7_8 : rowSum 2653702 376832 1629 897 128=(-4436) := run_cert (by decide +kernel)
private theorem b376832_8_9 : rowSum 2653702 376832 1629 1025 128=(-3209) := run_cert (by decide +kernel)
private theorem b376832_7_9 : rowSum 2653702 376832 1629 897 256=(-7645) := row_join (v:=2653702) (i:=376832) (s:=1629) (a:=897) (n:=128) (m:=128) (l:=(-4436)) (r:=(-3209)) b376832_7_8 b376832_8_9
private theorem b376832_6_9 : rowSum 2653702 376832 1629 769 384=(-3372) := row_join (v:=2653702) (i:=376832) (s:=1629) (a:=769) (n:=128) (m:=256) (l:=4273) (r:=(-7645)) b376832_6_7 b376832_7_9
private theorem b376832_9_10 : rowSum 2653702 376832 1629 1153 128=3863 := run_cert (by decide +kernel)
private theorem b376832_10_11 : rowSum 2653702 376832 1629 1281 128=3363 := run_cert (by decide +kernel)
private theorem b376832_9_11 : rowSum 2653702 376832 1629 1153 256=7226 := row_join (v:=2653702) (i:=376832) (s:=1629) (a:=1153) (n:=128) (m:=128) (l:=3863) (r:=3363) b376832_9_10 b376832_10_11
private theorem b376832_11_12 : rowSum 2653702 376832 1629 1409 128=(-2809) := run_cert (by decide +kernel)
private theorem b376832_12_13 : rowSum 2653702 376832 1629 1537 93=(-1491) := run_cert (by decide +kernel)
private theorem b376832_11_13 : rowSum 2653702 376832 1629 1409 221=(-4300) := row_join (v:=2653702) (i:=376832) (s:=1629) (a:=1409) (n:=128) (m:=93) (l:=(-2809)) (r:=(-1491)) b376832_11_12 b376832_12_13
private theorem b376832_9_13 : rowSum 2653702 376832 1629 1153 477=2926 := row_join (v:=2653702) (i:=376832) (s:=1629) (a:=1153) (n:=256) (m:=221) (l:=7226) (r:=(-4300)) b376832_9_11 b376832_11_13
private theorem b376832_6_13 : rowSum 2653702 376832 1629 769 861=(-446) := row_join (v:=2653702) (i:=376832) (s:=1629) (a:=769) (n:=384) (m:=477) (l:=(-3372)) (r:=2926) b376832_6_9 b376832_9_13
private theorem b376832_0_13 : rowSum 2653702 376832 1629 1 1629=1 := row_join (v:=2653702) (i:=376832) (s:=1629) (a:=1) (n:=768) (m:=861) (l:=447) (r:=(-446)) b376832_0_6 b376832_6_13
theorem r376832 : ValidRow 376832 := by
  have root : 1629 = (A/376832).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b376832_0_13
private theorem b393216_0_1 : rowSum 2543131 393216 1594 1 128=1551 := run_cert (by decide +kernel)
private theorem b393216_1_2 : rowSum 2543131 393216 1594 129 128=11022 := run_cert (by decide +kernel)
private theorem b393216_2_3 : rowSum 2543131 393216 1594 257 128=(-9694) := run_cert (by decide +kernel)
private theorem b393216_1_3 : rowSum 2543131 393216 1594 129 256=1328 := row_join (v:=2543131) (i:=393216) (s:=1594) (a:=129) (n:=128) (m:=128) (l:=11022) (r:=(-9694)) b393216_1_2 b393216_2_3
private theorem b393216_0_3 : rowSum 2543131 393216 1594 1 384=2879 := row_join (v:=2543131) (i:=393216) (s:=1594) (a:=1) (n:=128) (m:=256) (l:=1551) (r:=1328) b393216_0_1 b393216_1_3
private theorem b393216_3_4 : rowSum 2543131 393216 1594 385 128=(-9044) := run_cert (by decide +kernel)
private theorem b393216_4_5 : rowSum 2543131 393216 1594 513 128=11885 := run_cert (by decide +kernel)
private theorem b393216_5_6 : rowSum 2543131 393216 1594 641 128=(-4715) := run_cert (by decide +kernel)
private theorem b393216_4_6 : rowSum 2543131 393216 1594 513 256=7170 := row_join (v:=2543131) (i:=393216) (s:=1594) (a:=513) (n:=128) (m:=128) (l:=11885) (r:=(-4715)) b393216_4_5 b393216_5_6
private theorem b393216_3_6 : rowSum 2543131 393216 1594 385 384=(-1874) := row_join (v:=2543131) (i:=393216) (s:=1594) (a:=385) (n:=128) (m:=256) (l:=(-9044)) (r:=7170) b393216_3_4 b393216_4_6
private theorem b393216_0_6 : rowSum 2543131 393216 1594 1 768=1005 := row_join (v:=2543131) (i:=393216) (s:=1594) (a:=1) (n:=384) (m:=384) (l:=2879) (r:=(-1874)) b393216_0_3 b393216_3_6
private theorem b393216_6_7 : rowSum 2543131 393216 1594 769 128=2829 := run_cert (by decide +kernel)
private theorem b393216_7_8 : rowSum 2543131 393216 1594 897 128=(-3478) := run_cert (by decide +kernel)
private theorem b393216_8_9 : rowSum 2543131 393216 1594 1025 128=(-2641) := run_cert (by decide +kernel)
private theorem b393216_7_9 : rowSum 2543131 393216 1594 897 256=(-6119) := row_join (v:=2543131) (i:=393216) (s:=1594) (a:=897) (n:=128) (m:=128) (l:=(-3478)) (r:=(-2641)) b393216_7_8 b393216_8_9
private theorem b393216_6_9 : rowSum 2543131 393216 1594 769 384=(-3290) := row_join (v:=2543131) (i:=393216) (s:=1594) (a:=769) (n:=128) (m:=256) (l:=2829) (r:=(-6119)) b393216_6_7 b393216_7_9
private theorem b393216_9_10 : rowSum 2543131 393216 1594 1153 128=3436 := run_cert (by decide +kernel)
private theorem b393216_10_11 : rowSum 2543131 393216 1594 1281 128=2491 := run_cert (by decide +kernel)
private theorem b393216_9_11 : rowSum 2543131 393216 1594 1153 256=5927 := row_join (v:=2543131) (i:=393216) (s:=1594) (a:=1153) (n:=128) (m:=128) (l:=3436) (r:=2491) b393216_9_10 b393216_10_11
private theorem b393216_11_12 : rowSum 2543131 393216 1594 1409 128=(-2868) := run_cert (by decide +kernel)
private theorem b393216_12_13 : rowSum 2543131 393216 1594 1537 58=(-773) := run_cert (by decide +kernel)
private theorem b393216_11_13 : rowSum 2543131 393216 1594 1409 186=(-3641) := row_join (v:=2543131) (i:=393216) (s:=1594) (a:=1409) (n:=128) (m:=58) (l:=(-2868)) (r:=(-773)) b393216_11_12 b393216_12_13
private theorem b393216_9_13 : rowSum 2543131 393216 1594 1153 442=2286 := row_join (v:=2543131) (i:=393216) (s:=1594) (a:=1153) (n:=256) (m:=186) (l:=5927) (r:=(-3641)) b393216_9_11 b393216_11_13
private theorem b393216_6_13 : rowSum 2543131 393216 1594 769 826=(-1004) := row_join (v:=2543131) (i:=393216) (s:=1594) (a:=769) (n:=384) (m:=442) (l:=(-3290)) (r:=2286) b393216_6_9 b393216_9_13
private theorem b393216_0_13 : rowSum 2543131 393216 1594 1 1594=1 := row_join (v:=2543131) (i:=393216) (s:=1594) (a:=1) (n:=768) (m:=826) (l:=1005) (r:=(-1004)) b393216_0_6 b393216_6_13
theorem r393216 : ValidRow 393216 := by
  have root : 1594 = (A/393216).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b393216_0_13
private theorem b409600_0_1 : rowSum 2441406 409600 1562 1 128=1722 := run_cert (by decide +kernel)
private theorem b409600_1_2 : rowSum 2441406 409600 1562 129 128=10024 := run_cert (by decide +kernel)
private theorem b409600_2_3 : rowSum 2441406 409600 1562 257 128=(-9237) := run_cert (by decide +kernel)
private theorem b409600_1_3 : rowSum 2441406 409600 1562 129 256=787 := row_join (v:=2441406) (i:=409600) (s:=1562) (a:=129) (n:=128) (m:=128) (l:=10024) (r:=(-9237)) b409600_1_2 b409600_2_3
private theorem b409600_0_3 : rowSum 2441406 409600 1562 1 384=2509 := row_join (v:=2441406) (i:=409600) (s:=1562) (a:=1) (n:=128) (m:=256) (l:=1722) (r:=787) b409600_0_1 b409600_1_3
private theorem b409600_3_4 : rowSum 2441406 409600 1562 385 128=(-8032) := run_cert (by decide +kernel)
private theorem b409600_4_5 : rowSum 2441406 409600 1562 513 128=10780 := run_cert (by decide +kernel)
private theorem b409600_5_6 : rowSum 2441406 409600 1562 641 128=(-3785) := run_cert (by decide +kernel)
private theorem b409600_4_6 : rowSum 2441406 409600 1562 513 256=6995 := row_join (v:=2441406) (i:=409600) (s:=1562) (a:=513) (n:=128) (m:=128) (l:=10780) (r:=(-3785)) b409600_4_5 b409600_5_6
private theorem b409600_3_6 : rowSum 2441406 409600 1562 385 384=(-1037) := row_join (v:=2441406) (i:=409600) (s:=1562) (a:=385) (n:=128) (m:=256) (l:=(-8032)) (r:=6995) b409600_3_4 b409600_4_6
private theorem b409600_0_6 : rowSum 2441406 409600 1562 1 768=1472 := row_join (v:=2441406) (i:=409600) (s:=1562) (a:=1) (n:=384) (m:=384) (l:=2509) (r:=(-1037)) b409600_0_3 b409600_3_6
private theorem b409600_6_7 : rowSum 2441406 409600 1562 769 128=1563 := run_cert (by decide +kernel)
private theorem b409600_7_8 : rowSum 2441406 409600 1562 897 128=(-3016) := run_cert (by decide +kernel)
private theorem b409600_8_9 : rowSum 2441406 409600 1562 1025 128=(-1947) := run_cert (by decide +kernel)
private theorem b409600_7_9 : rowSum 2441406 409600 1562 897 256=(-4963) := row_join (v:=2441406) (i:=409600) (s:=1562) (a:=897) (n:=128) (m:=128) (l:=(-3016)) (r:=(-1947)) b409600_7_8 b409600_8_9
private theorem b409600_6_9 : rowSum 2441406 409600 1562 769 384=(-3400) := row_join (v:=2441406) (i:=409600) (s:=1562) (a:=769) (n:=128) (m:=256) (l:=1563) (r:=(-4963)) b409600_6_7 b409600_7_9
private theorem b409600_9_10 : rowSum 2441406 409600 1562 1153 128=3072 := run_cert (by decide +kernel)
private theorem b409600_10_11 : rowSum 2441406 409600 1562 1281 128=1550 := run_cert (by decide +kernel)
private theorem b409600_9_11 : rowSum 2441406 409600 1562 1153 256=4622 := row_join (v:=2441406) (i:=409600) (s:=1562) (a:=1153) (n:=128) (m:=128) (l:=3072) (r:=1550) b409600_9_10 b409600_10_11
private theorem b409600_11_12 : rowSum 2441406 409600 1562 1409 128=(-2574) := run_cert (by decide +kernel)
private theorem b409600_12_13 : rowSum 2441406 409600 1562 1537 26=(-119) := run_cert (by decide +kernel)
private theorem b409600_11_13 : rowSum 2441406 409600 1562 1409 154=(-2693) := row_join (v:=2441406) (i:=409600) (s:=1562) (a:=1409) (n:=128) (m:=26) (l:=(-2574)) (r:=(-119)) b409600_11_12 b409600_12_13
private theorem b409600_9_13 : rowSum 2441406 409600 1562 1153 410=1929 := row_join (v:=2441406) (i:=409600) (s:=1562) (a:=1153) (n:=256) (m:=154) (l:=4622) (r:=(-2693)) b409600_9_11 b409600_11_13
private theorem b409600_6_13 : rowSum 2441406 409600 1562 769 794=(-1471) := row_join (v:=2441406) (i:=409600) (s:=1562) (a:=769) (n:=384) (m:=410) (l:=(-3400)) (r:=1929) b409600_6_9 b409600_9_13
private theorem b409600_0_13 : rowSum 2441406 409600 1562 1 1562=1 := row_join (v:=2441406) (i:=409600) (s:=1562) (a:=1) (n:=768) (m:=794) (l:=1472) (r:=(-1471)) b409600_0_6 b409600_6_13
theorem r409600 : ValidRow 409600 := by
  have root : 1562 = (A/409600).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b409600_0_13
private theorem b425984_0_1 : rowSum 2347506 425984 1532 1 128=1732 := run_cert (by decide +kernel)
private theorem b425984_1_2 : rowSum 2347506 425984 1532 129 128=9548 := run_cert (by decide +kernel)
private theorem b425984_2_3 : rowSum 2347506 425984 1532 257 128=(-8920) := run_cert (by decide +kernel)
private theorem b425984_1_3 : rowSum 2347506 425984 1532 129 256=628 := row_join (v:=2347506) (i:=425984) (s:=1532) (a:=129) (n:=128) (m:=128) (l:=9548) (r:=(-8920)) b425984_1_2 b425984_2_3
private theorem b425984_0_3 : rowSum 2347506 425984 1532 1 384=2360 := row_join (v:=2347506) (i:=425984) (s:=1532) (a:=1) (n:=128) (m:=256) (l:=1732) (r:=628) b425984_0_1 b425984_1_3
private theorem b425984_3_4 : rowSum 2347506 425984 1532 385 128=(-7587) := run_cert (by decide +kernel)
private theorem b425984_4_5 : rowSum 2347506 425984 1532 513 128=10120 := run_cert (by decide +kernel)
private theorem b425984_5_6 : rowSum 2347506 425984 1532 641 128=(-3347) := run_cert (by decide +kernel)
private theorem b425984_4_6 : rowSum 2347506 425984 1532 513 256=6773 := row_join (v:=2347506) (i:=425984) (s:=1532) (a:=513) (n:=128) (m:=128) (l:=10120) (r:=(-3347)) b425984_4_5 b425984_5_6
private theorem b425984_3_6 : rowSum 2347506 425984 1532 385 384=(-814) := row_join (v:=2347506) (i:=425984) (s:=1532) (a:=385) (n:=128) (m:=256) (l:=(-7587)) (r:=6773) b425984_3_4 b425984_4_6
private theorem b425984_0_6 : rowSum 2347506 425984 1532 1 768=1546 := row_join (v:=2347506) (i:=425984) (s:=1532) (a:=1) (n:=384) (m:=384) (l:=2360) (r:=(-814)) b425984_0_3 b425984_3_6
private theorem b425984_6_7 : rowSum 2347506 425984 1532 769 128=1479 := run_cert (by decide +kernel)
private theorem b425984_7_8 : rowSum 2347506 425984 1532 897 128=(-2959) := run_cert (by decide +kernel)
private theorem b425984_8_9 : rowSum 2347506 425984 1532 1025 128=(-1565) := run_cert (by decide +kernel)
private theorem b425984_7_9 : rowSum 2347506 425984 1532 897 256=(-4524) := row_join (v:=2347506) (i:=425984) (s:=1532) (a:=897) (n:=128) (m:=128) (l:=(-2959)) (r:=(-1565)) b425984_7_8 b425984_8_9
private theorem b425984_6_9 : rowSum 2347506 425984 1532 769 384=(-3045) := row_join (v:=2347506) (i:=425984) (s:=1532) (a:=769) (n:=128) (m:=256) (l:=1479) (r:=(-4524)) b425984_6_7 b425984_7_9
private theorem b425984_9_10 : rowSum 2347506 425984 1532 1153 128=2471 := run_cert (by decide +kernel)
private theorem b425984_10_11 : rowSum 2347506 425984 1532 1281 128=736 := run_cert (by decide +kernel)
private theorem b425984_11_12 : rowSum 2347506 425984 1532 1409 124=(-1707) := run_cert (by decide +kernel)
private theorem b425984_10_12 : rowSum 2347506 425984 1532 1281 252=(-971) := row_join (v:=2347506) (i:=425984) (s:=1532) (a:=1281) (n:=128) (m:=124) (l:=736) (r:=(-1707)) b425984_10_11 b425984_11_12
private theorem b425984_9_12 : rowSum 2347506 425984 1532 1153 380=1500 := row_join (v:=2347506) (i:=425984) (s:=1532) (a:=1153) (n:=128) (m:=252) (l:=2471) (r:=(-971)) b425984_9_10 b425984_10_12
private theorem b425984_6_12 : rowSum 2347506 425984 1532 769 764=(-1545) := row_join (v:=2347506) (i:=425984) (s:=1532) (a:=769) (n:=384) (m:=380) (l:=(-3045)) (r:=1500) b425984_6_9 b425984_9_12
private theorem b425984_0_12 : rowSum 2347506 425984 1532 1 1532=1 := row_join (v:=2347506) (i:=425984) (s:=1532) (a:=1) (n:=768) (m:=764) (l:=1546) (r:=(-1545)) b425984_0_6 b425984_6_12
theorem r425984 : ValidRow 425984 := by
  have root : 1532 = (A/425984).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b425984_0_12
private theorem b442368_0_1 : rowSum 2260561 442368 1503 1 128=1655 := run_cert (by decide +kernel)
private theorem b442368_1_2 : rowSum 2260561 442368 1503 129 128=9281 := run_cert (by decide +kernel)
private theorem b442368_2_3 : rowSum 2260561 442368 1503 257 128=(-8621) := run_cert (by decide +kernel)
private theorem b442368_1_3 : rowSum 2260561 442368 1503 129 256=660 := row_join (v:=2260561) (i:=442368) (s:=1503) (a:=129) (n:=128) (m:=128) (l:=9281) (r:=(-8621)) b442368_1_2 b442368_2_3
private theorem b442368_0_3 : rowSum 2260561 442368 1503 1 384=2315 := row_join (v:=2260561) (i:=442368) (s:=1503) (a:=1) (n:=128) (m:=256) (l:=1655) (r:=660) b442368_0_1 b442368_1_3
private theorem b442368_3_4 : rowSum 2260561 442368 1503 385 128=(-7303) := run_cert (by decide +kernel)
private theorem b442368_4_5 : rowSum 2260561 442368 1503 513 128=9764 := run_cert (by decide +kernel)
private theorem b442368_5_6 : rowSum 2260561 442368 1503 641 128=(-3472) := run_cert (by decide +kernel)
private theorem b442368_4_6 : rowSum 2260561 442368 1503 513 256=6292 := row_join (v:=2260561) (i:=442368) (s:=1503) (a:=513) (n:=128) (m:=128) (l:=9764) (r:=(-3472)) b442368_4_5 b442368_5_6
private theorem b442368_3_6 : rowSum 2260561 442368 1503 385 384=(-1011) := row_join (v:=2260561) (i:=442368) (s:=1503) (a:=385) (n:=128) (m:=256) (l:=(-7303)) (r:=6292) b442368_3_4 b442368_4_6
private theorem b442368_0_6 : rowSum 2260561 442368 1503 1 768=1304 := row_join (v:=2260561) (i:=442368) (s:=1503) (a:=1) (n:=384) (m:=384) (l:=2315) (r:=(-1011)) b442368_0_3 b442368_3_6
private theorem b442368_6_7 : rowSum 2260561 442368 1503 769 128=1663 := run_cert (by decide +kernel)
private theorem b442368_7_8 : rowSum 2260561 442368 1503 897 128=(-2503) := run_cert (by decide +kernel)
private theorem b442368_8_9 : rowSum 2260561 442368 1503 1025 128=(-1549) := run_cert (by decide +kernel)
private theorem b442368_7_9 : rowSum 2260561 442368 1503 897 256=(-4052) := row_join (v:=2260561) (i:=442368) (s:=1503) (a:=897) (n:=128) (m:=128) (l:=(-2503)) (r:=(-1549)) b442368_7_8 b442368_8_9
private theorem b442368_6_9 : rowSum 2260561 442368 1503 769 384=(-2389) := row_join (v:=2260561) (i:=442368) (s:=1503) (a:=769) (n:=128) (m:=256) (l:=1663) (r:=(-4052)) b442368_6_7 b442368_7_9
private theorem b442368_9_10 : rowSum 2260561 442368 1503 1153 128=1739 := run_cert (by decide +kernel)
private theorem b442368_10_11 : rowSum 2260561 442368 1503 1281 128=91 := run_cert (by decide +kernel)
private theorem b442368_11_12 : rowSum 2260561 442368 1503 1409 95=(-744) := run_cert (by decide +kernel)
private theorem b442368_10_12 : rowSum 2260561 442368 1503 1281 223=(-653) := row_join (v:=2260561) (i:=442368) (s:=1503) (a:=1281) (n:=128) (m:=95) (l:=91) (r:=(-744)) b442368_10_11 b442368_11_12
private theorem b442368_9_12 : rowSum 2260561 442368 1503 1153 351=1086 := row_join (v:=2260561) (i:=442368) (s:=1503) (a:=1153) (n:=128) (m:=223) (l:=1739) (r:=(-653)) b442368_9_10 b442368_10_12
private theorem b442368_6_12 : rowSum 2260561 442368 1503 769 735=(-1303) := row_join (v:=2260561) (i:=442368) (s:=1503) (a:=769) (n:=384) (m:=351) (l:=(-2389)) (r:=1086) b442368_6_9 b442368_9_12
private theorem b442368_0_12 : rowSum 2260561 442368 1503 1 1503=1 := row_join (v:=2260561) (i:=442368) (s:=1503) (a:=1) (n:=768) (m:=735) (l:=1304) (r:=(-1303)) b442368_0_6 b442368_6_12
theorem r442368 : ValidRow 442368 := by
  have root : 1503 = (A/442368).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b442368_0_12
private theorem b458752_0_1 : rowSum 2179827 458752 1476 1 128=1557 := run_cert (by decide +kernel)
private theorem b458752_1_2 : rowSum 2179827 458752 1476 129 128=9223 := run_cert (by decide +kernel)
private theorem b458752_2_3 : rowSum 2179827 458752 1476 257 128=(-8436) := run_cert (by decide +kernel)
private theorem b458752_1_3 : rowSum 2179827 458752 1476 129 256=787 := row_join (v:=2179827) (i:=458752) (s:=1476) (a:=129) (n:=128) (m:=128) (l:=9223) (r:=(-8436)) b458752_1_2 b458752_2_3
private theorem b458752_0_3 : rowSum 2179827 458752 1476 1 384=2344 := row_join (v:=2179827) (i:=458752) (s:=1476) (a:=1) (n:=128) (m:=256) (l:=1557) (r:=787) b458752_0_1 b458752_1_3
private theorem b458752_3_4 : rowSum 2179827 458752 1476 385 128=(-7239) := run_cert (by decide +kernel)
private theorem b458752_4_5 : rowSum 2179827 458752 1476 513 128=9843 := run_cert (by decide +kernel)
private theorem b458752_5_6 : rowSum 2179827 458752 1476 641 128=(-4151) := run_cert (by decide +kernel)
private theorem b458752_4_6 : rowSum 2179827 458752 1476 513 256=5692 := row_join (v:=2179827) (i:=458752) (s:=1476) (a:=513) (n:=128) (m:=128) (l:=9843) (r:=(-4151)) b458752_4_5 b458752_5_6
private theorem b458752_3_6 : rowSum 2179827 458752 1476 385 384=(-1547) := row_join (v:=2179827) (i:=458752) (s:=1476) (a:=385) (n:=128) (m:=256) (l:=(-7239)) (r:=5692) b458752_3_4 b458752_4_6
private theorem b458752_0_6 : rowSum 2179827 458752 1476 1 768=797 := row_join (v:=2179827) (i:=458752) (s:=1476) (a:=1) (n:=384) (m:=384) (l:=2344) (r:=(-1547)) b458752_0_3 b458752_3_6
private theorem b458752_6_7 : rowSum 2179827 458752 1476 769 128=1868 := run_cert (by decide +kernel)
private theorem b458752_7_8 : rowSum 2179827 458752 1476 897 128=(-2013) := run_cert (by decide +kernel)
private theorem b458752_8_9 : rowSum 2179827 458752 1476 1025 128=(-1592) := run_cert (by decide +kernel)
private theorem b458752_7_9 : rowSum 2179827 458752 1476 897 256=(-3605) := row_join (v:=2179827) (i:=458752) (s:=1476) (a:=897) (n:=128) (m:=128) (l:=(-2013)) (r:=(-1592)) b458752_7_8 b458752_8_9
private theorem b458752_6_9 : rowSum 2179827 458752 1476 769 384=(-1737) := row_join (v:=2179827) (i:=458752) (s:=1476) (a:=769) (n:=128) (m:=256) (l:=1868) (r:=(-3605)) b458752_6_7 b458752_7_9
private theorem b458752_9_10 : rowSum 2179827 458752 1476 1153 128=1118 := run_cert (by decide +kernel)
private theorem b458752_10_11 : rowSum 2179827 458752 1476 1281 128=68 := run_cert (by decide +kernel)
private theorem b458752_11_12 : rowSum 2179827 458752 1476 1409 68=(-245) := run_cert (by decide +kernel)
private theorem b458752_10_12 : rowSum 2179827 458752 1476 1281 196=(-177) := row_join (v:=2179827) (i:=458752) (s:=1476) (a:=1281) (n:=128) (m:=68) (l:=68) (r:=(-245)) b458752_10_11 b458752_11_12
private theorem b458752_9_12 : rowSum 2179827 458752 1476 1153 324=941 := row_join (v:=2179827) (i:=458752) (s:=1476) (a:=1153) (n:=128) (m:=196) (l:=1118) (r:=(-177)) b458752_9_10 b458752_10_12
private theorem b458752_6_12 : rowSum 2179827 458752 1476 769 708=(-796) := row_join (v:=2179827) (i:=458752) (s:=1476) (a:=769) (n:=384) (m:=324) (l:=(-1737)) (r:=941) b458752_6_9 b458752_9_12
private theorem b458752_0_12 : rowSum 2179827 458752 1476 1 1476=1 := row_join (v:=2179827) (i:=458752) (s:=1476) (a:=1) (n:=768) (m:=708) (l:=797) (r:=(-796)) b458752_0_6 b458752_6_12
theorem r458752 : ValidRow 458752 := by
  have root : 1476 = (A/458752).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b458752_0_12
private theorem b475136_0_1 : rowSum 2104660 475136 1450 1 128=1446 := run_cert (by decide +kernel)
private theorem b475136_1_2 : rowSum 2104660 475136 1450 129 128=9188 := run_cert (by decide +kernel)
private theorem b475136_2_3 : rowSum 2104660 475136 1450 257 128=(-8209) := run_cert (by decide +kernel)
private theorem b475136_1_3 : rowSum 2104660 475136 1450 129 256=979 := row_join (v:=2104660) (i:=475136) (s:=1450) (a:=129) (n:=128) (m:=128) (l:=9188) (r:=(-8209)) b475136_1_2 b475136_2_3
private theorem b475136_0_3 : rowSum 2104660 475136 1450 1 384=2425 := row_join (v:=2104660) (i:=475136) (s:=1450) (a:=1) (n:=128) (m:=256) (l:=1446) (r:=979) b475136_0_1 b475136_1_3
private theorem b475136_3_4 : rowSum 2104660 475136 1450 385 128=(-7315) := run_cert (by decide +kernel)
private theorem b475136_4_5 : rowSum 2104660 475136 1450 513 128=10032 := run_cert (by decide +kernel)
private theorem b475136_5_6 : rowSum 2104660 475136 1450 641 128=(-4851) := run_cert (by decide +kernel)
private theorem b475136_4_6 : rowSum 2104660 475136 1450 513 256=5181 := row_join (v:=2104660) (i:=475136) (s:=1450) (a:=513) (n:=128) (m:=128) (l:=10032) (r:=(-4851)) b475136_4_5 b475136_5_6
private theorem b475136_3_6 : rowSum 2104660 475136 1450 385 384=(-2134) := row_join (v:=2104660) (i:=475136) (s:=1450) (a:=385) (n:=128) (m:=256) (l:=(-7315)) (r:=5181) b475136_3_4 b475136_4_6
private theorem b475136_0_6 : rowSum 2104660 475136 1450 1 768=291 := row_join (v:=2104660) (i:=475136) (s:=1450) (a:=1) (n:=384) (m:=384) (l:=2425) (r:=(-2134)) b475136_0_3 b475136_3_6
private theorem b475136_6_7 : rowSum 2104660 475136 1450 769 128=2004 := run_cert (by decide +kernel)
private theorem b475136_7_8 : rowSum 2104660 475136 1450 897 128=(-1467) := run_cert (by decide +kernel)
private theorem b475136_8_9 : rowSum 2104660 475136 1450 1025 128=(-1681) := run_cert (by decide +kernel)
private theorem b475136_7_9 : rowSum 2104660 475136 1450 897 256=(-3148) := row_join (v:=2104660) (i:=475136) (s:=1450) (a:=897) (n:=128) (m:=128) (l:=(-1467)) (r:=(-1681)) b475136_7_8 b475136_8_9
private theorem b475136_6_9 : rowSum 2104660 475136 1450 769 384=(-1144) := row_join (v:=2104660) (i:=475136) (s:=1450) (a:=769) (n:=128) (m:=256) (l:=2004) (r:=(-3148)) b475136_6_7 b475136_7_9
private theorem b475136_9_10 : rowSum 2104660 475136 1450 1153 128=534 := run_cert (by decide +kernel)
private theorem b475136_10_11 : rowSum 2104660 475136 1450 1281 128=266 := run_cert (by decide +kernel)
private theorem b475136_11_12 : rowSum 2104660 475136 1450 1409 42=54 := run_cert (by decide +kernel)
private theorem b475136_10_12 : rowSum 2104660 475136 1450 1281 170=320 := row_join (v:=2104660) (i:=475136) (s:=1450) (a:=1281) (n:=128) (m:=42) (l:=266) (r:=54) b475136_10_11 b475136_11_12
private theorem b475136_9_12 : rowSum 2104660 475136 1450 1153 298=854 := row_join (v:=2104660) (i:=475136) (s:=1450) (a:=1153) (n:=128) (m:=170) (l:=534) (r:=320) b475136_9_10 b475136_10_12
private theorem b475136_6_12 : rowSum 2104660 475136 1450 769 682=(-290) := row_join (v:=2104660) (i:=475136) (s:=1450) (a:=769) (n:=384) (m:=298) (l:=(-1144)) (r:=854) b475136_6_9 b475136_9_12
private theorem b475136_0_12 : rowSum 2104660 475136 1450 1 1450=1 := row_join (v:=2104660) (i:=475136) (s:=1450) (a:=1) (n:=768) (m:=682) (l:=291) (r:=(-290)) b475136_0_6 b475136_6_12
theorem r475136 : ValidRow 475136 := by
  have root : 1450 = (A/475136).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b475136_0_12
private theorem b491520_0_1 : rowSum 2034505 491520 1426 1 128=1321 := run_cert (by decide +kernel)
private theorem b491520_1_2 : rowSum 2034505 491520 1426 129 128=9050 := run_cert (by decide +kernel)
private theorem b491520_2_3 : rowSum 2034505 491520 1426 257 128=(-7890) := run_cert (by decide +kernel)
private theorem b491520_1_3 : rowSum 2034505 491520 1426 129 256=1160 := row_join (v:=2034505) (i:=491520) (s:=1426) (a:=129) (n:=128) (m:=128) (l:=9050) (r:=(-7890)) b491520_1_2 b491520_2_3
private theorem b491520_0_3 : rowSum 2034505 491520 1426 1 384=2481 := row_join (v:=2034505) (i:=491520) (s:=1426) (a:=1) (n:=128) (m:=256) (l:=1321) (r:=1160) b491520_0_1 b491520_1_3
private theorem b491520_3_4 : rowSum 2034505 491520 1426 385 128=(-7321) := run_cert (by decide +kernel)
private theorem b491520_4_5 : rowSum 2034505 491520 1426 513 128=10124 := run_cert (by decide +kernel)
private theorem b491520_5_6 : rowSum 2034505 491520 1426 641 128=(-4966) := run_cert (by decide +kernel)
private theorem b491520_4_6 : rowSum 2034505 491520 1426 513 256=5158 := row_join (v:=2034505) (i:=491520) (s:=1426) (a:=513) (n:=128) (m:=128) (l:=10124) (r:=(-4966)) b491520_4_5 b491520_5_6
private theorem b491520_3_6 : rowSum 2034505 491520 1426 385 384=(-2163) := row_join (v:=2034505) (i:=491520) (s:=1426) (a:=385) (n:=128) (m:=256) (l:=(-7321)) (r:=5158) b491520_3_4 b491520_4_6
private theorem b491520_0_6 : rowSum 2034505 491520 1426 1 768=318 := row_join (v:=2034505) (i:=491520) (s:=1426) (a:=1) (n:=384) (m:=384) (l:=2481) (r:=(-2163)) b491520_0_3 b491520_3_6
private theorem b491520_6_7 : rowSum 2034505 491520 1426 769 128=1931 := run_cert (by decide +kernel)
private theorem b491520_7_8 : rowSum 2034505 491520 1426 897 128=(-1206) := run_cert (by decide +kernel)
private theorem b491520_8_9 : rowSum 2034505 491520 1426 1025 128=(-1977) := run_cert (by decide +kernel)
private theorem b491520_7_9 : rowSum 2034505 491520 1426 897 256=(-3183) := row_join (v:=2034505) (i:=491520) (s:=1426) (a:=897) (n:=128) (m:=128) (l:=(-1206)) (r:=(-1977)) b491520_7_8 b491520_8_9
private theorem b491520_6_9 : rowSum 2034505 491520 1426 769 384=(-1252) := row_join (v:=2034505) (i:=491520) (s:=1426) (a:=769) (n:=128) (m:=256) (l:=1931) (r:=(-3183)) b491520_6_7 b491520_7_9
private theorem b491520_9_10 : rowSum 2034505 491520 1426 1153 128=173 := run_cert (by decide +kernel)
private theorem b491520_10_11 : rowSum 2034505 491520 1426 1281 128=602 := run_cert (by decide +kernel)
private theorem b491520_11_12 : rowSum 2034505 491520 1426 1409 18=160 := run_cert (by decide +kernel)
private theorem b491520_10_12 : rowSum 2034505 491520 1426 1281 146=762 := row_join (v:=2034505) (i:=491520) (s:=1426) (a:=1281) (n:=128) (m:=18) (l:=602) (r:=160) b491520_10_11 b491520_11_12
private theorem b491520_9_12 : rowSum 2034505 491520 1426 1153 274=935 := row_join (v:=2034505) (i:=491520) (s:=1426) (a:=1153) (n:=128) (m:=146) (l:=173) (r:=762) b491520_9_10 b491520_10_12
private theorem b491520_6_12 : rowSum 2034505 491520 1426 769 658=(-317) := row_join (v:=2034505) (i:=491520) (s:=1426) (a:=769) (n:=384) (m:=274) (l:=(-1252)) (r:=935) b491520_6_9 b491520_9_12
private theorem b491520_0_12 : rowSum 2034505 491520 1426 1 1426=1 := row_join (v:=2034505) (i:=491520) (s:=1426) (a:=1) (n:=768) (m:=658) (l:=318) (r:=(-317)) b491520_0_6 b491520_6_12
theorem r491520 : ValidRow 491520 := by
  have root : 1426 = (A/491520).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b491520_0_12
private theorem b507904_0_1 : rowSum 1968876 507904 1403 1 128=1238 := run_cert (by decide +kernel)
private theorem b507904_1_2 : rowSum 1968876 507904 1403 129 128=8792 := run_cert (by decide +kernel)
private theorem b507904_0_2 : rowSum 1968876 507904 1403 1 256=10030 := row_join (v:=1968876) (i:=507904) (s:=1403) (a:=1) (n:=128) (m:=128) (l:=1238) (r:=8792) b507904_0_1 b507904_1_2
private theorem b507904_2_3 : rowSum 1968876 507904 1403 257 128=(-7596) := run_cert (by decide +kernel)
private theorem b507904_3_4 : rowSum 1968876 507904 1403 385 128=(-7211) := run_cert (by decide +kernel)
private theorem b507904_4_5 : rowSum 1968876 507904 1403 513 128=9998 := run_cert (by decide +kernel)
private theorem b507904_3_5 : rowSum 1968876 507904 1403 385 256=2787 := row_join (v:=1968876) (i:=507904) (s:=1403) (a:=385) (n:=128) (m:=128) (l:=(-7211)) (r:=9998) b507904_3_4 b507904_4_5
private theorem b507904_2_5 : rowSum 1968876 507904 1403 257 384=(-4809) := row_join (v:=1968876) (i:=507904) (s:=1403) (a:=257) (n:=128) (m:=256) (l:=(-7596)) (r:=2787) b507904_2_3 b507904_3_5
private theorem b507904_0_5 : rowSum 1968876 507904 1403 1 640=5221 := row_join (v:=1968876) (i:=507904) (s:=1403) (a:=1) (n:=256) (m:=384) (l:=10030) (r:=(-4809)) b507904_0_2 b507904_2_5
private theorem b507904_5_6 : rowSum 1968876 507904 1403 641 128=(-4735) := run_cert (by decide +kernel)
private theorem b507904_6_7 : rowSum 1968876 507904 1403 769 128=1944 := run_cert (by decide +kernel)
private theorem b507904_7_8 : rowSum 1968876 507904 1403 897 128=(-1263) := run_cert (by decide +kernel)
private theorem b507904_6_8 : rowSum 1968876 507904 1403 769 256=681 := row_join (v:=1968876) (i:=507904) (s:=1403) (a:=769) (n:=128) (m:=128) (l:=1944) (r:=(-1263)) b507904_6_7 b507904_7_8
private theorem b507904_5_8 : rowSum 1968876 507904 1403 641 384=(-4054) := row_join (v:=1968876) (i:=507904) (s:=1403) (a:=641) (n:=128) (m:=256) (l:=(-4735)) (r:=681) b507904_5_6 b507904_6_8
private theorem b507904_8_9 : rowSum 1968876 507904 1403 1025 128=(-2302) := run_cert (by decide +kernel)
private theorem b507904_9_10 : rowSum 1968876 507904 1403 1153 128=281 := run_cert (by decide +kernel)
private theorem b507904_10_11 : rowSum 1968876 507904 1403 1281 123=855 := run_cert (by decide +kernel)
private theorem b507904_9_11 : rowSum 1968876 507904 1403 1153 251=1136 := row_join (v:=1968876) (i:=507904) (s:=1403) (a:=1153) (n:=128) (m:=123) (l:=281) (r:=855) b507904_9_10 b507904_10_11
private theorem b507904_8_11 : rowSum 1968876 507904 1403 1025 379=(-1166) := row_join (v:=1968876) (i:=507904) (s:=1403) (a:=1025) (n:=128) (m:=251) (l:=(-2302)) (r:=1136) b507904_8_9 b507904_9_11
private theorem b507904_5_11 : rowSum 1968876 507904 1403 641 763=(-5220) := row_join (v:=1968876) (i:=507904) (s:=1403) (a:=641) (n:=384) (m:=379) (l:=(-4054)) (r:=(-1166)) b507904_5_8 b507904_8_11
private theorem b507904_0_11 : rowSum 1968876 507904 1403 1 1403=1 := row_join (v:=1968876) (i:=507904) (s:=1403) (a:=1) (n:=640) (m:=763) (l:=5221) (r:=(-5220)) b507904_0_5 b507904_5_11
theorem r507904 : ValidRow 507904 := by
  have root : 1403 = (A/507904).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b507904_0_11
private theorem b524288_0_1 : rowSum 1907348 524288 1381 1 128=1304 := run_cert (by decide +kernel)
private theorem b524288_1_2 : rowSum 1907348 524288 1381 129 128=8542 := run_cert (by decide +kernel)
private theorem b524288_0_2 : rowSum 1907348 524288 1381 1 256=9846 := row_join (v:=1907348) (i:=524288) (s:=1381) (a:=1) (n:=128) (m:=128) (l:=1304) (r:=8542) b524288_0_1 b524288_1_2
private theorem b524288_2_3 : rowSum 1907348 524288 1381 257 128=(-7429) := run_cert (by decide +kernel)
private theorem b524288_3_4 : rowSum 1907348 524288 1381 385 128=(-7068) := run_cert (by decide +kernel)
private theorem b524288_4_5 : rowSum 1907348 524288 1381 513 128=9627 := run_cert (by decide +kernel)
private theorem b524288_3_5 : rowSum 1907348 524288 1381 385 256=2559 := row_join (v:=1907348) (i:=524288) (s:=1381) (a:=385) (n:=128) (m:=128) (l:=(-7068)) (r:=9627) b524288_3_4 b524288_4_5
private theorem b524288_2_5 : rowSum 1907348 524288 1381 257 384=(-4870) := row_join (v:=1907348) (i:=524288) (s:=1381) (a:=257) (n:=128) (m:=256) (l:=(-7429)) (r:=2559) b524288_2_3 b524288_3_5
private theorem b524288_0_5 : rowSum 1907348 524288 1381 1 640=4976 := row_join (v:=1907348) (i:=524288) (s:=1381) (a:=1) (n:=256) (m:=384) (l:=9846) (r:=(-4870)) b524288_0_2 b524288_2_5
private theorem b524288_5_6 : rowSum 1907348 524288 1381 641 128=(-4500) := run_cert (by decide +kernel)
private theorem b524288_6_7 : rowSum 1907348 524288 1381 769 128=1911 := run_cert (by decide +kernel)
private theorem b524288_7_8 : rowSum 1907348 524288 1381 897 128=(-1282) := run_cert (by decide +kernel)
private theorem b524288_6_8 : rowSum 1907348 524288 1381 769 256=629 := row_join (v:=1907348) (i:=524288) (s:=1381) (a:=769) (n:=128) (m:=128) (l:=1911) (r:=(-1282)) b524288_6_7 b524288_7_8
private theorem b524288_5_8 : rowSum 1907348 524288 1381 641 384=(-3871) := row_join (v:=1907348) (i:=524288) (s:=1381) (a:=641) (n:=128) (m:=256) (l:=(-4500)) (r:=629) b524288_5_6 b524288_6_8
private theorem b524288_8_9 : rowSum 1907348 524288 1381 1025 128=(-2467) := run_cert (by decide +kernel)
private theorem b524288_9_10 : rowSum 1907348 524288 1381 1153 128=494 := run_cert (by decide +kernel)
private theorem b524288_10_11 : rowSum 1907348 524288 1381 1281 101=869 := run_cert (by decide +kernel)
private theorem b524288_9_11 : rowSum 1907348 524288 1381 1153 229=1363 := row_join (v:=1907348) (i:=524288) (s:=1381) (a:=1153) (n:=128) (m:=101) (l:=494) (r:=869) b524288_9_10 b524288_10_11
private theorem b524288_8_11 : rowSum 1907348 524288 1381 1025 357=(-1104) := row_join (v:=1907348) (i:=524288) (s:=1381) (a:=1025) (n:=128) (m:=229) (l:=(-2467)) (r:=1363) b524288_8_9 b524288_9_11
private theorem b524288_5_11 : rowSum 1907348 524288 1381 641 741=(-4975) := row_join (v:=1907348) (i:=524288) (s:=1381) (a:=641) (n:=384) (m:=357) (l:=(-3871)) (r:=(-1104)) b524288_5_8 b524288_8_11
private theorem b524288_0_11 : rowSum 1907348 524288 1381 1 1381=1 := row_join (v:=1907348) (i:=524288) (s:=1381) (a:=1) (n:=640) (m:=741) (l:=4976) (r:=(-4975)) b524288_0_5 b524288_5_11
theorem r524288 : ValidRow 524288 := by
  have root : 1381 = (A/524288).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b524288_0_11
private theorem b540672_0_1 : rowSum 1849550 540672 1359 1 128=1278 := run_cert (by decide +kernel)
private theorem b540672_1_2 : rowSum 1849550 540672 1359 129 128=8261 := run_cert (by decide +kernel)
private theorem b540672_0_2 : rowSum 1849550 540672 1359 1 256=9539 := row_join (v:=1849550) (i:=540672) (s:=1359) (a:=1) (n:=128) (m:=128) (l:=1278) (r:=8261) b540672_0_1 b540672_1_2
private theorem b540672_2_3 : rowSum 1849550 540672 1359 257 128=(-7026) := run_cert (by decide +kernel)
private theorem b540672_3_4 : rowSum 1849550 540672 1359 385 128=(-7054) := run_cert (by decide +kernel)
private theorem b540672_4_5 : rowSum 1849550 540672 1359 513 128=9053 := run_cert (by decide +kernel)
private theorem b540672_3_5 : rowSum 1849550 540672 1359 385 256=1999 := row_join (v:=1849550) (i:=540672) (s:=1359) (a:=385) (n:=128) (m:=128) (l:=(-7054)) (r:=9053) b540672_3_4 b540672_4_5
private theorem b540672_2_5 : rowSum 1849550 540672 1359 257 384=(-5027) := row_join (v:=1849550) (i:=540672) (s:=1359) (a:=257) (n:=128) (m:=256) (l:=(-7026)) (r:=1999) b540672_2_3 b540672_3_5
private theorem b540672_0_5 : rowSum 1849550 540672 1359 1 640=4512 := row_join (v:=1849550) (i:=540672) (s:=1359) (a:=1) (n:=256) (m:=384) (l:=9539) (r:=(-5027)) b540672_0_2 b540672_2_5
private theorem b540672_5_6 : rowSum 1849550 540672 1359 641 128=(-4280) := run_cert (by decide +kernel)
private theorem b540672_6_7 : rowSum 1849550 540672 1359 769 128=2166 := run_cert (by decide +kernel)
private theorem b540672_7_8 : rowSum 1849550 540672 1359 897 128=(-1329) := run_cert (by decide +kernel)
private theorem b540672_6_8 : rowSum 1849550 540672 1359 769 256=837 := row_join (v:=1849550) (i:=540672) (s:=1359) (a:=769) (n:=128) (m:=128) (l:=2166) (r:=(-1329)) b540672_6_7 b540672_7_8
private theorem b540672_5_8 : rowSum 1849550 540672 1359 641 384=(-3443) := row_join (v:=1849550) (i:=540672) (s:=1359) (a:=641) (n:=128) (m:=256) (l:=(-4280)) (r:=837) b540672_5_6 b540672_6_8
private theorem b540672_8_9 : rowSum 1849550 540672 1359 1025 128=(-2699) := run_cert (by decide +kernel)
private theorem b540672_9_10 : rowSum 1849550 540672 1359 1153 128=913 := run_cert (by decide +kernel)
private theorem b540672_10_11 : rowSum 1849550 540672 1359 1281 79=718 := run_cert (by decide +kernel)
private theorem b540672_9_11 : rowSum 1849550 540672 1359 1153 207=1631 := row_join (v:=1849550) (i:=540672) (s:=1359) (a:=1153) (n:=128) (m:=79) (l:=913) (r:=718) b540672_9_10 b540672_10_11
private theorem b540672_8_11 : rowSum 1849550 540672 1359 1025 335=(-1068) := row_join (v:=1849550) (i:=540672) (s:=1359) (a:=1025) (n:=128) (m:=207) (l:=(-2699)) (r:=1631) b540672_8_9 b540672_9_11
private theorem b540672_5_11 : rowSum 1849550 540672 1359 641 719=(-4511) := row_join (v:=1849550) (i:=540672) (s:=1359) (a:=641) (n:=384) (m:=335) (l:=(-3443)) (r:=(-1068)) b540672_5_8 b540672_8_11
private theorem b540672_0_11 : rowSum 1849550 540672 1359 1 1359=1 := row_join (v:=1849550) (i:=540672) (s:=1359) (a:=1) (n:=640) (m:=719) (l:=4512) (r:=(-4511)) b540672_0_5 b540672_5_11
theorem r540672 : ValidRow 540672 := by
  have root : 1359 = (A/540672).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b540672_0_11
private theorem b557056_0_1 : rowSum 1795151 557056 1339 1 128=1323 := run_cert (by decide +kernel)
private theorem b557056_1_2 : rowSum 1795151 557056 1339 129 128=7870 := run_cert (by decide +kernel)
private theorem b557056_0_2 : rowSum 1795151 557056 1339 1 256=9193 := row_join (v:=1795151) (i:=557056) (s:=1339) (a:=1) (n:=128) (m:=128) (l:=1323) (r:=7870) b557056_0_1 b557056_1_2
private theorem b557056_2_3 : rowSum 1795151 557056 1339 257 128=(-6653) := run_cert (by decide +kernel)
private theorem b557056_3_4 : rowSum 1795151 557056 1339 385 128=(-6755) := run_cert (by decide +kernel)
private theorem b557056_4_5 : rowSum 1795151 557056 1339 513 128=8209 := run_cert (by decide +kernel)
private theorem b557056_3_5 : rowSum 1795151 557056 1339 385 256=1454 := row_join (v:=1795151) (i:=557056) (s:=1339) (a:=385) (n:=128) (m:=128) (l:=(-6755)) (r:=8209) b557056_3_4 b557056_4_5
private theorem b557056_2_5 : rowSum 1795151 557056 1339 257 384=(-5199) := row_join (v:=1795151) (i:=557056) (s:=1339) (a:=257) (n:=128) (m:=256) (l:=(-6653)) (r:=1454) b557056_2_3 b557056_3_5
private theorem b557056_0_5 : rowSum 1795151 557056 1339 1 640=3994 := row_join (v:=1795151) (i:=557056) (s:=1339) (a:=1) (n:=256) (m:=384) (l:=9193) (r:=(-5199)) b557056_0_2 b557056_2_5
private theorem b557056_5_6 : rowSum 1795151 557056 1339 641 128=(-3869) := run_cert (by decide +kernel)
private theorem b557056_6_7 : rowSum 1795151 557056 1339 769 128=2285 := run_cert (by decide +kernel)
private theorem b557056_7_8 : rowSum 1795151 557056 1339 897 128=(-1558) := run_cert (by decide +kernel)
private theorem b557056_6_8 : rowSum 1795151 557056 1339 769 256=727 := row_join (v:=1795151) (i:=557056) (s:=1339) (a:=769) (n:=128) (m:=128) (l:=2285) (r:=(-1558)) b557056_6_7 b557056_7_8
private theorem b557056_5_8 : rowSum 1795151 557056 1339 641 384=(-3142) := row_join (v:=1795151) (i:=557056) (s:=1339) (a:=641) (n:=128) (m:=256) (l:=(-3869)) (r:=727) b557056_5_6 b557056_6_8
private theorem b557056_8_9 : rowSum 1795151 557056 1339 1025 128=(-2481) := run_cert (by decide +kernel)
private theorem b557056_9_10 : rowSum 1795151 557056 1339 1153 128=1299 := run_cert (by decide +kernel)
private theorem b557056_10_11 : rowSum 1795151 557056 1339 1281 59=331 := run_cert (by decide +kernel)
private theorem b557056_9_11 : rowSum 1795151 557056 1339 1153 187=1630 := row_join (v:=1795151) (i:=557056) (s:=1339) (a:=1153) (n:=128) (m:=59) (l:=1299) (r:=331) b557056_9_10 b557056_10_11
private theorem b557056_8_11 : rowSum 1795151 557056 1339 1025 315=(-851) := row_join (v:=1795151) (i:=557056) (s:=1339) (a:=1025) (n:=128) (m:=187) (l:=(-2481)) (r:=1630) b557056_8_9 b557056_9_11
private theorem b557056_5_11 : rowSum 1795151 557056 1339 641 699=(-3993) := row_join (v:=1795151) (i:=557056) (s:=1339) (a:=641) (n:=384) (m:=315) (l:=(-3142)) (r:=(-851)) b557056_5_8 b557056_8_11
private theorem b557056_0_11 : rowSum 1795151 557056 1339 1 1339=1 := row_join (v:=1795151) (i:=557056) (s:=1339) (a:=1) (n:=640) (m:=699) (l:=3994) (r:=(-3993)) b557056_0_5 b557056_5_11
theorem r557056 : ValidRow 557056 := by
  have root : 1339 = (A/557056).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b557056_0_11
private theorem b573440_0_1 : rowSum 1743861 573440 1320 1 128=1344 := run_cert (by decide +kernel)
private theorem b573440_1_2 : rowSum 1743861 573440 1320 129 128=7479 := run_cert (by decide +kernel)
private theorem b573440_0_2 : rowSum 1743861 573440 1320 1 256=8823 := row_join (v:=1743861) (i:=573440) (s:=1320) (a:=1) (n:=128) (m:=128) (l:=1344) (r:=7479) b573440_0_1 b573440_1_2
private theorem b573440_2_3 : rowSum 1743861 573440 1320 257 128=(-6344) := run_cert (by decide +kernel)
private theorem b573440_3_4 : rowSum 1743861 573440 1320 385 128=(-6298) := run_cert (by decide +kernel)
private theorem b573440_4_5 : rowSum 1743861 573440 1320 513 128=7440 := run_cert (by decide +kernel)
private theorem b573440_3_5 : rowSum 1743861 573440 1320 385 256=1142 := row_join (v:=1743861) (i:=573440) (s:=1320) (a:=385) (n:=128) (m:=128) (l:=(-6298)) (r:=7440) b573440_3_4 b573440_4_5
private theorem b573440_2_5 : rowSum 1743861 573440 1320 257 384=(-5202) := row_join (v:=1743861) (i:=573440) (s:=1320) (a:=257) (n:=128) (m:=256) (l:=(-6344)) (r:=1142) b573440_2_3 b573440_3_5
private theorem b573440_0_5 : rowSum 1743861 573440 1320 1 640=3621 := row_join (v:=1743861) (i:=573440) (s:=1320) (a:=1) (n:=256) (m:=384) (l:=8823) (r:=(-5202)) b573440_0_2 b573440_2_5
private theorem b573440_5_6 : rowSum 1743861 573440 1320 641 128=(-3412) := run_cert (by decide +kernel)
private theorem b573440_6_7 : rowSum 1743861 573440 1320 769 128=2264 := run_cert (by decide +kernel)
private theorem b573440_7_8 : rowSum 1743861 573440 1320 897 128=(-1839) := run_cert (by decide +kernel)
private theorem b573440_6_8 : rowSum 1743861 573440 1320 769 256=425 := row_join (v:=1743861) (i:=573440) (s:=1320) (a:=769) (n:=128) (m:=128) (l:=2264) (r:=(-1839)) b573440_6_7 b573440_7_8
private theorem b573440_5_8 : rowSum 1743861 573440 1320 641 384=(-2987) := row_join (v:=1743861) (i:=573440) (s:=1320) (a:=641) (n:=128) (m:=256) (l:=(-3412)) (r:=425) b573440_5_6 b573440_6_8
private theorem b573440_8_9 : rowSum 1743861 573440 1320 1025 128=(-2108) := run_cert (by decide +kernel)
private theorem b573440_9_10 : rowSum 1743861 573440 1320 1153 128=1409 := run_cert (by decide +kernel)
private theorem b573440_10_11 : rowSum 1743861 573440 1320 1281 40=66 := run_cert (by decide +kernel)
private theorem b573440_9_11 : rowSum 1743861 573440 1320 1153 168=1475 := row_join (v:=1743861) (i:=573440) (s:=1320) (a:=1153) (n:=128) (m:=40) (l:=1409) (r:=66) b573440_9_10 b573440_10_11
private theorem b573440_8_11 : rowSum 1743861 573440 1320 1025 296=(-633) := row_join (v:=1743861) (i:=573440) (s:=1320) (a:=1025) (n:=128) (m:=168) (l:=(-2108)) (r:=1475) b573440_8_9 b573440_9_11
private theorem b573440_5_11 : rowSum 1743861 573440 1320 641 680=(-3620) := row_join (v:=1743861) (i:=573440) (s:=1320) (a:=641) (n:=384) (m:=296) (l:=(-2987)) (r:=(-633)) b573440_5_8 b573440_8_11
private theorem b573440_0_11 : rowSum 1743861 573440 1320 1 1320=1 := row_join (v:=1743861) (i:=573440) (s:=1320) (a:=1) (n:=640) (m:=680) (l:=3621) (r:=(-3620)) b573440_0_5 b573440_5_11
theorem r573440 : ValidRow 573440 := by
  have root : 1320 = (A/573440).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b573440_0_11
end ButheAnchor.Seven.Diag16384Part004
