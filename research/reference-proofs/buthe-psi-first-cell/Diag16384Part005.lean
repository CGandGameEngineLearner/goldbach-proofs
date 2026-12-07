import DiagonalCheck
namespace ButheAnchor.Seven.Diag16384Part005
private theorem b589824_0_1 : rowSum 1695421 589824 1302 1 128=1358 := run_cert (by decide +kernel)
private theorem b589824_1_2 : rowSum 1695421 589824 1302 129 128=7172 := run_cert (by decide +kernel)
private theorem b589824_0_2 : rowSum 1695421 589824 1302 1 256=8530 := row_join (v:=1695421) (i:=589824) (s:=1302) (a:=1) (n:=128) (m:=128) (l:=1358) (r:=7172) b589824_0_1 b589824_1_2
private theorem b589824_2_3 : rowSum 1695421 589824 1302 257 128=(-6134) := run_cert (by decide +kernel)
private theorem b589824_3_4 : rowSum 1695421 589824 1302 385 128=(-5785) := run_cert (by decide +kernel)
private theorem b589824_4_5 : rowSum 1695421 589824 1302 513 128=6969 := run_cert (by decide +kernel)
private theorem b589824_3_5 : rowSum 1695421 589824 1302 385 256=1184 := row_join (v:=1695421) (i:=589824) (s:=1302) (a:=385) (n:=128) (m:=128) (l:=(-5785)) (r:=6969) b589824_3_4 b589824_4_5
private theorem b589824_2_5 : rowSum 1695421 589824 1302 257 384=(-4950) := row_join (v:=1695421) (i:=589824) (s:=1302) (a:=257) (n:=128) (m:=256) (l:=(-6134)) (r:=1184) b589824_2_3 b589824_3_5
private theorem b589824_0_5 : rowSum 1695421 589824 1302 1 640=3580 := row_join (v:=1695421) (i:=589824) (s:=1302) (a:=1) (n:=256) (m:=384) (l:=8530) (r:=(-4950)) b589824_0_2 b589824_2_5
private theorem b589824_5_6 : rowSum 1695421 589824 1302 641 128=(-3137) := run_cert (by decide +kernel)
private theorem b589824_6_7 : rowSum 1695421 589824 1302 769 128=1899 := run_cert (by decide +kernel)
private theorem b589824_7_8 : rowSum 1695421 589824 1302 897 128=(-1966) := run_cert (by decide +kernel)
private theorem b589824_6_8 : rowSum 1695421 589824 1302 769 256=(-67) := row_join (v:=1695421) (i:=589824) (s:=1302) (a:=769) (n:=128) (m:=128) (l:=1899) (r:=(-1966)) b589824_6_7 b589824_7_8
private theorem b589824_5_8 : rowSum 1695421 589824 1302 641 384=(-3204) := row_join (v:=1695421) (i:=589824) (s:=1302) (a:=641) (n:=128) (m:=256) (l:=(-3137)) (r:=(-67)) b589824_5_6 b589824_6_8
private theorem b589824_8_9 : rowSum 1695421 589824 1302 1025 128=(-1681) := run_cert (by decide +kernel)
private theorem b589824_9_10 : rowSum 1695421 589824 1302 1153 128=1337 := run_cert (by decide +kernel)
private theorem b589824_10_11 : rowSum 1695421 589824 1302 1281 22=(-31) := run_cert (by decide +kernel)
private theorem b589824_9_11 : rowSum 1695421 589824 1302 1153 150=1306 := row_join (v:=1695421) (i:=589824) (s:=1302) (a:=1153) (n:=128) (m:=22) (l:=1337) (r:=(-31)) b589824_9_10 b589824_10_11
private theorem b589824_8_11 : rowSum 1695421 589824 1302 1025 278=(-375) := row_join (v:=1695421) (i:=589824) (s:=1302) (a:=1025) (n:=128) (m:=150) (l:=(-1681)) (r:=1306) b589824_8_9 b589824_9_11
private theorem b589824_5_11 : rowSum 1695421 589824 1302 641 662=(-3579) := row_join (v:=1695421) (i:=589824) (s:=1302) (a:=641) (n:=384) (m:=278) (l:=(-3204)) (r:=(-375)) b589824_5_8 b589824_8_11
private theorem b589824_0_11 : rowSum 1695421 589824 1302 1 1302=1 := row_join (v:=1695421) (i:=589824) (s:=1302) (a:=1) (n:=640) (m:=662) (l:=3580) (r:=(-3579)) b589824_0_5 b589824_5_11
theorem r589824 : ValidRow 589824 := by
  have root : 1302 = (A/589824).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b589824_0_11
private theorem b606208_0_1 : rowSum 1649598 606208 1284 1 128=1339 := run_cert (by decide +kernel)
private theorem b606208_1_2 : rowSum 1649598 606208 1284 129 128=6866 := run_cert (by decide +kernel)
private theorem b606208_0_2 : rowSum 1649598 606208 1284 1 256=8205 := row_join (v:=1649598) (i:=606208) (s:=1284) (a:=1) (n:=128) (m:=128) (l:=1339) (r:=6866) b606208_0_1 b606208_1_2
private theorem b606208_2_3 : rowSum 1649598 606208 1284 257 128=(-5930) := run_cert (by decide +kernel)
private theorem b606208_3_4 : rowSum 1649598 606208 1284 385 128=(-5285) := run_cert (by decide +kernel)
private theorem b606208_4_5 : rowSum 1649598 606208 1284 513 128=6596 := run_cert (by decide +kernel)
private theorem b606208_3_5 : rowSum 1649598 606208 1284 385 256=1311 := row_join (v:=1649598) (i:=606208) (s:=1284) (a:=385) (n:=128) (m:=128) (l:=(-5285)) (r:=6596) b606208_3_4 b606208_4_5
private theorem b606208_2_5 : rowSum 1649598 606208 1284 257 384=(-4619) := row_join (v:=1649598) (i:=606208) (s:=1284) (a:=257) (n:=128) (m:=256) (l:=(-5930)) (r:=1311) b606208_2_3 b606208_3_5
private theorem b606208_0_5 : rowSum 1649598 606208 1284 1 640=3586 := row_join (v:=1649598) (i:=606208) (s:=1284) (a:=1) (n:=256) (m:=384) (l:=8205) (r:=(-4619)) b606208_0_2 b606208_2_5
private theorem b606208_5_6 : rowSum 1649598 606208 1284 641 128=(-3096) := run_cert (by decide +kernel)
private theorem b606208_6_7 : rowSum 1649598 606208 1284 769 128=1733 := run_cert (by decide +kernel)
private theorem b606208_7_8 : rowSum 1649598 606208 1284 897 128=(-2143) := run_cert (by decide +kernel)
private theorem b606208_6_8 : rowSum 1649598 606208 1284 769 256=(-410) := row_join (v:=1649598) (i:=606208) (s:=1284) (a:=769) (n:=128) (m:=128) (l:=1733) (r:=(-2143)) b606208_6_7 b606208_7_8
private theorem b606208_5_8 : rowSum 1649598 606208 1284 641 384=(-3506) := row_join (v:=1649598) (i:=606208) (s:=1284) (a:=641) (n:=128) (m:=256) (l:=(-3096)) (r:=(-410)) b606208_5_6 b606208_6_8
private theorem b606208_8_9 : rowSum 1649598 606208 1284 1025 128=(-1109) := run_cert (by decide +kernel)
private theorem b606208_9_10 : rowSum 1649598 606208 1284 1153 128=1031 := run_cert (by decide +kernel)
private theorem b606208_10_11 : rowSum 1649598 606208 1284 1281 4=(-1) := run_cert (by decide +kernel)
private theorem b606208_9_11 : rowSum 1649598 606208 1284 1153 132=1030 := row_join (v:=1649598) (i:=606208) (s:=1284) (a:=1153) (n:=128) (m:=4) (l:=1031) (r:=(-1)) b606208_9_10 b606208_10_11
private theorem b606208_8_11 : rowSum 1649598 606208 1284 1025 260=(-79) := row_join (v:=1649598) (i:=606208) (s:=1284) (a:=1025) (n:=128) (m:=132) (l:=(-1109)) (r:=1030) b606208_8_9 b606208_9_11
private theorem b606208_5_11 : rowSum 1649598 606208 1284 641 644=(-3585) := row_join (v:=1649598) (i:=606208) (s:=1284) (a:=641) (n:=384) (m:=260) (l:=(-3506)) (r:=(-79)) b606208_5_8 b606208_8_11
private theorem b606208_0_11 : rowSum 1649598 606208 1284 1 1284=1 := row_join (v:=1649598) (i:=606208) (s:=1284) (a:=1) (n:=640) (m:=644) (l:=3586) (r:=(-3585)) b606208_0_5 b606208_5_11
theorem r606208 : ValidRow 606208 := by
  have root : 1284 = (A/606208).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b606208_0_11
private theorem b622592_0_1 : rowSum 1606188 622592 1267 1 128=1344 := run_cert (by decide +kernel)
private theorem b622592_1_2 : rowSum 1606188 622592 1267 129 128=6522 := run_cert (by decide +kernel)
private theorem b622592_0_2 : rowSum 1606188 622592 1267 1 256=7866 := row_join (v:=1606188) (i:=622592) (s:=1267) (a:=1) (n:=128) (m:=128) (l:=1344) (r:=6522) b622592_0_1 b622592_1_2
private theorem b622592_2_3 : rowSum 1606188 622592 1267 257 128=(-5738) := run_cert (by decide +kernel)
private theorem b622592_3_4 : rowSum 1606188 622592 1267 385 128=(-4864) := run_cert (by decide +kernel)
private theorem b622592_4_5 : rowSum 1606188 622592 1267 513 128=6240 := run_cert (by decide +kernel)
private theorem b622592_3_5 : rowSum 1606188 622592 1267 385 256=1376 := row_join (v:=1606188) (i:=622592) (s:=1267) (a:=385) (n:=128) (m:=128) (l:=(-4864)) (r:=6240) b622592_3_4 b622592_4_5
private theorem b622592_2_5 : rowSum 1606188 622592 1267 257 384=(-4362) := row_join (v:=1606188) (i:=622592) (s:=1267) (a:=257) (n:=128) (m:=256) (l:=(-5738)) (r:=1376) b622592_2_3 b622592_3_5
private theorem b622592_0_5 : rowSum 1606188 622592 1267 1 640=3504 := row_join (v:=1606188) (i:=622592) (s:=1267) (a:=1) (n:=256) (m:=384) (l:=7866) (r:=(-4362)) b622592_0_2 b622592_2_5
private theorem b622592_5_6 : rowSum 1606188 622592 1267 641 128=(-2964) := run_cert (by decide +kernel)
private theorem b622592_6_7 : rowSum 1606188 622592 1267 769 128=1510 := run_cert (by decide +kernel)
private theorem b622592_5_7 : rowSum 1606188 622592 1267 641 256=(-1454) := row_join (v:=1606188) (i:=622592) (s:=1267) (a:=641) (n:=128) (m:=128) (l:=(-2964)) (r:=1510) b622592_5_6 b622592_6_7
private theorem b622592_7_8 : rowSum 1606188 622592 1267 897 128=(-2044) := run_cert (by decide +kernel)
private theorem b622592_8_9 : rowSum 1606188 622592 1267 1025 128=(-588) := run_cert (by decide +kernel)
private theorem b622592_9_10 : rowSum 1606188 622592 1267 1153 115=583 := run_cert (by decide +kernel)
private theorem b622592_8_10 : rowSum 1606188 622592 1267 1025 243=(-5) := row_join (v:=1606188) (i:=622592) (s:=1267) (a:=1025) (n:=128) (m:=115) (l:=(-588)) (r:=583) b622592_8_9 b622592_9_10
private theorem b622592_7_10 : rowSum 1606188 622592 1267 897 371=(-2049) := row_join (v:=1606188) (i:=622592) (s:=1267) (a:=897) (n:=128) (m:=243) (l:=(-2044)) (r:=(-5)) b622592_7_8 b622592_8_10
private theorem b622592_5_10 : rowSum 1606188 622592 1267 641 627=(-3503) := row_join (v:=1606188) (i:=622592) (s:=1267) (a:=641) (n:=256) (m:=371) (l:=(-1454)) (r:=(-2049)) b622592_5_7 b622592_7_10
private theorem b622592_0_10 : rowSum 1606188 622592 1267 1 1267=1 := row_join (v:=1606188) (i:=622592) (s:=1267) (a:=1) (n:=640) (m:=627) (l:=3504) (r:=(-3503)) b622592_0_5 b622592_5_10
theorem r622592 : ValidRow 622592 := by
  have root : 1267 = (A/622592).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b622592_0_10
private theorem b638976_0_1 : rowSum 1565004 638976 1251 1 128=1375 := run_cert (by decide +kernel)
private theorem b638976_1_2 : rowSum 1565004 638976 1251 129 128=6253 := run_cert (by decide +kernel)
private theorem b638976_0_2 : rowSum 1565004 638976 1251 1 256=7628 := row_join (v:=1565004) (i:=638976) (s:=1251) (a:=1) (n:=128) (m:=128) (l:=1375) (r:=6253) b638976_0_1 b638976_1_2
private theorem b638976_2_3 : rowSum 1565004 638976 1251 257 128=(-5683) := run_cert (by decide +kernel)
private theorem b638976_3_4 : rowSum 1565004 638976 1251 385 128=(-4548) := run_cert (by decide +kernel)
private theorem b638976_4_5 : rowSum 1565004 638976 1251 513 128=5903 := run_cert (by decide +kernel)
private theorem b638976_3_5 : rowSum 1565004 638976 1251 385 256=1355 := row_join (v:=1565004) (i:=638976) (s:=1251) (a:=385) (n:=128) (m:=128) (l:=(-4548)) (r:=5903) b638976_3_4 b638976_4_5
private theorem b638976_2_5 : rowSum 1565004 638976 1251 257 384=(-4328) := row_join (v:=1565004) (i:=638976) (s:=1251) (a:=257) (n:=128) (m:=256) (l:=(-5683)) (r:=1355) b638976_2_3 b638976_3_5
private theorem b638976_0_5 : rowSum 1565004 638976 1251 1 640=3300 := row_join (v:=1565004) (i:=638976) (s:=1251) (a:=1) (n:=256) (m:=384) (l:=7628) (r:=(-4328)) b638976_0_2 b638976_2_5
private theorem b638976_5_6 : rowSum 1565004 638976 1251 641 128=(-2640) := run_cert (by decide +kernel)
private theorem b638976_6_7 : rowSum 1565004 638976 1251 769 128=1127 := run_cert (by decide +kernel)
private theorem b638976_5_7 : rowSum 1565004 638976 1251 641 256=(-1513) := row_join (v:=1565004) (i:=638976) (s:=1251) (a:=641) (n:=128) (m:=128) (l:=(-2640)) (r:=1127) b638976_5_6 b638976_6_7
private theorem b638976_7_8 : rowSum 1565004 638976 1251 897 128=(-1759) := run_cert (by decide +kernel)
private theorem b638976_8_9 : rowSum 1565004 638976 1251 1025 128=(-311) := run_cert (by decide +kernel)
private theorem b638976_9_10 : rowSum 1565004 638976 1251 1153 99=284 := run_cert (by decide +kernel)
private theorem b638976_8_10 : rowSum 1565004 638976 1251 1025 227=(-27) := row_join (v:=1565004) (i:=638976) (s:=1251) (a:=1025) (n:=128) (m:=99) (l:=(-311)) (r:=284) b638976_8_9 b638976_9_10
private theorem b638976_7_10 : rowSum 1565004 638976 1251 897 355=(-1786) := row_join (v:=1565004) (i:=638976) (s:=1251) (a:=897) (n:=128) (m:=227) (l:=(-1759)) (r:=(-27)) b638976_7_8 b638976_8_10
private theorem b638976_5_10 : rowSum 1565004 638976 1251 641 611=(-3299) := row_join (v:=1565004) (i:=638976) (s:=1251) (a:=641) (n:=256) (m:=355) (l:=(-1513)) (r:=(-1786)) b638976_5_7 b638976_7_10
private theorem b638976_0_10 : rowSum 1565004 638976 1251 1 1251=1 := row_join (v:=1565004) (i:=638976) (s:=1251) (a:=1) (n:=640) (m:=611) (l:=3300) (r:=(-3299)) b638976_0_5 b638976_5_10
theorem r638976 : ValidRow 638976 := by
  have root : 1251 = (A/638976).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b638976_0_10
private theorem b655360_0_1 : rowSum 1525878 655360 1235 1 128=1427 := run_cert (by decide +kernel)
private theorem b655360_1_2 : rowSum 1525878 655360 1235 129 128=6036 := run_cert (by decide +kernel)
private theorem b655360_0_2 : rowSum 1525878 655360 1235 1 256=7463 := row_join (v:=1525878) (i:=655360) (s:=1235) (a:=1) (n:=128) (m:=128) (l:=1427) (r:=6036) b655360_0_1 b655360_1_2
private theorem b655360_2_3 : rowSum 1525878 655360 1235 257 128=(-5659) := run_cert (by decide +kernel)
private theorem b655360_3_4 : rowSum 1525878 655360 1235 385 128=(-4371) := run_cert (by decide +kernel)
private theorem b655360_4_5 : rowSum 1525878 655360 1235 513 128=5606 := run_cert (by decide +kernel)
private theorem b655360_3_5 : rowSum 1525878 655360 1235 385 256=1235 := row_join (v:=1525878) (i:=655360) (s:=1235) (a:=385) (n:=128) (m:=128) (l:=(-4371)) (r:=5606) b655360_3_4 b655360_4_5
private theorem b655360_2_5 : rowSum 1525878 655360 1235 257 384=(-4424) := row_join (v:=1525878) (i:=655360) (s:=1235) (a:=257) (n:=128) (m:=256) (l:=(-5659)) (r:=1235) b655360_2_3 b655360_3_5
private theorem b655360_0_5 : rowSum 1525878 655360 1235 1 640=3039 := row_join (v:=1525878) (i:=655360) (s:=1235) (a:=1) (n:=256) (m:=384) (l:=7463) (r:=(-4424)) b655360_0_2 b655360_2_5
private theorem b655360_5_6 : rowSum 1525878 655360 1235 641 128=(-2294) := run_cert (by decide +kernel)
private theorem b655360_6_7 : rowSum 1525878 655360 1235 769 128=773 := run_cert (by decide +kernel)
private theorem b655360_5_7 : rowSum 1525878 655360 1235 641 256=(-1521) := row_join (v:=1525878) (i:=655360) (s:=1235) (a:=641) (n:=128) (m:=128) (l:=(-2294)) (r:=773) b655360_5_6 b655360_6_7
private theorem b655360_7_8 : rowSum 1525878 655360 1235 897 128=(-1461) := run_cert (by decide +kernel)
private theorem b655360_8_9 : rowSum 1525878 655360 1235 1025 128=(-178) := run_cert (by decide +kernel)
private theorem b655360_9_10 : rowSum 1525878 655360 1235 1153 83=122 := run_cert (by decide +kernel)
private theorem b655360_8_10 : rowSum 1525878 655360 1235 1025 211=(-56) := row_join (v:=1525878) (i:=655360) (s:=1235) (a:=1025) (n:=128) (m:=83) (l:=(-178)) (r:=122) b655360_8_9 b655360_9_10
private theorem b655360_7_10 : rowSum 1525878 655360 1235 897 339=(-1517) := row_join (v:=1525878) (i:=655360) (s:=1235) (a:=897) (n:=128) (m:=211) (l:=(-1461)) (r:=(-56)) b655360_7_8 b655360_8_10
private theorem b655360_5_10 : rowSum 1525878 655360 1235 641 595=(-3038) := row_join (v:=1525878) (i:=655360) (s:=1235) (a:=641) (n:=256) (m:=339) (l:=(-1521)) (r:=(-1517)) b655360_5_7 b655360_7_10
private theorem b655360_0_10 : rowSum 1525878 655360 1235 1 1235=1 := row_join (v:=1525878) (i:=655360) (s:=1235) (a:=1) (n:=640) (m:=595) (l:=3039) (r:=(-3038)) b655360_0_5 b655360_5_10
theorem r655360 : ValidRow 655360 := by
  have root : 1235 = (A/655360).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b655360_0_10
private theorem b671744_0_1 : rowSum 1488662 671744 1220 1 128=1527 := run_cert (by decide +kernel)
private theorem b671744_1_2 : rowSum 1488662 671744 1220 129 128=5748 := run_cert (by decide +kernel)
private theorem b671744_0_2 : rowSum 1488662 671744 1220 1 256=7275 := row_join (v:=1488662) (i:=671744) (s:=1220) (a:=1) (n:=128) (m:=128) (l:=1527) (r:=5748) b671744_0_1 b671744_1_2
private theorem b671744_2_3 : rowSum 1488662 671744 1220 257 128=(-5597) := run_cert (by decide +kernel)
private theorem b671744_3_4 : rowSum 1488662 671744 1220 385 128=(-4320) := run_cert (by decide +kernel)
private theorem b671744_4_5 : rowSum 1488662 671744 1220 513 128=5603 := run_cert (by decide +kernel)
private theorem b671744_3_5 : rowSum 1488662 671744 1220 385 256=1283 := row_join (v:=1488662) (i:=671744) (s:=1220) (a:=385) (n:=128) (m:=128) (l:=(-4320)) (r:=5603) b671744_3_4 b671744_4_5
private theorem b671744_2_5 : rowSum 1488662 671744 1220 257 384=(-4314) := row_join (v:=1488662) (i:=671744) (s:=1220) (a:=257) (n:=128) (m:=256) (l:=(-5597)) (r:=1283) b671744_2_3 b671744_3_5
private theorem b671744_0_5 : rowSum 1488662 671744 1220 1 640=2961 := row_join (v:=1488662) (i:=671744) (s:=1220) (a:=1) (n:=256) (m:=384) (l:=7275) (r:=(-4314)) b671744_0_2 b671744_2_5
private theorem b671744_5_6 : rowSum 1488662 671744 1220 641 128=(-2134) := run_cert (by decide +kernel)
private theorem b671744_6_7 : rowSum 1488662 671744 1220 769 128=423 := run_cert (by decide +kernel)
private theorem b671744_5_7 : rowSum 1488662 671744 1220 641 256=(-1711) := row_join (v:=1488662) (i:=671744) (s:=1220) (a:=641) (n:=128) (m:=128) (l:=(-2134)) (r:=423) b671744_5_6 b671744_6_7
private theorem b671744_7_8 : rowSum 1488662 671744 1220 897 128=(-1060) := run_cert (by decide +kernel)
private theorem b671744_8_9 : rowSum 1488662 671744 1220 1025 128=(-243) := run_cert (by decide +kernel)
private theorem b671744_9_10 : rowSum 1488662 671744 1220 1153 68=54 := run_cert (by decide +kernel)
private theorem b671744_8_10 : rowSum 1488662 671744 1220 1025 196=(-189) := row_join (v:=1488662) (i:=671744) (s:=1220) (a:=1025) (n:=128) (m:=68) (l:=(-243)) (r:=54) b671744_8_9 b671744_9_10
private theorem b671744_7_10 : rowSum 1488662 671744 1220 897 324=(-1249) := row_join (v:=1488662) (i:=671744) (s:=1220) (a:=897) (n:=128) (m:=196) (l:=(-1060)) (r:=(-189)) b671744_7_8 b671744_8_10
private theorem b671744_5_10 : rowSum 1488662 671744 1220 641 580=(-2960) := row_join (v:=1488662) (i:=671744) (s:=1220) (a:=641) (n:=256) (m:=324) (l:=(-1711)) (r:=(-1249)) b671744_5_7 b671744_7_10
private theorem b671744_0_10 : rowSum 1488662 671744 1220 1 1220=1 := row_join (v:=1488662) (i:=671744) (s:=1220) (a:=1) (n:=640) (m:=580) (l:=2961) (r:=(-2960)) b671744_0_5 b671744_5_10
theorem r671744 : ValidRow 671744 := by
  have root : 1220 = (A/671744).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b671744_0_10
private theorem b688128_0_1 : rowSum 1453218 688128 1205 1 128=1554 := run_cert (by decide +kernel)
private theorem b688128_1_2 : rowSum 1453218 688128 1205 129 128=5582 := run_cert (by decide +kernel)
private theorem b688128_0_2 : rowSum 1453218 688128 1205 1 256=7136 := row_join (v:=1453218) (i:=688128) (s:=1205) (a:=1) (n:=128) (m:=128) (l:=1554) (r:=5582) b688128_0_1 b688128_1_2
private theorem b688128_2_3 : rowSum 1453218 688128 1205 257 128=(-5558) := run_cert (by decide +kernel)
private theorem b688128_3_4 : rowSum 1453218 688128 1205 385 128=(-4365) := run_cert (by decide +kernel)
private theorem b688128_4_5 : rowSum 1453218 688128 1205 513 128=5704 := run_cert (by decide +kernel)
private theorem b688128_3_5 : rowSum 1453218 688128 1205 385 256=1339 := row_join (v:=1453218) (i:=688128) (s:=1205) (a:=385) (n:=128) (m:=128) (l:=(-4365)) (r:=5704) b688128_3_4 b688128_4_5
private theorem b688128_2_5 : rowSum 1453218 688128 1205 257 384=(-4219) := row_join (v:=1453218) (i:=688128) (s:=1205) (a:=257) (n:=128) (m:=256) (l:=(-5558)) (r:=1339) b688128_2_3 b688128_3_5
private theorem b688128_0_5 : rowSum 1453218 688128 1205 1 640=2917 := row_join (v:=1453218) (i:=688128) (s:=1205) (a:=1) (n:=256) (m:=384) (l:=7136) (r:=(-4219)) b688128_0_2 b688128_2_5
private theorem b688128_5_6 : rowSum 1453218 688128 1205 641 128=(-2145) := run_cert (by decide +kernel)
private theorem b688128_6_7 : rowSum 1453218 688128 1205 769 128=182 := run_cert (by decide +kernel)
private theorem b688128_5_7 : rowSum 1453218 688128 1205 641 256=(-1963) := row_join (v:=1453218) (i:=688128) (s:=1205) (a:=641) (n:=128) (m:=128) (l:=(-2145)) (r:=182) b688128_5_6 b688128_6_7
private theorem b688128_7_8 : rowSum 1453218 688128 1205 897 128=(-514) := run_cert (by decide +kernel)
private theorem b688128_8_9 : rowSum 1453218 688128 1205 1025 128=(-388) := run_cert (by decide +kernel)
private theorem b688128_9_10 : rowSum 1453218 688128 1205 1153 53=(-51) := run_cert (by decide +kernel)
private theorem b688128_8_10 : rowSum 1453218 688128 1205 1025 181=(-439) := row_join (v:=1453218) (i:=688128) (s:=1205) (a:=1025) (n:=128) (m:=53) (l:=(-388)) (r:=(-51)) b688128_8_9 b688128_9_10
private theorem b688128_7_10 : rowSum 1453218 688128 1205 897 309=(-953) := row_join (v:=1453218) (i:=688128) (s:=1205) (a:=897) (n:=128) (m:=181) (l:=(-514)) (r:=(-439)) b688128_7_8 b688128_8_10
private theorem b688128_5_10 : rowSum 1453218 688128 1205 641 565=(-2916) := row_join (v:=1453218) (i:=688128) (s:=1205) (a:=641) (n:=256) (m:=309) (l:=(-1963)) (r:=(-953)) b688128_5_7 b688128_7_10
private theorem b688128_0_10 : rowSum 1453218 688128 1205 1 1205=1 := row_join (v:=1453218) (i:=688128) (s:=1205) (a:=1) (n:=640) (m:=565) (l:=2917) (r:=(-2916)) b688128_0_5 b688128_5_10
theorem r688128 : ValidRow 688128 := by
  have root : 1205 = (A/688128).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b688128_0_10
private theorem b704512_0_1 : rowSum 1419422 704512 1191 1 128=1541 := run_cert (by decide +kernel)
private theorem b704512_1_2 : rowSum 1419422 704512 1191 129 128=5513 := run_cert (by decide +kernel)
private theorem b704512_0_2 : rowSum 1419422 704512 1191 1 256=7054 := row_join (v:=1419422) (i:=704512) (s:=1191) (a:=1) (n:=128) (m:=128) (l:=1541) (r:=5513) b704512_0_1 b704512_1_2
private theorem b704512_2_3 : rowSum 1419422 704512 1191 257 128=(-5540) := run_cert (by decide +kernel)
private theorem b704512_3_4 : rowSum 1419422 704512 1191 385 128=(-4428) := run_cert (by decide +kernel)
private theorem b704512_4_5 : rowSum 1419422 704512 1191 513 128=5905 := run_cert (by decide +kernel)
private theorem b704512_3_5 : rowSum 1419422 704512 1191 385 256=1477 := row_join (v:=1419422) (i:=704512) (s:=1191) (a:=385) (n:=128) (m:=128) (l:=(-4428)) (r:=5905) b704512_3_4 b704512_4_5
private theorem b704512_2_5 : rowSum 1419422 704512 1191 257 384=(-4063) := row_join (v:=1419422) (i:=704512) (s:=1191) (a:=257) (n:=128) (m:=256) (l:=(-5540)) (r:=1477) b704512_2_3 b704512_3_5
private theorem b704512_0_5 : rowSum 1419422 704512 1191 1 640=2991 := row_join (v:=1419422) (i:=704512) (s:=1191) (a:=1) (n:=256) (m:=384) (l:=7054) (r:=(-4063)) b704512_0_2 b704512_2_5
private theorem b704512_5_6 : rowSum 1419422 704512 1191 641 128=(-2255) := run_cert (by decide +kernel)
private theorem b704512_6_7 : rowSum 1419422 704512 1191 769 128=22 := run_cert (by decide +kernel)
private theorem b704512_5_7 : rowSum 1419422 704512 1191 641 256=(-2233) := row_join (v:=1419422) (i:=704512) (s:=1191) (a:=641) (n:=128) (m:=128) (l:=(-2255)) (r:=22) b704512_5_6 b704512_6_7
private theorem b704512_7_8 : rowSum 1419422 704512 1191 897 128=(-38) := run_cert (by decide +kernel)
private theorem b704512_8_9 : rowSum 1419422 704512 1191 1025 128=(-630) := run_cert (by decide +kernel)
private theorem b704512_9_10 : rowSum 1419422 704512 1191 1153 39=(-89) := run_cert (by decide +kernel)
private theorem b704512_8_10 : rowSum 1419422 704512 1191 1025 167=(-719) := row_join (v:=1419422) (i:=704512) (s:=1191) (a:=1025) (n:=128) (m:=39) (l:=(-630)) (r:=(-89)) b704512_8_9 b704512_9_10
private theorem b704512_7_10 : rowSum 1419422 704512 1191 897 295=(-757) := row_join (v:=1419422) (i:=704512) (s:=1191) (a:=897) (n:=128) (m:=167) (l:=(-38)) (r:=(-719)) b704512_7_8 b704512_8_10
private theorem b704512_5_10 : rowSum 1419422 704512 1191 641 551=(-2990) := row_join (v:=1419422) (i:=704512) (s:=1191) (a:=641) (n:=256) (m:=295) (l:=(-2233)) (r:=(-757)) b704512_5_7 b704512_7_10
private theorem b704512_0_10 : rowSum 1419422 704512 1191 1 1191=1 := row_join (v:=1419422) (i:=704512) (s:=1191) (a:=1) (n:=640) (m:=551) (l:=2991) (r:=(-2990)) b704512_0_5 b704512_5_10
theorem r704512 : ValidRow 704512 := by
  have root : 1191 = (A/704512).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b704512_0_10
private theorem b720896_0_1 : rowSum 1387162 720896 1177 1 128=1466 := run_cert (by decide +kernel)
private theorem b720896_1_2 : rowSum 1387162 720896 1177 129 128=5488 := run_cert (by decide +kernel)
private theorem b720896_0_2 : rowSum 1387162 720896 1177 1 256=6954 := row_join (v:=1387162) (i:=720896) (s:=1177) (a:=1) (n:=128) (m:=128) (l:=1466) (r:=5488) b720896_0_1 b720896_1_2
private theorem b720896_2_3 : rowSum 1387162 720896 1177 257 128=(-5477) := run_cert (by decide +kernel)
private theorem b720896_3_4 : rowSum 1387162 720896 1177 385 128=(-4406) := run_cert (by decide +kernel)
private theorem b720896_4_5 : rowSum 1387162 720896 1177 513 128=5953 := run_cert (by decide +kernel)
private theorem b720896_3_5 : rowSum 1387162 720896 1177 385 256=1547 := row_join (v:=1387162) (i:=720896) (s:=1177) (a:=385) (n:=128) (m:=128) (l:=(-4406)) (r:=5953) b720896_3_4 b720896_4_5
private theorem b720896_2_5 : rowSum 1387162 720896 1177 257 384=(-3930) := row_join (v:=1387162) (i:=720896) (s:=1177) (a:=257) (n:=128) (m:=256) (l:=(-5477)) (r:=1547) b720896_2_3 b720896_3_5
private theorem b720896_0_5 : rowSum 1387162 720896 1177 1 640=3024 := row_join (v:=1387162) (i:=720896) (s:=1177) (a:=1) (n:=256) (m:=384) (l:=6954) (r:=(-3930)) b720896_0_2 b720896_2_5
private theorem b720896_5_6 : rowSum 1387162 720896 1177 641 128=(-2331) := run_cert (by decide +kernel)
private theorem b720896_6_7 : rowSum 1387162 720896 1177 769 128=(-13) := run_cert (by decide +kernel)
private theorem b720896_5_7 : rowSum 1387162 720896 1177 641 256=(-2344) := row_join (v:=1387162) (i:=720896) (s:=1177) (a:=641) (n:=128) (m:=128) (l:=(-2331)) (r:=(-13)) b720896_5_6 b720896_6_7
private theorem b720896_7_8 : rowSum 1387162 720896 1177 897 128=215 := run_cert (by decide +kernel)
private theorem b720896_8_9 : rowSum 1387162 720896 1177 1025 128=(-772) := run_cert (by decide +kernel)
private theorem b720896_9_10 : rowSum 1387162 720896 1177 1153 25=(-122) := run_cert (by decide +kernel)
private theorem b720896_8_10 : rowSum 1387162 720896 1177 1025 153=(-894) := row_join (v:=1387162) (i:=720896) (s:=1177) (a:=1025) (n:=128) (m:=25) (l:=(-772)) (r:=(-122)) b720896_8_9 b720896_9_10
private theorem b720896_7_10 : rowSum 1387162 720896 1177 897 281=(-679) := row_join (v:=1387162) (i:=720896) (s:=1177) (a:=897) (n:=128) (m:=153) (l:=215) (r:=(-894)) b720896_7_8 b720896_8_10
private theorem b720896_5_10 : rowSum 1387162 720896 1177 641 537=(-3023) := row_join (v:=1387162) (i:=720896) (s:=1177) (a:=641) (n:=256) (m:=281) (l:=(-2344)) (r:=(-679)) b720896_5_7 b720896_7_10
private theorem b720896_0_10 : rowSum 1387162 720896 1177 1 1177=1 := row_join (v:=1387162) (i:=720896) (s:=1177) (a:=1) (n:=640) (m:=537) (l:=3024) (r:=(-3023)) b720896_0_5 b720896_5_10
theorem r720896 : ValidRow 720896 := by
  have root : 1177 = (A/720896).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b720896_0_10
private theorem b737280_0_1 : rowSum 1356336 737280 1164 1 128=1448 := run_cert (by decide +kernel)
private theorem b737280_1_2 : rowSum 1356336 737280 1164 129 128=5403 := run_cert (by decide +kernel)
private theorem b737280_0_2 : rowSum 1356336 737280 1164 1 256=6851 := row_join (v:=1356336) (i:=737280) (s:=1164) (a:=1) (n:=128) (m:=128) (l:=1448) (r:=5403) b737280_0_1 b737280_1_2
private theorem b737280_2_3 : rowSum 1356336 737280 1164 257 128=(-5361) := run_cert (by decide +kernel)
private theorem b737280_3_4 : rowSum 1356336 737280 1164 385 128=(-4263) := run_cert (by decide +kernel)
private theorem b737280_4_5 : rowSum 1356336 737280 1164 513 128=5722 := run_cert (by decide +kernel)
private theorem b737280_3_5 : rowSum 1356336 737280 1164 385 256=1459 := row_join (v:=1356336) (i:=737280) (s:=1164) (a:=385) (n:=128) (m:=128) (l:=(-4263)) (r:=5722) b737280_3_4 b737280_4_5
private theorem b737280_2_5 : rowSum 1356336 737280 1164 257 384=(-3902) := row_join (v:=1356336) (i:=737280) (s:=1164) (a:=257) (n:=128) (m:=256) (l:=(-5361)) (r:=1459) b737280_2_3 b737280_3_5
private theorem b737280_0_5 : rowSum 1356336 737280 1164 1 640=2949 := row_join (v:=1356336) (i:=737280) (s:=1164) (a:=1) (n:=256) (m:=384) (l:=6851) (r:=(-3902)) b737280_0_2 b737280_2_5
private theorem b737280_5_6 : rowSum 1356336 737280 1164 641 128=(-2375) := run_cert (by decide +kernel)
private theorem b737280_6_7 : rowSum 1356336 737280 1164 769 128=82 := run_cert (by decide +kernel)
private theorem b737280_5_7 : rowSum 1356336 737280 1164 641 256=(-2293) := row_join (v:=1356336) (i:=737280) (s:=1164) (a:=641) (n:=128) (m:=128) (l:=(-2375)) (r:=82) b737280_5_6 b737280_6_7
private theorem b737280_7_8 : rowSum 1356336 737280 1164 897 128=302 := run_cert (by decide +kernel)
private theorem b737280_8_9 : rowSum 1356336 737280 1164 1025 128=(-908) := run_cert (by decide +kernel)
private theorem b737280_9_10 : rowSum 1356336 737280 1164 1153 12=(-49) := run_cert (by decide +kernel)
private theorem b737280_8_10 : rowSum 1356336 737280 1164 1025 140=(-957) := row_join (v:=1356336) (i:=737280) (s:=1164) (a:=1025) (n:=128) (m:=12) (l:=(-908)) (r:=(-49)) b737280_8_9 b737280_9_10
private theorem b737280_7_10 : rowSum 1356336 737280 1164 897 268=(-655) := row_join (v:=1356336) (i:=737280) (s:=1164) (a:=897) (n:=128) (m:=140) (l:=302) (r:=(-957)) b737280_7_8 b737280_8_10
private theorem b737280_5_10 : rowSum 1356336 737280 1164 641 524=(-2948) := row_join (v:=1356336) (i:=737280) (s:=1164) (a:=641) (n:=256) (m:=268) (l:=(-2293)) (r:=(-655)) b737280_5_7 b737280_7_10
private theorem b737280_0_10 : rowSum 1356336 737280 1164 1 1164=1 := row_join (v:=1356336) (i:=737280) (s:=1164) (a:=1) (n:=640) (m:=524) (l:=2949) (r:=(-2948)) b737280_0_5 b737280_5_10
theorem r737280 : ValidRow 737280 := by
  have root : 1164 = (A/737280).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b737280_0_10
private theorem b753664_0_1 : rowSum 1326851 753664 1151 1 128=1359 := run_cert (by decide +kernel)
private theorem b753664_1_2 : rowSum 1326851 753664 1151 129 128=5337 := run_cert (by decide +kernel)
private theorem b753664_0_2 : rowSum 1326851 753664 1151 1 256=6696 := row_join (v:=1326851) (i:=753664) (s:=1151) (a:=1) (n:=128) (m:=128) (l:=1359) (r:=5337) b753664_0_1 b753664_1_2
private theorem b753664_2_3 : rowSum 1326851 753664 1151 257 128=(-5137) := run_cert (by decide +kernel)
private theorem b753664_3_4 : rowSum 1326851 753664 1151 385 128=(-4156) := run_cert (by decide +kernel)
private theorem b753664_2_4 : rowSum 1326851 753664 1151 257 256=(-9293) := row_join (v:=1326851) (i:=753664) (s:=1151) (a:=257) (n:=128) (m:=128) (l:=(-5137)) (r:=(-4156)) b753664_2_3 b753664_3_4
private theorem b753664_0_4 : rowSum 1326851 753664 1151 1 512=(-2597) := row_join (v:=1326851) (i:=753664) (s:=1151) (a:=1) (n:=256) (m:=256) (l:=6696) (r:=(-9293)) b753664_0_2 b753664_2_4
private theorem b753664_4_5 : rowSum 1326851 753664 1151 513 128=5519 := run_cert (by decide +kernel)
private theorem b753664_5_6 : rowSum 1326851 753664 1151 641 128=(-2507) := run_cert (by decide +kernel)
private theorem b753664_4_6 : rowSum 1326851 753664 1151 513 256=3012 := row_join (v:=1326851) (i:=753664) (s:=1151) (a:=513) (n:=128) (m:=128) (l:=5519) (r:=(-2507)) b753664_4_5 b753664_5_6
private theorem b753664_6_7 : rowSum 1326851 753664 1151 769 128=224 := run_cert (by decide +kernel)
private theorem b753664_7_8 : rowSum 1326851 753664 1151 897 128=319 := run_cert (by decide +kernel)
private theorem b753664_8_9 : rowSum 1326851 753664 1151 1025 127=(-957) := run_cert (by decide +kernel)
private theorem b753664_7_9 : rowSum 1326851 753664 1151 897 255=(-638) := row_join (v:=1326851) (i:=753664) (s:=1151) (a:=897) (n:=128) (m:=127) (l:=319) (r:=(-957)) b753664_7_8 b753664_8_9
private theorem b753664_6_9 : rowSum 1326851 753664 1151 769 383=(-414) := row_join (v:=1326851) (i:=753664) (s:=1151) (a:=769) (n:=128) (m:=255) (l:=224) (r:=(-638)) b753664_6_7 b753664_7_9
private theorem b753664_4_9 : rowSum 1326851 753664 1151 513 639=2598 := row_join (v:=1326851) (i:=753664) (s:=1151) (a:=513) (n:=256) (m:=383) (l:=3012) (r:=(-414)) b753664_4_6 b753664_6_9
private theorem b753664_0_9 : rowSum 1326851 753664 1151 1 1151=1 := row_join (v:=1326851) (i:=753664) (s:=1151) (a:=1) (n:=512) (m:=639) (l:=(-2597)) (r:=2598) b753664_0_4 b753664_4_9
theorem r753664 : ValidRow 753664 := by
  have root : 1151 = (A/753664).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b753664_0_9
private theorem b770048_0_1 : rowSum 1298620 770048 1139 1 128=1314 := run_cert (by decide +kernel)
private theorem b770048_1_2 : rowSum 1298620 770048 1139 129 128=5273 := run_cert (by decide +kernel)
private theorem b770048_0_2 : rowSum 1298620 770048 1139 1 256=6587 := row_join (v:=1298620) (i:=770048) (s:=1139) (a:=1) (n:=128) (m:=128) (l:=1314) (r:=5273) b770048_0_1 b770048_1_2
private theorem b770048_2_3 : rowSum 1298620 770048 1139 257 128=(-4882) := run_cert (by decide +kernel)
private theorem b770048_3_4 : rowSum 1298620 770048 1139 385 128=(-4187) := run_cert (by decide +kernel)
private theorem b770048_2_4 : rowSum 1298620 770048 1139 257 256=(-9069) := row_join (v:=1298620) (i:=770048) (s:=1139) (a:=257) (n:=128) (m:=128) (l:=(-4882)) (r:=(-4187)) b770048_2_3 b770048_3_4
private theorem b770048_0_4 : rowSum 1298620 770048 1139 1 512=(-2482) := row_join (v:=1298620) (i:=770048) (s:=1139) (a:=1) (n:=256) (m:=256) (l:=6587) (r:=(-9069)) b770048_0_2 b770048_2_4
private theorem b770048_4_5 : rowSum 1298620 770048 1139 513 128=5439 := run_cert (by decide +kernel)
private theorem b770048_5_6 : rowSum 1298620 770048 1139 641 128=(-2696) := run_cert (by decide +kernel)
private theorem b770048_4_6 : rowSum 1298620 770048 1139 513 256=2743 := row_join (v:=1298620) (i:=770048) (s:=1139) (a:=513) (n:=128) (m:=128) (l:=5439) (r:=(-2696)) b770048_4_5 b770048_5_6
private theorem b770048_6_7 : rowSum 1298620 770048 1139 769 128=414 := run_cert (by decide +kernel)
private theorem b770048_7_8 : rowSum 1298620 770048 1139 897 128=325 := run_cert (by decide +kernel)
private theorem b770048_8_9 : rowSum 1298620 770048 1139 1025 115=(-999) := run_cert (by decide +kernel)
private theorem b770048_7_9 : rowSum 1298620 770048 1139 897 243=(-674) := row_join (v:=1298620) (i:=770048) (s:=1139) (a:=897) (n:=128) (m:=115) (l:=325) (r:=(-999)) b770048_7_8 b770048_8_9
private theorem b770048_6_9 : rowSum 1298620 770048 1139 769 371=(-260) := row_join (v:=1298620) (i:=770048) (s:=1139) (a:=769) (n:=128) (m:=243) (l:=414) (r:=(-674)) b770048_6_7 b770048_7_9
private theorem b770048_4_9 : rowSum 1298620 770048 1139 513 627=2483 := row_join (v:=1298620) (i:=770048) (s:=1139) (a:=513) (n:=256) (m:=371) (l:=2743) (r:=(-260)) b770048_4_6 b770048_6_9
private theorem b770048_0_9 : rowSum 1298620 770048 1139 1 1139=1 := row_join (v:=1298620) (i:=770048) (s:=1139) (a:=1) (n:=512) (m:=627) (l:=(-2482)) (r:=2483) b770048_0_4 b770048_4_9
theorem r770048 : ValidRow 770048 := by
  have root : 1139 = (A/770048).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b770048_0_9
private theorem b786432_0_1 : rowSum 1271565 786432 1127 1 128=1226 := run_cert (by decide +kernel)
private theorem b786432_1_2 : rowSum 1271565 786432 1127 129 128=5213 := run_cert (by decide +kernel)
private theorem b786432_0_2 : rowSum 1271565 786432 1127 1 256=6439 := row_join (v:=1271565) (i:=786432) (s:=1127) (a:=1) (n:=128) (m:=128) (l:=1226) (r:=5213) b786432_0_1 b786432_1_2
private theorem b786432_2_3 : rowSum 1271565 786432 1127 257 128=(-4629) := run_cert (by decide +kernel)
private theorem b786432_3_4 : rowSum 1271565 786432 1127 385 128=(-4216) := run_cert (by decide +kernel)
private theorem b786432_2_4 : rowSum 1271565 786432 1127 257 256=(-8845) := row_join (v:=1271565) (i:=786432) (s:=1127) (a:=257) (n:=128) (m:=128) (l:=(-4629)) (r:=(-4216)) b786432_2_3 b786432_3_4
private theorem b786432_0_4 : rowSum 1271565 786432 1127 1 512=(-2406) := row_join (v:=1271565) (i:=786432) (s:=1127) (a:=1) (n:=256) (m:=256) (l:=6439) (r:=(-8845)) b786432_0_2 b786432_2_4
private theorem b786432_4_5 : rowSum 1271565 786432 1127 513 128=5366 := run_cert (by decide +kernel)
private theorem b786432_5_6 : rowSum 1271565 786432 1127 641 128=(-2861) := run_cert (by decide +kernel)
private theorem b786432_4_6 : rowSum 1271565 786432 1127 513 256=2505 := row_join (v:=1271565) (i:=786432) (s:=1127) (a:=513) (n:=128) (m:=128) (l:=5366) (r:=(-2861)) b786432_4_5 b786432_5_6
private theorem b786432_6_7 : rowSum 1271565 786432 1127 769 128=723 := run_cert (by decide +kernel)
private theorem b786432_7_8 : rowSum 1271565 786432 1127 897 128=181 := run_cert (by decide +kernel)
private theorem b786432_8_9 : rowSum 1271565 786432 1127 1025 103=(-1002) := run_cert (by decide +kernel)
private theorem b786432_7_9 : rowSum 1271565 786432 1127 897 231=(-821) := row_join (v:=1271565) (i:=786432) (s:=1127) (a:=897) (n:=128) (m:=103) (l:=181) (r:=(-1002)) b786432_7_8 b786432_8_9
private theorem b786432_6_9 : rowSum 1271565 786432 1127 769 359=(-98) := row_join (v:=1271565) (i:=786432) (s:=1127) (a:=769) (n:=128) (m:=231) (l:=723) (r:=(-821)) b786432_6_7 b786432_7_9
private theorem b786432_4_9 : rowSum 1271565 786432 1127 513 615=2407 := row_join (v:=1271565) (i:=786432) (s:=1127) (a:=513) (n:=256) (m:=359) (l:=2505) (r:=(-98)) b786432_4_6 b786432_6_9
private theorem b786432_0_9 : rowSum 1271565 786432 1127 1 1127=1 := row_join (v:=1271565) (i:=786432) (s:=1127) (a:=1) (n:=512) (m:=615) (l:=(-2406)) (r:=2407) b786432_0_4 b786432_4_9
theorem r786432 : ValidRow 786432 := by
  have root : 1127 = (A/786432).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b786432_0_9
private theorem b802816_0_1 : rowSum 1245615 802816 1116 1 128=1134 := run_cert (by decide +kernel)
private theorem b802816_1_2 : rowSum 1245615 802816 1116 129 128=5282 := run_cert (by decide +kernel)
private theorem b802816_0_2 : rowSum 1245615 802816 1116 1 256=6416 := row_join (v:=1245615) (i:=802816) (s:=1116) (a:=1) (n:=128) (m:=128) (l:=1134) (r:=5282) b802816_0_1 b802816_1_2
private theorem b802816_2_3 : rowSum 1245615 802816 1116 257 128=(-4452) := run_cert (by decide +kernel)
private theorem b802816_3_4 : rowSum 1245615 802816 1116 385 128=(-4366) := run_cert (by decide +kernel)
private theorem b802816_2_4 : rowSum 1245615 802816 1116 257 256=(-8818) := row_join (v:=1245615) (i:=802816) (s:=1116) (a:=257) (n:=128) (m:=128) (l:=(-4452)) (r:=(-4366)) b802816_2_3 b802816_3_4
private theorem b802816_0_4 : rowSum 1245615 802816 1116 1 512=(-2402) := row_join (v:=1245615) (i:=802816) (s:=1116) (a:=1) (n:=256) (m:=256) (l:=6416) (r:=(-8818)) b802816_0_2 b802816_2_4
private theorem b802816_4_5 : rowSum 1245615 802816 1116 513 128=5375 := run_cert (by decide +kernel)
private theorem b802816_5_6 : rowSum 1245615 802816 1116 641 128=(-3045) := run_cert (by decide +kernel)
private theorem b802816_4_6 : rowSum 1245615 802816 1116 513 256=2330 := row_join (v:=1245615) (i:=802816) (s:=1116) (a:=513) (n:=128) (m:=128) (l:=5375) (r:=(-3045)) b802816_4_5 b802816_5_6
private theorem b802816_6_7 : rowSum 1245615 802816 1116 769 128=1063 := run_cert (by decide +kernel)
private theorem b802816_7_8 : rowSum 1245615 802816 1116 897 128=11 := run_cert (by decide +kernel)
private theorem b802816_8_9 : rowSum 1245615 802816 1116 1025 92=(-1001) := run_cert (by decide +kernel)
private theorem b802816_7_9 : rowSum 1245615 802816 1116 897 220=(-990) := row_join (v:=1245615) (i:=802816) (s:=1116) (a:=897) (n:=128) (m:=92) (l:=11) (r:=(-1001)) b802816_7_8 b802816_8_9
private theorem b802816_6_9 : rowSum 1245615 802816 1116 769 348=73 := row_join (v:=1245615) (i:=802816) (s:=1116) (a:=769) (n:=128) (m:=220) (l:=1063) (r:=(-990)) b802816_6_7 b802816_7_9
private theorem b802816_4_9 : rowSum 1245615 802816 1116 513 604=2403 := row_join (v:=1245615) (i:=802816) (s:=1116) (a:=513) (n:=256) (m:=348) (l:=2330) (r:=73) b802816_4_6 b802816_6_9
private theorem b802816_0_9 : rowSum 1245615 802816 1116 1 1116=1 := row_join (v:=1245615) (i:=802816) (s:=1116) (a:=1) (n:=512) (m:=604) (l:=(-2402)) (r:=2403) b802816_0_4 b802816_4_9
theorem r802816 : ValidRow 802816 := by
  have root : 1116 = (A/802816).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b802816_0_9
private theorem b819200_0_1 : rowSum 1220703 819200 1104 1 128=1078 := run_cert (by decide +kernel)
private theorem b819200_1_2 : rowSum 1220703 819200 1104 129 128=5282 := run_cert (by decide +kernel)
private theorem b819200_0_2 : rowSum 1220703 819200 1104 1 256=6360 := row_join (v:=1220703) (i:=819200) (s:=1104) (a:=1) (n:=128) (m:=128) (l:=1078) (r:=5282) b819200_0_1 b819200_1_2
private theorem b819200_2_3 : rowSum 1220703 819200 1104 257 128=(-4334) := run_cert (by decide +kernel)
private theorem b819200_3_4 : rowSum 1220703 819200 1104 385 128=(-4465) := run_cert (by decide +kernel)
private theorem b819200_2_4 : rowSum 1220703 819200 1104 257 256=(-8799) := row_join (v:=1220703) (i:=819200) (s:=1104) (a:=257) (n:=128) (m:=128) (l:=(-4334)) (r:=(-4465)) b819200_2_3 b819200_3_4
private theorem b819200_0_4 : rowSum 1220703 819200 1104 1 512=(-2439) := row_join (v:=1220703) (i:=819200) (s:=1104) (a:=1) (n:=256) (m:=256) (l:=6360) (r:=(-8799)) b819200_0_2 b819200_2_4
private theorem b819200_4_5 : rowSum 1220703 819200 1104 513 128=5326 := run_cert (by decide +kernel)
private theorem b819200_5_6 : rowSum 1220703 819200 1104 641 128=(-3068) := run_cert (by decide +kernel)
private theorem b819200_4_6 : rowSum 1220703 819200 1104 513 256=2258 := row_join (v:=1220703) (i:=819200) (s:=1104) (a:=513) (n:=128) (m:=128) (l:=5326) (r:=(-3068)) b819200_4_5 b819200_5_6
private theorem b819200_6_7 : rowSum 1220703 819200 1104 769 128=1260 := run_cert (by decide +kernel)
private theorem b819200_7_8 : rowSum 1220703 819200 1104 897 128=(-125) := run_cert (by decide +kernel)
private theorem b819200_8_9 : rowSum 1220703 819200 1104 1025 80=(-953) := run_cert (by decide +kernel)
private theorem b819200_7_9 : rowSum 1220703 819200 1104 897 208=(-1078) := row_join (v:=1220703) (i:=819200) (s:=1104) (a:=897) (n:=128) (m:=80) (l:=(-125)) (r:=(-953)) b819200_7_8 b819200_8_9
private theorem b819200_6_9 : rowSum 1220703 819200 1104 769 336=182 := row_join (v:=1220703) (i:=819200) (s:=1104) (a:=769) (n:=128) (m:=208) (l:=1260) (r:=(-1078)) b819200_6_7 b819200_7_9
private theorem b819200_4_9 : rowSum 1220703 819200 1104 513 592=2440 := row_join (v:=1220703) (i:=819200) (s:=1104) (a:=513) (n:=256) (m:=336) (l:=2258) (r:=182) b819200_4_6 b819200_6_9
private theorem b819200_0_9 : rowSum 1220703 819200 1104 1 1104=1 := row_join (v:=1220703) (i:=819200) (s:=1104) (a:=1) (n:=512) (m:=592) (l:=(-2439)) (r:=2440) b819200_0_4 b819200_4_9
theorem r819200 : ValidRow 819200 := by
  have root : 1104 = (A/819200).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b819200_0_9
private theorem b835584_0_1 : rowSum 1196767 835584 1093 1 128=1021 := run_cert (by decide +kernel)
private theorem b835584_1_2 : rowSum 1196767 835584 1093 129 128=5225 := run_cert (by decide +kernel)
private theorem b835584_0_2 : rowSum 1196767 835584 1093 1 256=6246 := row_join (v:=1196767) (i:=835584) (s:=1093) (a:=1) (n:=128) (m:=128) (l:=1021) (r:=5225) b835584_0_1 b835584_1_2
private theorem b835584_2_3 : rowSum 1196767 835584 1093 257 128=(-4189) := run_cert (by decide +kernel)
private theorem b835584_3_4 : rowSum 1196767 835584 1093 385 128=(-4439) := run_cert (by decide +kernel)
private theorem b835584_2_4 : rowSum 1196767 835584 1093 257 256=(-8628) := row_join (v:=1196767) (i:=835584) (s:=1093) (a:=257) (n:=128) (m:=128) (l:=(-4189)) (r:=(-4439)) b835584_2_3 b835584_3_4
private theorem b835584_0_4 : rowSum 1196767 835584 1093 1 512=(-2382) := row_join (v:=1196767) (i:=835584) (s:=1093) (a:=1) (n:=256) (m:=256) (l:=6246) (r:=(-8628)) b835584_0_2 b835584_2_4
private theorem b835584_4_5 : rowSum 1196767 835584 1093 513 128=5167 := run_cert (by decide +kernel)
private theorem b835584_5_6 : rowSum 1196767 835584 1093 641 128=(-3010) := run_cert (by decide +kernel)
private theorem b835584_4_6 : rowSum 1196767 835584 1093 513 256=2157 := row_join (v:=1196767) (i:=835584) (s:=1093) (a:=513) (n:=128) (m:=128) (l:=5167) (r:=(-3010)) b835584_4_5 b835584_5_6
private theorem b835584_6_7 : rowSum 1196767 835584 1093 769 128=1343 := run_cert (by decide +kernel)
private theorem b835584_7_8 : rowSum 1196767 835584 1093 897 128=(-264) := run_cert (by decide +kernel)
private theorem b835584_8_9 : rowSum 1196767 835584 1093 1025 69=(-853) := run_cert (by decide +kernel)
private theorem b835584_7_9 : rowSum 1196767 835584 1093 897 197=(-1117) := row_join (v:=1196767) (i:=835584) (s:=1093) (a:=897) (n:=128) (m:=69) (l:=(-264)) (r:=(-853)) b835584_7_8 b835584_8_9
private theorem b835584_6_9 : rowSum 1196767 835584 1093 769 325=226 := row_join (v:=1196767) (i:=835584) (s:=1093) (a:=769) (n:=128) (m:=197) (l:=1343) (r:=(-1117)) b835584_6_7 b835584_7_9
private theorem b835584_4_9 : rowSum 1196767 835584 1093 513 581=2383 := row_join (v:=1196767) (i:=835584) (s:=1093) (a:=513) (n:=256) (m:=325) (l:=2157) (r:=226) b835584_4_6 b835584_6_9
private theorem b835584_0_9 : rowSum 1196767 835584 1093 1 1093=1 := row_join (v:=1196767) (i:=835584) (s:=1093) (a:=1) (n:=512) (m:=581) (l:=(-2382)) (r:=2383) b835584_0_4 b835584_4_9
theorem r835584 : ValidRow 835584 := by
  have root : 1093 = (A/835584).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b835584_0_9
end ButheAnchor.Seven.Diag16384Part005
