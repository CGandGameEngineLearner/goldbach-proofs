import DiagonalCheck
namespace ButheAnchor.Seven.Diag16384Part003
private theorem b212992_0_1 : rowSum 4695012 212992 2166 1 128=1272 := run_cert (by decide +kernel)
private theorem b212992_1_2 : rowSum 4695012 212992 2166 129 128=22298 := run_cert (by decide +kernel)
private theorem b212992_0_2 : rowSum 4695012 212992 2166 1 256=23570 := row_join (v:=4695012) (i:=212992) (s:=2166) (a:=1) (n:=128) (m:=128) (l:=1272) (r:=22298) b212992_0_1 b212992_1_2
private theorem b212992_2_3 : rowSum 4695012 212992 2166 257 128=(-19113) := run_cert (by decide +kernel)
private theorem b212992_3_4 : rowSum 4695012 212992 2166 385 128=(-19044) := run_cert (by decide +kernel)
private theorem b212992_2_4 : rowSum 4695012 212992 2166 257 256=(-38157) := row_join (v:=4695012) (i:=212992) (s:=2166) (a:=257) (n:=128) (m:=128) (l:=(-19113)) (r:=(-19044)) b212992_2_3 b212992_3_4
private theorem b212992_0_4 : rowSum 4695012 212992 2166 1 512=(-14587) := row_join (v:=4695012) (i:=212992) (s:=2166) (a:=1) (n:=256) (m:=256) (l:=23570) (r:=(-38157)) b212992_0_2 b212992_2_4
private theorem b212992_4_5 : rowSum 4695012 212992 2166 513 128=26750 := run_cert (by decide +kernel)
private theorem b212992_5_6 : rowSum 4695012 212992 2166 641 128=(-11597) := run_cert (by decide +kernel)
private theorem b212992_4_6 : rowSum 4695012 212992 2166 513 256=15153 := row_join (v:=4695012) (i:=212992) (s:=2166) (a:=513) (n:=128) (m:=128) (l:=26750) (r:=(-11597)) b212992_4_5 b212992_5_6
private theorem b212992_6_7 : rowSum 4695012 212992 2166 769 128=7959 := run_cert (by decide +kernel)
private theorem b212992_7_8 : rowSum 4695012 212992 2166 897 128=(-8095) := run_cert (by decide +kernel)
private theorem b212992_6_8 : rowSum 4695012 212992 2166 769 256=(-136) := row_join (v:=4695012) (i:=212992) (s:=2166) (a:=769) (n:=128) (m:=128) (l:=7959) (r:=(-8095)) b212992_6_7 b212992_7_8
private theorem b212992_4_8 : rowSum 4695012 212992 2166 513 512=15017 := row_join (v:=4695012) (i:=212992) (s:=2166) (a:=513) (n:=256) (m:=256) (l:=15153) (r:=(-136)) b212992_4_6 b212992_6_8
private theorem b212992_0_8 : rowSum 4695012 212992 2166 1 1024=430 := row_join (v:=4695012) (i:=212992) (s:=2166) (a:=1) (n:=512) (m:=512) (l:=(-14587)) (r:=15017) b212992_0_4 b212992_4_8
private theorem b212992_8_9 : rowSum 4695012 212992 2166 1025 128=(-7343) := run_cert (by decide +kernel)
private theorem b212992_9_10 : rowSum 4695012 212992 2166 1153 128=9045 := run_cert (by decide +kernel)
private theorem b212992_8_10 : rowSum 4695012 212992 2166 1025 256=1702 := row_join (v:=4695012) (i:=212992) (s:=2166) (a:=1025) (n:=128) (m:=128) (l:=(-7343)) (r:=9045) b212992_8_9 b212992_9_10
private theorem b212992_10_11 : rowSum 4695012 212992 2166 1281 128=13797 := run_cert (by decide +kernel)
private theorem b212992_11_12 : rowSum 4695012 212992 2166 1409 128=(-10336) := run_cert (by decide +kernel)
private theorem b212992_10_12 : rowSum 4695012 212992 2166 1281 256=3461 := row_join (v:=4695012) (i:=212992) (s:=2166) (a:=1281) (n:=128) (m:=128) (l:=13797) (r:=(-10336)) b212992_10_11 b212992_11_12
private theorem b212992_8_12 : rowSum 4695012 212992 2166 1025 512=5163 := row_join (v:=4695012) (i:=212992) (s:=2166) (a:=1025) (n:=256) (m:=256) (l:=1702) (r:=3461) b212992_8_10 b212992_10_12
private theorem b212992_12_13 : rowSum 4695012 212992 2166 1537 128=(-9908) := run_cert (by decide +kernel)
private theorem b212992_13_14 : rowSum 4695012 212992 2166 1665 128=(-104) := run_cert (by decide +kernel)
private theorem b212992_12_14 : rowSum 4695012 212992 2166 1537 256=(-10012) := row_join (v:=4695012) (i:=212992) (s:=2166) (a:=1537) (n:=128) (m:=128) (l:=(-9908)) (r:=(-104)) b212992_12_13 b212992_13_14
private theorem b212992_14_15 : rowSum 4695012 212992 2166 1793 128=2516 := run_cert (by decide +kernel)
private theorem b212992_15_16 : rowSum 4695012 212992 2166 1921 128=1727 := run_cert (by decide +kernel)
private theorem b212992_16_17 : rowSum 4695012 212992 2166 2049 118=177 := run_cert (by decide +kernel)
private theorem b212992_15_17 : rowSum 4695012 212992 2166 1921 246=1904 := row_join (v:=4695012) (i:=212992) (s:=2166) (a:=1921) (n:=128) (m:=118) (l:=1727) (r:=177) b212992_15_16 b212992_16_17
private theorem b212992_14_17 : rowSum 4695012 212992 2166 1793 374=4420 := row_join (v:=4695012) (i:=212992) (s:=2166) (a:=1793) (n:=128) (m:=246) (l:=2516) (r:=1904) b212992_14_15 b212992_15_17
private theorem b212992_12_17 : rowSum 4695012 212992 2166 1537 630=(-5592) := row_join (v:=4695012) (i:=212992) (s:=2166) (a:=1537) (n:=256) (m:=374) (l:=(-10012)) (r:=4420) b212992_12_14 b212992_14_17
private theorem b212992_8_17 : rowSum 4695012 212992 2166 1025 1142=(-429) := row_join (v:=4695012) (i:=212992) (s:=2166) (a:=1025) (n:=512) (m:=630) (l:=5163) (r:=(-5592)) b212992_8_12 b212992_12_17
private theorem b212992_0_17 : rowSum 4695012 212992 2166 1 2166=1 := row_join (v:=4695012) (i:=212992) (s:=2166) (a:=1) (n:=1024) (m:=1142) (l:=430) (r:=(-429)) b212992_0_8 b212992_8_17
theorem r212992 : ValidRow 212992 := by
  have root : 2166 = (A/212992).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b212992_0_17
private theorem b229376_0_1 : rowSum 4359654 229376 2087 1 128=1191 := run_cert (by decide +kernel)
private theorem b229376_1_2 : rowSum 4359654 229376 2087 129 128=20501 := run_cert (by decide +kernel)
private theorem b229376_0_2 : rowSum 4359654 229376 2087 1 256=21692 := row_join (v:=4359654) (i:=229376) (s:=2087) (a:=1) (n:=128) (m:=128) (l:=1191) (r:=20501) b229376_0_1 b229376_1_2
private theorem b229376_2_3 : rowSum 4359654 229376 2087 257 128=(-16869) := run_cert (by decide +kernel)
private theorem b229376_3_4 : rowSum 4359654 229376 2087 385 128=(-17576) := run_cert (by decide +kernel)
private theorem b229376_2_4 : rowSum 4359654 229376 2087 257 256=(-34445) := row_join (v:=4359654) (i:=229376) (s:=2087) (a:=257) (n:=128) (m:=128) (l:=(-16869)) (r:=(-17576)) b229376_2_3 b229376_3_4
private theorem b229376_0_4 : rowSum 4359654 229376 2087 1 512=(-12753) := row_join (v:=4359654) (i:=229376) (s:=2087) (a:=1) (n:=256) (m:=256) (l:=21692) (r:=(-34445)) b229376_0_2 b229376_2_4
private theorem b229376_4_5 : rowSum 4359654 229376 2087 513 128=23556 := run_cert (by decide +kernel)
private theorem b229376_5_6 : rowSum 4359654 229376 2087 641 128=(-10101) := run_cert (by decide +kernel)
private theorem b229376_4_6 : rowSum 4359654 229376 2087 513 256=13455 := row_join (v:=4359654) (i:=229376) (s:=2087) (a:=513) (n:=128) (m:=128) (l:=23556) (r:=(-10101)) b229376_4_5 b229376_5_6
private theorem b229376_6_7 : rowSum 4359654 229376 2087 769 128=7446 := run_cert (by decide +kernel)
private theorem b229376_7_8 : rowSum 4359654 229376 2087 897 128=(-8052) := run_cert (by decide +kernel)
private theorem b229376_6_8 : rowSum 4359654 229376 2087 769 256=(-606) := row_join (v:=4359654) (i:=229376) (s:=2087) (a:=769) (n:=128) (m:=128) (l:=7446) (r:=(-8052)) b229376_6_7 b229376_7_8
private theorem b229376_4_8 : rowSum 4359654 229376 2087 513 512=12849 := row_join (v:=4359654) (i:=229376) (s:=2087) (a:=513) (n:=256) (m:=256) (l:=13455) (r:=(-606)) b229376_4_6 b229376_6_8
private theorem b229376_0_8 : rowSum 4359654 229376 2087 1 1024=96 := row_join (v:=4359654) (i:=229376) (s:=2087) (a:=1) (n:=512) (m:=512) (l:=(-12753)) (r:=12849) b229376_0_4 b229376_4_8
private theorem b229376_8_9 : rowSum 4359654 229376 2087 1025 128=(-6961) := run_cert (by decide +kernel)
private theorem b229376_9_10 : rowSum 4359654 229376 2087 1153 128=9427 := run_cert (by decide +kernel)
private theorem b229376_8_10 : rowSum 4359654 229376 2087 1025 256=2466 := row_join (v:=4359654) (i:=229376) (s:=2087) (a:=1025) (n:=128) (m:=128) (l:=(-6961)) (r:=9427) b229376_8_9 b229376_9_10
private theorem b229376_10_11 : rowSum 4359654 229376 2087 1281 128=12656 := run_cert (by decide +kernel)
private theorem b229376_11_12 : rowSum 4359654 229376 2087 1409 128=(-11530) := run_cert (by decide +kernel)
private theorem b229376_10_12 : rowSum 4359654 229376 2087 1281 256=1126 := row_join (v:=4359654) (i:=229376) (s:=2087) (a:=1281) (n:=128) (m:=128) (l:=12656) (r:=(-11530)) b229376_10_11 b229376_11_12
private theorem b229376_8_12 : rowSum 4359654 229376 2087 1025 512=3592 := row_join (v:=4359654) (i:=229376) (s:=2087) (a:=1025) (n:=256) (m:=256) (l:=2466) (r:=1126) b229376_8_10 b229376_10_12
private theorem b229376_12_13 : rowSum 4359654 229376 2087 1537 128=(-7600) := run_cert (by decide +kernel)
private theorem b229376_13_14 : rowSum 4359654 229376 2087 1665 128=208 := run_cert (by decide +kernel)
private theorem b229376_12_14 : rowSum 4359654 229376 2087 1537 256=(-7392) := row_join (v:=4359654) (i:=229376) (s:=2087) (a:=1537) (n:=128) (m:=128) (l:=(-7600)) (r:=208) b229376_12_13 b229376_13_14
private theorem b229376_14_15 : rowSum 4359654 229376 2087 1793 128=1641 := run_cert (by decide +kernel)
private theorem b229376_15_16 : rowSum 4359654 229376 2087 1921 128=2043 := run_cert (by decide +kernel)
private theorem b229376_16_17 : rowSum 4359654 229376 2087 2049 39=21 := run_cert (by decide +kernel)
private theorem b229376_15_17 : rowSum 4359654 229376 2087 1921 167=2064 := row_join (v:=4359654) (i:=229376) (s:=2087) (a:=1921) (n:=128) (m:=39) (l:=2043) (r:=21) b229376_15_16 b229376_16_17
private theorem b229376_14_17 : rowSum 4359654 229376 2087 1793 295=3705 := row_join (v:=4359654) (i:=229376) (s:=2087) (a:=1793) (n:=128) (m:=167) (l:=1641) (r:=2064) b229376_14_15 b229376_15_17
private theorem b229376_12_17 : rowSum 4359654 229376 2087 1537 551=(-3687) := row_join (v:=4359654) (i:=229376) (s:=2087) (a:=1537) (n:=256) (m:=295) (l:=(-7392)) (r:=3705) b229376_12_14 b229376_14_17
private theorem b229376_8_17 : rowSum 4359654 229376 2087 1025 1063=(-95) := row_join (v:=4359654) (i:=229376) (s:=2087) (a:=1025) (n:=512) (m:=551) (l:=3592) (r:=(-3687)) b229376_8_12 b229376_12_17
private theorem b229376_0_17 : rowSum 4359654 229376 2087 1 2087=1 := row_join (v:=4359654) (i:=229376) (s:=2087) (a:=1) (n:=1024) (m:=1063) (l:=96) (r:=(-95)) b229376_0_8 b229376_8_17
theorem r229376 : ValidRow 229376 := by
  have root : 2087 = (A/229376).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b229376_0_17
private theorem b245760_0_1 : rowSum 4069010 245760 2017 1 128=1334 := run_cert (by decide +kernel)
private theorem b245760_1_2 : rowSum 4069010 245760 2017 129 128=18453 := run_cert (by decide +kernel)
private theorem b245760_0_2 : rowSum 4069010 245760 2017 1 256=19787 := row_join (v:=4069010) (i:=245760) (s:=2017) (a:=1) (n:=128) (m:=128) (l:=1334) (r:=18453) b245760_0_1 b245760_1_2
private theorem b245760_2_3 : rowSum 4069010 245760 2017 257 128=(-15425) := run_cert (by decide +kernel)
private theorem b245760_3_4 : rowSum 4069010 245760 2017 385 128=(-15525) := run_cert (by decide +kernel)
private theorem b245760_2_4 : rowSum 4069010 245760 2017 257 256=(-30950) := row_join (v:=4069010) (i:=245760) (s:=2017) (a:=257) (n:=128) (m:=128) (l:=(-15425)) (r:=(-15525)) b245760_2_3 b245760_3_4
private theorem b245760_0_4 : rowSum 4069010 245760 2017 1 512=(-11163) := row_join (v:=4069010) (i:=245760) (s:=2017) (a:=1) (n:=256) (m:=256) (l:=19787) (r:=(-30950)) b245760_0_2 b245760_2_4
private theorem b245760_4_5 : rowSum 4069010 245760 2017 513 128=20583 := run_cert (by decide +kernel)
private theorem b245760_5_6 : rowSum 4069010 245760 2017 641 128=(-8234) := run_cert (by decide +kernel)
private theorem b245760_4_6 : rowSum 4069010 245760 2017 513 256=12349 := row_join (v:=4069010) (i:=245760) (s:=2017) (a:=513) (n:=128) (m:=128) (l:=20583) (r:=(-8234)) b245760_4_5 b245760_5_6
private theorem b245760_6_7 : rowSum 4069010 245760 2017 769 128=6548 := run_cert (by decide +kernel)
private theorem b245760_7_8 : rowSum 4069010 245760 2017 897 128=(-8257) := run_cert (by decide +kernel)
private theorem b245760_6_8 : rowSum 4069010 245760 2017 769 256=(-1709) := row_join (v:=4069010) (i:=245760) (s:=2017) (a:=769) (n:=128) (m:=128) (l:=6548) (r:=(-8257)) b245760_6_7 b245760_7_8
private theorem b245760_4_8 : rowSum 4069010 245760 2017 513 512=10640 := row_join (v:=4069010) (i:=245760) (s:=2017) (a:=513) (n:=256) (m:=256) (l:=12349) (r:=(-1709)) b245760_4_6 b245760_6_8
private theorem b245760_0_8 : rowSum 4069010 245760 2017 1 1024=(-523) := row_join (v:=4069010) (i:=245760) (s:=2017) (a:=1) (n:=512) (m:=512) (l:=(-11163)) (r:=10640) b245760_0_4 b245760_4_8
private theorem b245760_8_9 : rowSum 4069010 245760 2017 1025 128=(-5692) := run_cert (by decide +kernel)
private theorem b245760_9_10 : rowSum 4069010 245760 2017 1153 128=9907 := run_cert (by decide +kernel)
private theorem b245760_8_10 : rowSum 4069010 245760 2017 1025 256=4215 := row_join (v:=4069010) (i:=245760) (s:=2017) (a:=1025) (n:=128) (m:=128) (l:=(-5692)) (r:=9907) b245760_8_9 b245760_9_10
private theorem b245760_10_11 : rowSum 4069010 245760 2017 1281 128=8849 := run_cert (by decide +kernel)
private theorem b245760_11_12 : rowSum 4069010 245760 2017 1409 128=(-10027) := run_cert (by decide +kernel)
private theorem b245760_10_12 : rowSum 4069010 245760 2017 1281 256=(-1178) := row_join (v:=4069010) (i:=245760) (s:=2017) (a:=1281) (n:=128) (m:=128) (l:=8849) (r:=(-10027)) b245760_10_11 b245760_11_12
private theorem b245760_8_12 : rowSum 4069010 245760 2017 1025 512=3037 := row_join (v:=4069010) (i:=245760) (s:=2017) (a:=1025) (n:=256) (m:=256) (l:=4215) (r:=(-1178)) b245760_8_10 b245760_10_12
private theorem b245760_12_13 : rowSum 4069010 245760 2017 1537 128=(-5615) := run_cert (by decide +kernel)
private theorem b245760_13_14 : rowSum 4069010 245760 2017 1665 128=(-102) := run_cert (by decide +kernel)
private theorem b245760_12_14 : rowSum 4069010 245760 2017 1537 256=(-5717) := row_join (v:=4069010) (i:=245760) (s:=2017) (a:=1537) (n:=128) (m:=128) (l:=(-5615)) (r:=(-102)) b245760_12_13 b245760_13_14
private theorem b245760_14_15 : rowSum 4069010 245760 2017 1793 128=2143 := run_cert (by decide +kernel)
private theorem b245760_15_16 : rowSum 4069010 245760 2017 1921 97=1061 := run_cert (by decide +kernel)
private theorem b245760_14_16 : rowSum 4069010 245760 2017 1793 225=3204 := row_join (v:=4069010) (i:=245760) (s:=2017) (a:=1793) (n:=128) (m:=97) (l:=2143) (r:=1061) b245760_14_15 b245760_15_16
private theorem b245760_12_16 : rowSum 4069010 245760 2017 1537 481=(-2513) := row_join (v:=4069010) (i:=245760) (s:=2017) (a:=1537) (n:=256) (m:=225) (l:=(-5717)) (r:=3204) b245760_12_14 b245760_14_16
private theorem b245760_8_16 : rowSum 4069010 245760 2017 1025 993=524 := row_join (v:=4069010) (i:=245760) (s:=2017) (a:=1025) (n:=512) (m:=481) (l:=3037) (r:=(-2513)) b245760_8_12 b245760_12_16
private theorem b245760_0_16 : rowSum 4069010 245760 2017 1 2017=1 := row_join (v:=4069010) (i:=245760) (s:=2017) (a:=1) (n:=1024) (m:=993) (l:=(-523)) (r:=524) b245760_0_8 b245760_8_16
theorem r245760 : ValidRow 245760 := by
  have root : 2017 = (A/245760).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b245760_0_16
private theorem b262144_0_1 : rowSum 3814697 262144 1953 1 128=1659 := run_cert (by decide +kernel)
private theorem b262144_1_2 : rowSum 3814697 262144 1953 129 128=16850 := run_cert (by decide +kernel)
private theorem b262144_0_2 : rowSum 3814697 262144 1953 1 256=18509 := row_join (v:=3814697) (i:=262144) (s:=1953) (a:=1) (n:=128) (m:=128) (l:=1659) (r:=16850) b262144_0_1 b262144_1_2
private theorem b262144_2_3 : rowSum 3814697 262144 1953 257 128=(-14829) := run_cert (by decide +kernel)
private theorem b262144_3_4 : rowSum 3814697 262144 1953 385 128=(-13774) := run_cert (by decide +kernel)
private theorem b262144_2_4 : rowSum 3814697 262144 1953 257 256=(-28603) := row_join (v:=3814697) (i:=262144) (s:=1953) (a:=257) (n:=128) (m:=128) (l:=(-14829)) (r:=(-13774)) b262144_2_3 b262144_3_4
private theorem b262144_0_4 : rowSum 3814697 262144 1953 1 512=(-10094) := row_join (v:=3814697) (i:=262144) (s:=1953) (a:=1) (n:=256) (m:=256) (l:=18509) (r:=(-28603)) b262144_0_2 b262144_2_4
private theorem b262144_4_5 : rowSum 3814697 262144 1953 513 128=18799 := run_cert (by decide +kernel)
private theorem b262144_5_6 : rowSum 3814697 262144 1953 641 128=(-7471) := run_cert (by decide +kernel)
private theorem b262144_4_6 : rowSum 3814697 262144 1953 513 256=11328 := row_join (v:=3814697) (i:=262144) (s:=1953) (a:=513) (n:=128) (m:=128) (l:=18799) (r:=(-7471)) b262144_4_5 b262144_5_6
private theorem b262144_6_7 : rowSum 3814697 262144 1953 769 128=5541 := run_cert (by decide +kernel)
private theorem b262144_7_8 : rowSum 3814697 262144 1953 897 128=(-7601) := run_cert (by decide +kernel)
private theorem b262144_6_8 : rowSum 3814697 262144 1953 769 256=(-2060) := row_join (v:=3814697) (i:=262144) (s:=1953) (a:=769) (n:=128) (m:=128) (l:=5541) (r:=(-7601)) b262144_6_7 b262144_7_8
private theorem b262144_4_8 : rowSum 3814697 262144 1953 513 512=9268 := row_join (v:=3814697) (i:=262144) (s:=1953) (a:=513) (n:=256) (m:=256) (l:=11328) (r:=(-2060)) b262144_4_6 b262144_6_8
private theorem b262144_0_8 : rowSum 3814697 262144 1953 1 1024=(-826) := row_join (v:=3814697) (i:=262144) (s:=1953) (a:=1) (n:=512) (m:=512) (l:=(-10094)) (r:=9268) b262144_0_4 b262144_4_8
private theorem b262144_8_9 : rowSum 3814697 262144 1953 1025 128=(-3585) := run_cert (by decide +kernel)
private theorem b262144_9_10 : rowSum 3814697 262144 1953 1153 128=7820 := run_cert (by decide +kernel)
private theorem b262144_8_10 : rowSum 3814697 262144 1953 1025 256=4235 := row_join (v:=3814697) (i:=262144) (s:=1953) (a:=1025) (n:=128) (m:=128) (l:=(-3585)) (r:=7820) b262144_8_9 b262144_9_10
private theorem b262144_10_11 : rowSum 3814697 262144 1953 1281 128=6144 := run_cert (by decide +kernel)
private theorem b262144_11_12 : rowSum 3814697 262144 1953 1409 128=(-6988) := run_cert (by decide +kernel)
private theorem b262144_10_12 : rowSum 3814697 262144 1953 1281 256=(-844) := row_join (v:=3814697) (i:=262144) (s:=1953) (a:=1281) (n:=128) (m:=128) (l:=6144) (r:=(-6988)) b262144_10_11 b262144_11_12
private theorem b262144_8_12 : rowSum 3814697 262144 1953 1025 512=3391 := row_join (v:=3814697) (i:=262144) (s:=1953) (a:=1025) (n:=256) (m:=256) (l:=4235) (r:=(-844)) b262144_8_10 b262144_10_12
private theorem b262144_12_13 : rowSum 3814697 262144 1953 1537 128=(-5367) := run_cert (by decide +kernel)
private theorem b262144_13_14 : rowSum 3814697 262144 1953 1665 128=955 := run_cert (by decide +kernel)
private theorem b262144_12_14 : rowSum 3814697 262144 1953 1537 256=(-4412) := row_join (v:=3814697) (i:=262144) (s:=1953) (a:=1537) (n:=128) (m:=128) (l:=(-5367)) (r:=955) b262144_12_13 b262144_13_14
private theorem b262144_14_15 : rowSum 3814697 262144 1953 1793 128=1580 := run_cert (by decide +kernel)
private theorem b262144_15_16 : rowSum 3814697 262144 1953 1921 33=268 := run_cert (by decide +kernel)
private theorem b262144_14_16 : rowSum 3814697 262144 1953 1793 161=1848 := row_join (v:=3814697) (i:=262144) (s:=1953) (a:=1793) (n:=128) (m:=33) (l:=1580) (r:=268) b262144_14_15 b262144_15_16
private theorem b262144_12_16 : rowSum 3814697 262144 1953 1537 417=(-2564) := row_join (v:=3814697) (i:=262144) (s:=1953) (a:=1537) (n:=256) (m:=161) (l:=(-4412)) (r:=1848) b262144_12_14 b262144_14_16
private theorem b262144_8_16 : rowSum 3814697 262144 1953 1025 929=827 := row_join (v:=3814697) (i:=262144) (s:=1953) (a:=1025) (n:=512) (m:=417) (l:=3391) (r:=(-2564)) b262144_8_12 b262144_12_16
private theorem b262144_0_16 : rowSum 3814697 262144 1953 1 1953=1 := row_join (v:=3814697) (i:=262144) (s:=1953) (a:=1) (n:=1024) (m:=929) (l:=(-826)) (r:=827) b262144_0_8 b262144_8_16
theorem r262144 : ValidRow 262144 := by
  have root : 1953 = (A/262144).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b262144_0_16
private theorem b278528_0_1 : rowSum 3590303 278528 1894 1 128=1689 := run_cert (by decide +kernel)
private theorem b278528_1_2 : rowSum 3590303 278528 1894 129 128=15898 := run_cert (by decide +kernel)
private theorem b278528_2_3 : rowSum 3590303 278528 1894 257 128=(-14569) := run_cert (by decide +kernel)
private theorem b278528_1_3 : rowSum 3590303 278528 1894 129 256=1329 := row_join (v:=3590303) (i:=278528) (s:=1894) (a:=129) (n:=128) (m:=128) (l:=15898) (r:=(-14569)) b278528_1_2 b278528_2_3
private theorem b278528_0_3 : rowSum 3590303 278528 1894 1 384=3018 := row_join (v:=3590303) (i:=278528) (s:=1894) (a:=1) (n:=128) (m:=256) (l:=1689) (r:=1329) b278528_0_1 b278528_1_3
private theorem b278528_3_4 : rowSum 3590303 278528 1894 385 128=(-12441) := run_cert (by decide +kernel)
private theorem b278528_4_5 : rowSum 3590303 278528 1894 513 128=17801 := run_cert (by decide +kernel)
private theorem b278528_3_5 : rowSum 3590303 278528 1894 385 256=5360 := row_join (v:=3590303) (i:=278528) (s:=1894) (a:=385) (n:=128) (m:=128) (l:=(-12441)) (r:=17801) b278528_3_4 b278528_4_5
private theorem b278528_5_6 : rowSum 3590303 278528 1894 641 128=(-6700) := run_cert (by decide +kernel)
private theorem b278528_6_7 : rowSum 3590303 278528 1894 769 128=3991 := run_cert (by decide +kernel)
private theorem b278528_5_7 : rowSum 3590303 278528 1894 641 256=(-2709) := row_join (v:=3590303) (i:=278528) (s:=1894) (a:=641) (n:=128) (m:=128) (l:=(-6700)) (r:=3991) b278528_5_6 b278528_6_7
private theorem b278528_3_7 : rowSum 3590303 278528 1894 385 512=2651 := row_join (v:=3590303) (i:=278528) (s:=1894) (a:=385) (n:=256) (m:=256) (l:=5360) (r:=(-2709)) b278528_3_5 b278528_5_7
private theorem b278528_0_7 : rowSum 3590303 278528 1894 1 896=5669 := row_join (v:=3590303) (i:=278528) (s:=1894) (a:=1) (n:=384) (m:=512) (l:=3018) (r:=2651) b278528_0_3 b278528_3_7
private theorem b278528_7_8 : rowSum 3590303 278528 1894 897 128=(-6234) := run_cert (by decide +kernel)
private theorem b278528_8_9 : rowSum 3590303 278528 1894 1025 128=(-2446) := run_cert (by decide +kernel)
private theorem b278528_7_9 : rowSum 3590303 278528 1894 897 256=(-8680) := row_join (v:=3590303) (i:=278528) (s:=1894) (a:=897) (n:=128) (m:=128) (l:=(-6234)) (r:=(-2446)) b278528_7_8 b278528_8_9
private theorem b278528_9_10 : rowSum 3590303 278528 1894 1153 128=4775 := run_cert (by decide +kernel)
private theorem b278528_10_11 : rowSum 3590303 278528 1894 1281 128=6990 := run_cert (by decide +kernel)
private theorem b278528_9_11 : rowSum 3590303 278528 1894 1153 256=11765 := row_join (v:=3590303) (i:=278528) (s:=1894) (a:=1153) (n:=128) (m:=128) (l:=4775) (r:=6990) b278528_9_10 b278528_10_11
private theorem b278528_7_11 : rowSum 3590303 278528 1894 897 512=3085 := row_join (v:=3590303) (i:=278528) (s:=1894) (a:=897) (n:=256) (m:=256) (l:=(-8680)) (r:=11765) b278528_7_9 b278528_9_11
private theorem b278528_11_12 : rowSum 3590303 278528 1894 1409 128=(-7038) := run_cert (by decide +kernel)
private theorem b278528_12_13 : rowSum 3590303 278528 1894 1537 128=(-3159) := run_cert (by decide +kernel)
private theorem b278528_11_13 : rowSum 3590303 278528 1894 1409 256=(-10197) := row_join (v:=3590303) (i:=278528) (s:=1894) (a:=1409) (n:=128) (m:=128) (l:=(-7038)) (r:=(-3159)) b278528_11_12 b278528_12_13
private theorem b278528_13_14 : rowSum 3590303 278528 1894 1665 128=634 := run_cert (by decide +kernel)
private theorem b278528_14_15 : rowSum 3590303 278528 1894 1793 102=810 := run_cert (by decide +kernel)
private theorem b278528_13_15 : rowSum 3590303 278528 1894 1665 230=1444 := row_join (v:=3590303) (i:=278528) (s:=1894) (a:=1665) (n:=128) (m:=102) (l:=634) (r:=810) b278528_13_14 b278528_14_15
private theorem b278528_11_15 : rowSum 3590303 278528 1894 1409 486=(-8753) := row_join (v:=3590303) (i:=278528) (s:=1894) (a:=1409) (n:=256) (m:=230) (l:=(-10197)) (r:=1444) b278528_11_13 b278528_13_15
private theorem b278528_7_15 : rowSum 3590303 278528 1894 897 998=(-5668) := row_join (v:=3590303) (i:=278528) (s:=1894) (a:=897) (n:=512) (m:=486) (l:=3085) (r:=(-8753)) b278528_7_11 b278528_11_15
private theorem b278528_0_15 : rowSum 3590303 278528 1894 1 1894=1 := row_join (v:=3590303) (i:=278528) (s:=1894) (a:=1) (n:=896) (m:=998) (l:=5669) (r:=(-5668)) b278528_0_7 b278528_7_15
theorem r278528 : ValidRow 278528 := by
  have root : 1894 = (A/278528).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b278528_0_15
private theorem b294912_0_1 : rowSum 3390842 294912 1841 1 128=1684 := run_cert (by decide +kernel)
private theorem b294912_1_2 : rowSum 3390842 294912 1841 129 128=14953 := run_cert (by decide +kernel)
private theorem b294912_2_3 : rowSum 3390842 294912 1841 257 128=(-13619) := run_cert (by decide +kernel)
private theorem b294912_1_3 : rowSum 3390842 294912 1841 129 256=1334 := row_join (v:=3390842) (i:=294912) (s:=1841) (a:=129) (n:=128) (m:=128) (l:=14953) (r:=(-13619)) b294912_1_2 b294912_2_3
private theorem b294912_0_3 : rowSum 3390842 294912 1841 1 384=3018 := row_join (v:=3390842) (i:=294912) (s:=1841) (a:=1) (n:=128) (m:=256) (l:=1684) (r:=1334) b294912_0_1 b294912_1_3
private theorem b294912_3_4 : rowSum 3390842 294912 1841 385 128=(-12179) := run_cert (by decide +kernel)
private theorem b294912_4_5 : rowSum 3390842 294912 1841 513 128=17357 := run_cert (by decide +kernel)
private theorem b294912_3_5 : rowSum 3390842 294912 1841 385 256=5178 := row_join (v:=3390842) (i:=294912) (s:=1841) (a:=385) (n:=128) (m:=128) (l:=(-12179)) (r:=17357) b294912_3_4 b294912_4_5
private theorem b294912_5_6 : rowSum 3390842 294912 1841 641 128=(-6705) := run_cert (by decide +kernel)
private theorem b294912_6_7 : rowSum 3390842 294912 1841 769 128=3346 := run_cert (by decide +kernel)
private theorem b294912_5_7 : rowSum 3390842 294912 1841 641 256=(-3359) := row_join (v:=3390842) (i:=294912) (s:=1841) (a:=641) (n:=128) (m:=128) (l:=(-6705)) (r:=3346) b294912_5_6 b294912_6_7
private theorem b294912_3_7 : rowSum 3390842 294912 1841 385 512=1819 := row_join (v:=3390842) (i:=294912) (s:=1841) (a:=385) (n:=256) (m:=256) (l:=5178) (r:=(-3359)) b294912_3_5 b294912_5_7
private theorem b294912_0_7 : rowSum 3390842 294912 1841 1 896=4837 := row_join (v:=3390842) (i:=294912) (s:=1841) (a:=1) (n:=384) (m:=512) (l:=3018) (r:=1819) b294912_0_3 b294912_3_7
private theorem b294912_7_8 : rowSum 3390842 294912 1841 897 128=(-4337) := run_cert (by decide +kernel)
private theorem b294912_8_9 : rowSum 3390842 294912 1841 1025 128=(-3461) := run_cert (by decide +kernel)
private theorem b294912_7_9 : rowSum 3390842 294912 1841 897 256=(-7798) := row_join (v:=3390842) (i:=294912) (s:=1841) (a:=897) (n:=128) (m:=128) (l:=(-4337)) (r:=(-3461)) b294912_7_8 b294912_8_9
private theorem b294912_9_10 : rowSum 3390842 294912 1841 1153 128=4095 := run_cert (by decide +kernel)
private theorem b294912_10_11 : rowSum 3390842 294912 1841 1281 128=6064 := run_cert (by decide +kernel)
private theorem b294912_9_11 : rowSum 3390842 294912 1841 1153 256=10159 := row_join (v:=3390842) (i:=294912) (s:=1841) (a:=1153) (n:=128) (m:=128) (l:=4095) (r:=6064) b294912_9_10 b294912_10_11
private theorem b294912_7_11 : rowSum 3390842 294912 1841 897 512=2361 := row_join (v:=3390842) (i:=294912) (s:=1841) (a:=897) (n:=256) (m:=256) (l:=(-7798)) (r:=10159) b294912_7_9 b294912_9_11
private theorem b294912_11_12 : rowSum 3390842 294912 1841 1409 128=(-5103) := run_cert (by decide +kernel)
private theorem b294912_12_13 : rowSum 3390842 294912 1841 1537 128=(-2631) := run_cert (by decide +kernel)
private theorem b294912_11_13 : rowSum 3390842 294912 1841 1409 256=(-7734) := row_join (v:=3390842) (i:=294912) (s:=1841) (a:=1409) (n:=128) (m:=128) (l:=(-5103)) (r:=(-2631)) b294912_11_12 b294912_12_13
private theorem b294912_13_14 : rowSum 3390842 294912 1841 1665 128=380 := run_cert (by decide +kernel)
private theorem b294912_14_15 : rowSum 3390842 294912 1841 1793 49=157 := run_cert (by decide +kernel)
private theorem b294912_13_15 : rowSum 3390842 294912 1841 1665 177=537 := row_join (v:=3390842) (i:=294912) (s:=1841) (a:=1665) (n:=128) (m:=49) (l:=380) (r:=157) b294912_13_14 b294912_14_15
private theorem b294912_11_15 : rowSum 3390842 294912 1841 1409 433=(-7197) := row_join (v:=3390842) (i:=294912) (s:=1841) (a:=1409) (n:=256) (m:=177) (l:=(-7734)) (r:=537) b294912_11_13 b294912_13_15
private theorem b294912_7_15 : rowSum 3390842 294912 1841 897 945=(-4836) := row_join (v:=3390842) (i:=294912) (s:=1841) (a:=897) (n:=512) (m:=433) (l:=2361) (r:=(-7197)) b294912_7_11 b294912_11_15
private theorem b294912_0_15 : rowSum 3390842 294912 1841 1 1841=1 := row_join (v:=3390842) (i:=294912) (s:=1841) (a:=1) (n:=896) (m:=945) (l:=4837) (r:=(-4836)) b294912_0_7 b294912_7_15
theorem r294912 : ValidRow 294912 := by
  have root : 1841 = (A/294912).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b294912_0_15
private theorem b311296_0_1 : rowSum 3212376 311296 1792 1 128=1633 := run_cert (by decide +kernel)
private theorem b311296_1_2 : rowSum 3212376 311296 1792 129 128=14160 := run_cert (by decide +kernel)
private theorem b311296_2_3 : rowSum 3212376 311296 1792 257 128=(-12394) := run_cert (by decide +kernel)
private theorem b311296_1_3 : rowSum 3212376 311296 1792 129 256=1766 := row_join (v:=3212376) (i:=311296) (s:=1792) (a:=129) (n:=128) (m:=128) (l:=14160) (r:=(-12394)) b311296_1_2 b311296_2_3
private theorem b311296_0_3 : rowSum 3212376 311296 1792 1 384=3399 := row_join (v:=3212376) (i:=311296) (s:=1792) (a:=1) (n:=128) (m:=256) (l:=1633) (r:=1766) b311296_0_1 b311296_1_3
private theorem b311296_3_4 : rowSum 3212376 311296 1792 385 128=(-12363) := run_cert (by decide +kernel)
private theorem b311296_4_5 : rowSum 3212376 311296 1792 513 128=16705 := run_cert (by decide +kernel)
private theorem b311296_3_5 : rowSum 3212376 311296 1792 385 256=4342 := row_join (v:=3212376) (i:=311296) (s:=1792) (a:=385) (n:=128) (m:=128) (l:=(-12363)) (r:=16705) b311296_3_4 b311296_4_5
private theorem b311296_5_6 : rowSum 3212376 311296 1792 641 128=(-6673) := run_cert (by decide +kernel)
private theorem b311296_6_7 : rowSum 3212376 311296 1792 769 128=3266 := run_cert (by decide +kernel)
private theorem b311296_5_7 : rowSum 3212376 311296 1792 641 256=(-3407) := row_join (v:=3212376) (i:=311296) (s:=1792) (a:=641) (n:=128) (m:=128) (l:=(-6673)) (r:=3266) b311296_5_6 b311296_6_7
private theorem b311296_3_7 : rowSum 3212376 311296 1792 385 512=935 := row_join (v:=3212376) (i:=311296) (s:=1792) (a:=385) (n:=256) (m:=256) (l:=4342) (r:=(-3407)) b311296_3_5 b311296_5_7
private theorem b311296_0_7 : rowSum 3212376 311296 1792 1 896=4334 := row_join (v:=3212376) (i:=311296) (s:=1792) (a:=1) (n:=384) (m:=512) (l:=3399) (r:=935) b311296_0_3 b311296_3_7
private theorem b311296_7_8 : rowSum 3212376 311296 1792 897 128=(-2967) := run_cert (by decide +kernel)
private theorem b311296_8_9 : rowSum 3212376 311296 1792 1025 128=(-5103) := run_cert (by decide +kernel)
private theorem b311296_9_10 : rowSum 3212376 311296 1792 1153 128=4984 := run_cert (by decide +kernel)
private theorem b311296_8_10 : rowSum 3212376 311296 1792 1025 256=(-119) := row_join (v:=3212376) (i:=311296) (s:=1792) (a:=1025) (n:=128) (m:=128) (l:=(-5103)) (r:=4984) b311296_8_9 b311296_9_10
private theorem b311296_7_10 : rowSum 3212376 311296 1792 897 384=(-3086) := row_join (v:=3212376) (i:=311296) (s:=1792) (a:=897) (n:=128) (m:=256) (l:=(-2967)) (r:=(-119)) b311296_7_8 b311296_8_10
private theorem b311296_10_11 : rowSum 3212376 311296 1792 1281 128=4898 := run_cert (by decide +kernel)
private theorem b311296_11_12 : rowSum 3212376 311296 1792 1409 128=(-3991) := run_cert (by decide +kernel)
private theorem b311296_10_12 : rowSum 3212376 311296 1792 1281 256=907 := row_join (v:=3212376) (i:=311296) (s:=1792) (a:=1281) (n:=128) (m:=128) (l:=4898) (r:=(-3991)) b311296_10_11 b311296_11_12
private theorem b311296_12_13 : rowSum 3212376 311296 1792 1537 128=(-1853) := run_cert (by decide +kernel)
private theorem b311296_13_14 : rowSum 3212376 311296 1792 1665 128=(-301) := run_cert (by decide +kernel)
private theorem b311296_12_14 : rowSum 3212376 311296 1792 1537 256=(-2154) := row_join (v:=3212376) (i:=311296) (s:=1792) (a:=1537) (n:=128) (m:=128) (l:=(-1853)) (r:=(-301)) b311296_12_13 b311296_13_14
private theorem b311296_10_14 : rowSum 3212376 311296 1792 1281 512=(-1247) := row_join (v:=3212376) (i:=311296) (s:=1792) (a:=1281) (n:=256) (m:=256) (l:=907) (r:=(-2154)) b311296_10_12 b311296_12_14
private theorem b311296_7_14 : rowSum 3212376 311296 1792 897 896=(-4333) := row_join (v:=3212376) (i:=311296) (s:=1792) (a:=897) (n:=384) (m:=512) (l:=(-3086)) (r:=(-1247)) b311296_7_10 b311296_10_14
private theorem b311296_0_14 : rowSum 3212376 311296 1792 1 1792=1 := row_join (v:=3212376) (i:=311296) (s:=1792) (a:=1) (n:=896) (m:=896) (l:=4334) (r:=(-4333)) b311296_0_7 b311296_7_14
theorem r311296 : ValidRow 311296 := by
  have root : 1792 = (A/311296).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b311296_0_14
private theorem b327680_0_1 : rowSum 3051757 327680 1746 1 128=1389 := run_cert (by decide +kernel)
private theorem b327680_1_2 : rowSum 3051757 327680 1746 129 128=13920 := run_cert (by decide +kernel)
private theorem b327680_2_3 : rowSum 3051757 327680 1746 257 128=(-11721) := run_cert (by decide +kernel)
private theorem b327680_1_3 : rowSum 3051757 327680 1746 129 256=2199 := row_join (v:=3051757) (i:=327680) (s:=1746) (a:=129) (n:=128) (m:=128) (l:=13920) (r:=(-11721)) b327680_1_2 b327680_2_3
private theorem b327680_0_3 : rowSum 3051757 327680 1746 1 384=3588 := row_join (v:=3051757) (i:=327680) (s:=1746) (a:=1) (n:=128) (m:=256) (l:=1389) (r:=2199) b327680_0_1 b327680_1_3
private theorem b327680_3_4 : rowSum 3051757 327680 1746 385 128=(-11976) := run_cert (by decide +kernel)
private theorem b327680_4_5 : rowSum 3051757 327680 1746 513 128=16202 := run_cert (by decide +kernel)
private theorem b327680_3_5 : rowSum 3051757 327680 1746 385 256=4226 := row_join (v:=3051757) (i:=327680) (s:=1746) (a:=385) (n:=128) (m:=128) (l:=(-11976)) (r:=16202) b327680_3_4 b327680_4_5
private theorem b327680_5_6 : rowSum 3051757 327680 1746 641 128=(-7219) := run_cert (by decide +kernel)
private theorem b327680_6_7 : rowSum 3051757 327680 1746 769 128=4018 := run_cert (by decide +kernel)
private theorem b327680_5_7 : rowSum 3051757 327680 1746 641 256=(-3201) := row_join (v:=3051757) (i:=327680) (s:=1746) (a:=641) (n:=128) (m:=128) (l:=(-7219)) (r:=4018) b327680_5_6 b327680_6_7
private theorem b327680_3_7 : rowSum 3051757 327680 1746 385 512=1025 := row_join (v:=3051757) (i:=327680) (s:=1746) (a:=385) (n:=256) (m:=256) (l:=4226) (r:=(-3201)) b327680_3_5 b327680_5_7
private theorem b327680_0_7 : rowSum 3051757 327680 1746 1 896=4613 := row_join (v:=3051757) (i:=327680) (s:=1746) (a:=1) (n:=384) (m:=512) (l:=3588) (r:=1025) b327680_0_3 b327680_3_7
private theorem b327680_7_8 : rowSum 3051757 327680 1746 897 128=(-3278) := run_cert (by decide +kernel)
private theorem b327680_8_9 : rowSum 3051757 327680 1746 1025 128=(-4943) := run_cert (by decide +kernel)
private theorem b327680_9_10 : rowSum 3051757 327680 1746 1153 128=4205 := run_cert (by decide +kernel)
private theorem b327680_8_10 : rowSum 3051757 327680 1746 1025 256=(-738) := row_join (v:=3051757) (i:=327680) (s:=1746) (a:=1025) (n:=128) (m:=128) (l:=(-4943)) (r:=4205) b327680_8_9 b327680_9_10
private theorem b327680_7_10 : rowSum 3051757 327680 1746 897 384=(-4016) := row_join (v:=3051757) (i:=327680) (s:=1746) (a:=897) (n:=128) (m:=256) (l:=(-3278)) (r:=(-738)) b327680_7_8 b327680_8_10
private theorem b327680_10_11 : rowSum 3051757 327680 1746 1281 128=5299 := run_cert (by decide +kernel)
private theorem b327680_11_12 : rowSum 3051757 327680 1746 1409 128=(-3431) := run_cert (by decide +kernel)
private theorem b327680_10_12 : rowSum 3051757 327680 1746 1281 256=1868 := row_join (v:=3051757) (i:=327680) (s:=1746) (a:=1281) (n:=128) (m:=128) (l:=5299) (r:=(-3431)) b327680_10_11 b327680_11_12
private theorem b327680_12_13 : rowSum 3051757 327680 1746 1537 128=(-1921) := run_cert (by decide +kernel)
private theorem b327680_13_14 : rowSum 3051757 327680 1746 1665 82=(-543) := run_cert (by decide +kernel)
private theorem b327680_12_14 : rowSum 3051757 327680 1746 1537 210=(-2464) := row_join (v:=3051757) (i:=327680) (s:=1746) (a:=1537) (n:=128) (m:=82) (l:=(-1921)) (r:=(-543)) b327680_12_13 b327680_13_14
private theorem b327680_10_14 : rowSum 3051757 327680 1746 1281 466=(-596) := row_join (v:=3051757) (i:=327680) (s:=1746) (a:=1281) (n:=256) (m:=210) (l:=1868) (r:=(-2464)) b327680_10_12 b327680_12_14
private theorem b327680_7_14 : rowSum 3051757 327680 1746 897 850=(-4612) := row_join (v:=3051757) (i:=327680) (s:=1746) (a:=897) (n:=384) (m:=466) (l:=(-4016)) (r:=(-596)) b327680_7_10 b327680_10_14
private theorem b327680_0_14 : rowSum 3051757 327680 1746 1 1746=1 := row_join (v:=3051757) (i:=327680) (s:=1746) (a:=1) (n:=896) (m:=850) (l:=4613) (r:=(-4612)) b327680_0_7 b327680_7_14
theorem r327680 : ValidRow 327680 := by
  have root : 1746 = (A/327680).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b327680_0_14
private theorem b344064_0_1 : rowSum 2906436 344064 1704 1 128=1178 := run_cert (by decide +kernel)
private theorem b344064_1_2 : rowSum 2906436 344064 1704 129 128=13656 := run_cert (by decide +kernel)
private theorem b344064_2_3 : rowSum 2906436 344064 1704 257 128=(-11384) := run_cert (by decide +kernel)
private theorem b344064_1_3 : rowSum 2906436 344064 1704 129 256=2272 := row_join (v:=2906436) (i:=344064) (s:=1704) (a:=129) (n:=128) (m:=128) (l:=13656) (r:=(-11384)) b344064_1_2 b344064_2_3
private theorem b344064_0_3 : rowSum 2906436 344064 1704 1 384=3450 := row_join (v:=2906436) (i:=344064) (s:=1704) (a:=1) (n:=128) (m:=256) (l:=1178) (r:=2272) b344064_0_1 b344064_1_3
private theorem b344064_3_4 : rowSum 2906436 344064 1704 385 128=(-11247) := run_cert (by decide +kernel)
private theorem b344064_4_5 : rowSum 2906436 344064 1704 513 128=15217 := run_cert (by decide +kernel)
private theorem b344064_3_5 : rowSum 2906436 344064 1704 385 256=3970 := row_join (v:=2906436) (i:=344064) (s:=1704) (a:=385) (n:=128) (m:=128) (l:=(-11247)) (r:=15217) b344064_3_4 b344064_4_5
private theorem b344064_5_6 : rowSum 2906436 344064 1704 641 128=(-7152) := run_cert (by decide +kernel)
private theorem b344064_6_7 : rowSum 2906436 344064 1704 769 128=4834 := run_cert (by decide +kernel)
private theorem b344064_5_7 : rowSum 2906436 344064 1704 641 256=(-2318) := row_join (v:=2906436) (i:=344064) (s:=1704) (a:=641) (n:=128) (m:=128) (l:=(-7152)) (r:=4834) b344064_5_6 b344064_6_7
private theorem b344064_3_7 : rowSum 2906436 344064 1704 385 512=1652 := row_join (v:=2906436) (i:=344064) (s:=1704) (a:=385) (n:=256) (m:=256) (l:=3970) (r:=(-2318)) b344064_3_5 b344064_5_7
private theorem b344064_0_7 : rowSum 2906436 344064 1704 1 896=5102 := row_join (v:=2906436) (i:=344064) (s:=1704) (a:=1) (n:=384) (m:=512) (l:=3450) (r:=1652) b344064_0_3 b344064_3_7
private theorem b344064_7_8 : rowSum 2906436 344064 1704 897 128=(-4575) := run_cert (by decide +kernel)
private theorem b344064_8_9 : rowSum 2906436 344064 1704 1025 128=(-3578) := run_cert (by decide +kernel)
private theorem b344064_9_10 : rowSum 2906436 344064 1704 1153 128=3574 := run_cert (by decide +kernel)
private theorem b344064_8_10 : rowSum 2906436 344064 1704 1025 256=(-4) := row_join (v:=2906436) (i:=344064) (s:=1704) (a:=1025) (n:=128) (m:=128) (l:=(-3578)) (r:=3574) b344064_8_9 b344064_9_10
private theorem b344064_7_10 : rowSum 2906436 344064 1704 897 384=(-4579) := row_join (v:=2906436) (i:=344064) (s:=1704) (a:=897) (n:=128) (m:=256) (l:=(-4575)) (r:=(-4)) b344064_7_8 b344064_8_10
private theorem b344064_10_11 : rowSum 2906436 344064 1704 1281 128=4768 := run_cert (by decide +kernel)
private theorem b344064_11_12 : rowSum 2906436 344064 1704 1409 128=(-2907) := run_cert (by decide +kernel)
private theorem b344064_10_12 : rowSum 2906436 344064 1704 1281 256=1861 := row_join (v:=2906436) (i:=344064) (s:=1704) (a:=1281) (n:=128) (m:=128) (l:=4768) (r:=(-2907)) b344064_10_11 b344064_11_12
private theorem b344064_12_13 : rowSum 2906436 344064 1704 1537 128=(-1986) := run_cert (by decide +kernel)
private theorem b344064_13_14 : rowSum 2906436 344064 1704 1665 40=(-397) := run_cert (by decide +kernel)
private theorem b344064_12_14 : rowSum 2906436 344064 1704 1537 168=(-2383) := row_join (v:=2906436) (i:=344064) (s:=1704) (a:=1537) (n:=128) (m:=40) (l:=(-1986)) (r:=(-397)) b344064_12_13 b344064_13_14
private theorem b344064_10_14 : rowSum 2906436 344064 1704 1281 424=(-522) := row_join (v:=2906436) (i:=344064) (s:=1704) (a:=1281) (n:=256) (m:=168) (l:=1861) (r:=(-2383)) b344064_10_12 b344064_12_14
private theorem b344064_7_14 : rowSum 2906436 344064 1704 897 808=(-5101) := row_join (v:=2906436) (i:=344064) (s:=1704) (a:=897) (n:=384) (m:=424) (l:=(-4579)) (r:=(-522)) b344064_7_10 b344064_10_14
private theorem b344064_0_14 : rowSum 2906436 344064 1704 1 1704=1 := row_join (v:=2906436) (i:=344064) (s:=1704) (a:=1) (n:=896) (m:=808) (l:=5102) (r:=(-5101)) b344064_0_7 b344064_7_14
theorem r344064 : ValidRow 344064 := by
  have root : 1704 = (A/344064).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b344064_0_14
private theorem b360448_0_1 : rowSum 2774325 360448 1665 1 128=1184 := run_cert (by decide +kernel)
private theorem b360448_1_2 : rowSum 2774325 360448 1665 129 128=12941 := run_cert (by decide +kernel)
private theorem b360448_2_3 : rowSum 2774325 360448 1665 257 128=(-10613) := run_cert (by decide +kernel)
private theorem b360448_1_3 : rowSum 2774325 360448 1665 129 256=2328 := row_join (v:=2774325) (i:=360448) (s:=1665) (a:=129) (n:=128) (m:=128) (l:=12941) (r:=(-10613)) b360448_1_2 b360448_2_3
private theorem b360448_0_3 : rowSum 2774325 360448 1665 1 384=3512 := row_join (v:=2774325) (i:=360448) (s:=1665) (a:=1) (n:=128) (m:=256) (l:=1184) (r:=2328) b360448_0_1 b360448_1_3
private theorem b360448_3_4 : rowSum 2774325 360448 1665 385 128=(-10586) := run_cert (by decide +kernel)
private theorem b360448_4_5 : rowSum 2774325 360448 1665 513 128=13983 := run_cert (by decide +kernel)
private theorem b360448_3_5 : rowSum 2774325 360448 1665 385 256=3397 := row_join (v:=2774325) (i:=360448) (s:=1665) (a:=385) (n:=128) (m:=128) (l:=(-10586)) (r:=13983) b360448_3_4 b360448_4_5
private theorem b360448_5_6 : rowSum 2774325 360448 1665 641 128=(-6779) := run_cert (by decide +kernel)
private theorem b360448_6_7 : rowSum 2774325 360448 1665 769 128=5099 := run_cert (by decide +kernel)
private theorem b360448_5_7 : rowSum 2774325 360448 1665 641 256=(-1680) := row_join (v:=2774325) (i:=360448) (s:=1665) (a:=641) (n:=128) (m:=128) (l:=(-6779)) (r:=5099) b360448_5_6 b360448_6_7
private theorem b360448_3_7 : rowSum 2774325 360448 1665 385 512=1717 := row_join (v:=2774325) (i:=360448) (s:=1665) (a:=385) (n:=256) (m:=256) (l:=3397) (r:=(-1680)) b360448_3_5 b360448_5_7
private theorem b360448_0_7 : rowSum 2774325 360448 1665 1 896=5229 := row_join (v:=2774325) (i:=360448) (s:=1665) (a:=1) (n:=384) (m:=512) (l:=3512) (r:=1717) b360448_0_3 b360448_3_7
private theorem b360448_7_8 : rowSum 2774325 360448 1665 897 128=(-5336) := run_cert (by decide +kernel)
private theorem b360448_8_9 : rowSum 2774325 360448 1665 1025 128=(-2976) := run_cert (by decide +kernel)
private theorem b360448_9_10 : rowSum 2774325 360448 1665 1153 128=4018 := run_cert (by decide +kernel)
private theorem b360448_8_10 : rowSum 2774325 360448 1665 1025 256=1042 := row_join (v:=2774325) (i:=360448) (s:=1665) (a:=1025) (n:=128) (m:=128) (l:=(-2976)) (r:=4018) b360448_8_9 b360448_9_10
private theorem b360448_7_10 : rowSum 2774325 360448 1665 897 384=(-4294) := row_join (v:=2774325) (i:=360448) (s:=1665) (a:=897) (n:=128) (m:=256) (l:=(-5336)) (r:=1042) b360448_7_8 b360448_8_10
private theorem b360448_10_11 : rowSum 2774325 360448 1665 1281 128=4040 := run_cert (by decide +kernel)
private theorem b360448_11_12 : rowSum 2774325 360448 1665 1409 128=(-2852) := run_cert (by decide +kernel)
private theorem b360448_10_12 : rowSum 2774325 360448 1665 1281 256=1188 := row_join (v:=2774325) (i:=360448) (s:=1665) (a:=1281) (n:=128) (m:=128) (l:=4040) (r:=(-2852)) b360448_10_11 b360448_11_12
private theorem b360448_12_13 : rowSum 2774325 360448 1665 1537 128=(-2111) := run_cert (by decide +kernel)
private theorem b360448_13_14 : rowSum 2774325 360448 1665 1665 1=(-11) := run_cert (by decide +kernel)
private theorem b360448_12_14 : rowSum 2774325 360448 1665 1537 129=(-2122) := row_join (v:=2774325) (i:=360448) (s:=1665) (a:=1537) (n:=128) (m:=1) (l:=(-2111)) (r:=(-11)) b360448_12_13 b360448_13_14
private theorem b360448_10_14 : rowSum 2774325 360448 1665 1281 385=(-934) := row_join (v:=2774325) (i:=360448) (s:=1665) (a:=1281) (n:=256) (m:=129) (l:=1188) (r:=(-2122)) b360448_10_12 b360448_12_14
private theorem b360448_7_14 : rowSum 2774325 360448 1665 897 769=(-5228) := row_join (v:=2774325) (i:=360448) (s:=1665) (a:=897) (n:=384) (m:=385) (l:=(-4294)) (r:=(-934)) b360448_7_10 b360448_10_14
private theorem b360448_0_14 : rowSum 2774325 360448 1665 1 1665=1 := row_join (v:=2774325) (i:=360448) (s:=1665) (a:=1) (n:=896) (m:=769) (l:=5229) (r:=(-5228)) b360448_0_7 b360448_7_14
theorem r360448 : ValidRow 360448 := by
  have root : 1665 = (A/360448).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b360448_0_14
end ButheAnchor.Seven.Diag16384Part003
