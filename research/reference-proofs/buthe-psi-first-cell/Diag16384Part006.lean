import DiagonalCheck
namespace ButheAnchor.Seven.Diag16384Part006
private theorem b851968_0_1 : rowSum 1173753 851968 1083 1 128=1032 := run_cert (by decide +kernel)
private theorem b851968_1_2 : rowSum 1173753 851968 1083 129 128=5086 := run_cert (by decide +kernel)
private theorem b851968_0_2 : rowSum 1173753 851968 1083 1 256=6118 := row_join (v:=1173753) (i:=851968) (s:=1083) (a:=1) (n:=128) (m:=128) (l:=1032) (r:=5086) b851968_0_1 b851968_1_2
private theorem b851968_2_3 : rowSum 1173753 851968 1083 257 128=(-4103) := run_cert (by decide +kernel)
private theorem b851968_3_4 : rowSum 1173753 851968 1083 385 128=(-4310) := run_cert (by decide +kernel)
private theorem b851968_2_4 : rowSum 1173753 851968 1083 257 256=(-8413) := row_join (v:=1173753) (i:=851968) (s:=1083) (a:=257) (n:=128) (m:=128) (l:=(-4103)) (r:=(-4310)) b851968_2_3 b851968_3_4
private theorem b851968_0_4 : rowSum 1173753 851968 1083 1 512=(-2295) := row_join (v:=1173753) (i:=851968) (s:=1083) (a:=1) (n:=256) (m:=256) (l:=6118) (r:=(-8413)) b851968_0_2 b851968_2_4
private theorem b851968_4_5 : rowSum 1173753 851968 1083 513 128=5028 := run_cert (by decide +kernel)
private theorem b851968_5_6 : rowSum 1173753 851968 1083 641 128=(-2935) := run_cert (by decide +kernel)
private theorem b851968_4_6 : rowSum 1173753 851968 1083 513 256=2093 := row_join (v:=1173753) (i:=851968) (s:=1083) (a:=513) (n:=128) (m:=128) (l:=5028) (r:=(-2935)) b851968_4_5 b851968_5_6
private theorem b851968_6_7 : rowSum 1173753 851968 1083 769 128=1284 := run_cert (by decide +kernel)
private theorem b851968_7_8 : rowSum 1173753 851968 1083 897 128=(-303) := run_cert (by decide +kernel)
private theorem b851968_8_9 : rowSum 1173753 851968 1083 1025 59=(-778) := run_cert (by decide +kernel)
private theorem b851968_7_9 : rowSum 1173753 851968 1083 897 187=(-1081) := row_join (v:=1173753) (i:=851968) (s:=1083) (a:=897) (n:=128) (m:=59) (l:=(-303)) (r:=(-778)) b851968_7_8 b851968_8_9
private theorem b851968_6_9 : rowSum 1173753 851968 1083 769 315=203 := row_join (v:=1173753) (i:=851968) (s:=1083) (a:=769) (n:=128) (m:=187) (l:=1284) (r:=(-1081)) b851968_6_7 b851968_7_9
private theorem b851968_4_9 : rowSum 1173753 851968 1083 513 571=2296 := row_join (v:=1173753) (i:=851968) (s:=1083) (a:=513) (n:=256) (m:=315) (l:=2093) (r:=203) b851968_4_6 b851968_6_9
private theorem b851968_0_9 : rowSum 1173753 851968 1083 1 1083=1 := row_join (v:=1173753) (i:=851968) (s:=1083) (a:=1) (n:=512) (m:=571) (l:=(-2295)) (r:=2296) b851968_0_4 b851968_4_9
theorem r851968 : ValidRow 851968 := by
  have root : 1083 = (A/851968).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b851968_0_9
private theorem b868352_0_1 : rowSum 1151606 868352 1073 1 128=1027 := run_cert (by decide +kernel)
private theorem b868352_1_2 : rowSum 1151606 868352 1073 129 128=4945 := run_cert (by decide +kernel)
private theorem b868352_0_2 : rowSum 1151606 868352 1073 1 256=5972 := row_join (v:=1151606) (i:=868352) (s:=1073) (a:=1) (n:=128) (m:=128) (l:=1027) (r:=4945) b868352_0_1 b868352_1_2
private theorem b868352_2_3 : rowSum 1151606 868352 1073 257 128=(-4027) := run_cert (by decide +kernel)
private theorem b868352_3_4 : rowSum 1151606 868352 1073 385 128=(-4100) := run_cert (by decide +kernel)
private theorem b868352_2_4 : rowSum 1151606 868352 1073 257 256=(-8127) := row_join (v:=1151606) (i:=868352) (s:=1073) (a:=257) (n:=128) (m:=128) (l:=(-4027)) (r:=(-4100)) b868352_2_3 b868352_3_4
private theorem b868352_0_4 : rowSum 1151606 868352 1073 1 512=(-2155) := row_join (v:=1151606) (i:=868352) (s:=1073) (a:=1) (n:=256) (m:=256) (l:=5972) (r:=(-8127)) b868352_0_2 b868352_2_4
private theorem b868352_4_5 : rowSum 1151606 868352 1073 513 128=4796 := run_cert (by decide +kernel)
private theorem b868352_5_6 : rowSum 1151606 868352 1073 641 128=(-2831) := run_cert (by decide +kernel)
private theorem b868352_4_6 : rowSum 1151606 868352 1073 513 256=1965 := row_join (v:=1151606) (i:=868352) (s:=1073) (a:=513) (n:=128) (m:=128) (l:=4796) (r:=(-2831)) b868352_4_5 b868352_5_6
private theorem b868352_6_7 : rowSum 1151606 868352 1073 769 128=1256 := run_cert (by decide +kernel)
private theorem b868352_7_8 : rowSum 1151606 868352 1073 897 128=(-463) := run_cert (by decide +kernel)
private theorem b868352_8_9 : rowSum 1151606 868352 1073 1025 49=(-602) := run_cert (by decide +kernel)
private theorem b868352_7_9 : rowSum 1151606 868352 1073 897 177=(-1065) := row_join (v:=1151606) (i:=868352) (s:=1073) (a:=897) (n:=128) (m:=49) (l:=(-463)) (r:=(-602)) b868352_7_8 b868352_8_9
private theorem b868352_6_9 : rowSum 1151606 868352 1073 769 305=191 := row_join (v:=1151606) (i:=868352) (s:=1073) (a:=769) (n:=128) (m:=177) (l:=1256) (r:=(-1065)) b868352_6_7 b868352_7_9
private theorem b868352_4_9 : rowSum 1151606 868352 1073 513 561=2156 := row_join (v:=1151606) (i:=868352) (s:=1073) (a:=513) (n:=256) (m:=305) (l:=1965) (r:=191) b868352_4_6 b868352_6_9
private theorem b868352_0_9 : rowSum 1151606 868352 1073 1 1073=1 := row_join (v:=1151606) (i:=868352) (s:=1073) (a:=1) (n:=512) (m:=561) (l:=(-2155)) (r:=2156) b868352_0_4 b868352_4_9
theorem r868352 : ValidRow 868352 := by
  have root : 1073 = (A/868352).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b868352_0_9
private theorem b884736_0_1 : rowSum 1130280 884736 1063 1 128=1073 := run_cert (by decide +kernel)
private theorem b884736_1_2 : rowSum 1130280 884736 1063 129 128=4801 := run_cert (by decide +kernel)
private theorem b884736_0_2 : rowSum 1130280 884736 1063 1 256=5874 := row_join (v:=1130280) (i:=884736) (s:=1063) (a:=1) (n:=128) (m:=128) (l:=1073) (r:=4801) b884736_0_1 b884736_1_2
private theorem b884736_2_3 : rowSum 1130280 884736 1063 257 128=(-4007) := run_cert (by decide +kernel)
private theorem b884736_3_4 : rowSum 1130280 884736 1063 385 128=(-3841) := run_cert (by decide +kernel)
private theorem b884736_2_4 : rowSum 1130280 884736 1063 257 256=(-7848) := row_join (v:=1130280) (i:=884736) (s:=1063) (a:=257) (n:=128) (m:=128) (l:=(-4007)) (r:=(-3841)) b884736_2_3 b884736_3_4
private theorem b884736_0_4 : rowSum 1130280 884736 1063 1 512=(-1974) := row_join (v:=1130280) (i:=884736) (s:=1063) (a:=1) (n:=256) (m:=256) (l:=5874) (r:=(-7848)) b884736_0_2 b884736_2_4
private theorem b884736_4_5 : rowSum 1130280 884736 1063 513 128=4486 := run_cert (by decide +kernel)
private theorem b884736_5_6 : rowSum 1130280 884736 1063 641 128=(-2649) := run_cert (by decide +kernel)
private theorem b884736_4_6 : rowSum 1130280 884736 1063 513 256=1837 := row_join (v:=1130280) (i:=884736) (s:=1063) (a:=513) (n:=128) (m:=128) (l:=4486) (r:=(-2649)) b884736_4_5 b884736_5_6
private theorem b884736_6_7 : rowSum 1130280 884736 1063 769 128=1198 := run_cert (by decide +kernel)
private theorem b884736_7_8 : rowSum 1130280 884736 1063 897 128=(-676) := run_cert (by decide +kernel)
private theorem b884736_8_9 : rowSum 1130280 884736 1063 1025 39=(-384) := run_cert (by decide +kernel)
private theorem b884736_7_9 : rowSum 1130280 884736 1063 897 167=(-1060) := row_join (v:=1130280) (i:=884736) (s:=1063) (a:=897) (n:=128) (m:=39) (l:=(-676)) (r:=(-384)) b884736_7_8 b884736_8_9
private theorem b884736_6_9 : rowSum 1130280 884736 1063 769 295=138 := row_join (v:=1130280) (i:=884736) (s:=1063) (a:=769) (n:=128) (m:=167) (l:=1198) (r:=(-1060)) b884736_6_7 b884736_7_9
private theorem b884736_4_9 : rowSum 1130280 884736 1063 513 551=1975 := row_join (v:=1130280) (i:=884736) (s:=1063) (a:=513) (n:=256) (m:=295) (l:=1837) (r:=138) b884736_4_6 b884736_6_9
private theorem b884736_0_9 : rowSum 1130280 884736 1063 1 1063=1 := row_join (v:=1130280) (i:=884736) (s:=1063) (a:=1) (n:=512) (m:=551) (l:=(-1974)) (r:=1975) b884736_0_4 b884736_4_9
theorem r884736 : ValidRow 884736 := by
  have root : 1063 = (A/884736).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b884736_0_9
private theorem b901120_0_1 : rowSum 1109730 901120 1053 1 128=1111 := run_cert (by decide +kernel)
private theorem b901120_1_2 : rowSum 1109730 901120 1053 129 128=4590 := run_cert (by decide +kernel)
private theorem b901120_0_2 : rowSum 1109730 901120 1053 1 256=5701 := row_join (v:=1109730) (i:=901120) (s:=1053) (a:=1) (n:=128) (m:=128) (l:=1111) (r:=4590) b901120_0_1 b901120_1_2
private theorem b901120_2_3 : rowSum 1109730 901120 1053 257 128=(-3991) := run_cert (by decide +kernel)
private theorem b901120_3_4 : rowSum 1109730 901120 1053 385 128=(-3577) := run_cert (by decide +kernel)
private theorem b901120_2_4 : rowSum 1109730 901120 1053 257 256=(-7568) := row_join (v:=1109730) (i:=901120) (s:=1053) (a:=257) (n:=128) (m:=128) (l:=(-3991)) (r:=(-3577)) b901120_2_3 b901120_3_4
private theorem b901120_0_4 : rowSum 1109730 901120 1053 1 512=(-1867) := row_join (v:=1109730) (i:=901120) (s:=1053) (a:=1) (n:=256) (m:=256) (l:=5701) (r:=(-7568)) b901120_0_2 b901120_2_4
private theorem b901120_4_5 : rowSum 1109730 901120 1053 513 128=4219 := run_cert (by decide +kernel)
private theorem b901120_5_6 : rowSum 1109730 901120 1053 641 128=(-2427) := run_cert (by decide +kernel)
private theorem b901120_4_6 : rowSum 1109730 901120 1053 513 256=1792 := row_join (v:=1109730) (i:=901120) (s:=1053) (a:=513) (n:=128) (m:=128) (l:=4219) (r:=(-2427)) b901120_4_5 b901120_5_6
private theorem b901120_6_7 : rowSum 1109730 901120 1053 769 128=1086 := run_cert (by decide +kernel)
private theorem b901120_7_8 : rowSum 1109730 901120 1053 897 128=(-770) := run_cert (by decide +kernel)
private theorem b901120_8_9 : rowSum 1109730 901120 1053 1025 29=(-240) := run_cert (by decide +kernel)
private theorem b901120_7_9 : rowSum 1109730 901120 1053 897 157=(-1010) := row_join (v:=1109730) (i:=901120) (s:=1053) (a:=897) (n:=128) (m:=29) (l:=(-770)) (r:=(-240)) b901120_7_8 b901120_8_9
private theorem b901120_6_9 : rowSum 1109730 901120 1053 769 285=76 := row_join (v:=1109730) (i:=901120) (s:=1053) (a:=769) (n:=128) (m:=157) (l:=1086) (r:=(-1010)) b901120_6_7 b901120_7_9
private theorem b901120_4_9 : rowSum 1109730 901120 1053 513 541=1868 := row_join (v:=1109730) (i:=901120) (s:=1053) (a:=513) (n:=256) (m:=285) (l:=1792) (r:=76) b901120_4_6 b901120_6_9
private theorem b901120_0_9 : rowSum 1109730 901120 1053 1 1053=1 := row_join (v:=1109730) (i:=901120) (s:=1053) (a:=1) (n:=512) (m:=541) (l:=(-1867)) (r:=1868) b901120_0_4 b901120_4_9
theorem r901120 : ValidRow 901120 := by
  have root : 1053 = (A/901120).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b901120_0_9
private theorem b917504_0_1 : rowSum 1089913 917504 1043 1 128=1184 := run_cert (by decide +kernel)
private theorem b917504_1_2 : rowSum 1089913 917504 1043 129 128=4404 := run_cert (by decide +kernel)
private theorem b917504_0_2 : rowSum 1089913 917504 1043 1 256=5588 := row_join (v:=1089913) (i:=917504) (s:=1043) (a:=1) (n:=128) (m:=128) (l:=1184) (r:=4404) b917504_0_1 b917504_1_2
private theorem b917504_2_3 : rowSum 1089913 917504 1043 257 128=(-4038) := run_cert (by decide +kernel)
private theorem b917504_3_4 : rowSum 1089913 917504 1043 385 128=(-3366) := run_cert (by decide +kernel)
private theorem b917504_2_4 : rowSum 1089913 917504 1043 257 256=(-7404) := row_join (v:=1089913) (i:=917504) (s:=1043) (a:=257) (n:=128) (m:=128) (l:=(-4038)) (r:=(-3366)) b917504_2_3 b917504_3_4
private theorem b917504_0_4 : rowSum 1089913 917504 1043 1 512=(-1816) := row_join (v:=1089913) (i:=917504) (s:=1043) (a:=1) (n:=256) (m:=256) (l:=5588) (r:=(-7404)) b917504_0_2 b917504_2_4
private theorem b917504_4_5 : rowSum 1089913 917504 1043 513 128=4016 := run_cert (by decide +kernel)
private theorem b917504_5_6 : rowSum 1089913 917504 1043 641 128=(-2134) := run_cert (by decide +kernel)
private theorem b917504_4_6 : rowSum 1089913 917504 1043 513 256=1882 := row_join (v:=1089913) (i:=917504) (s:=1043) (a:=513) (n:=128) (m:=128) (l:=4016) (r:=(-2134)) b917504_4_5 b917504_5_6
private theorem b917504_6_7 : rowSum 1089913 917504 1043 769 128=902 := run_cert (by decide +kernel)
private theorem b917504_7_8 : rowSum 1089913 917504 1043 897 128=(-833) := run_cert (by decide +kernel)
private theorem b917504_8_9 : rowSum 1089913 917504 1043 1025 19=(-134) := run_cert (by decide +kernel)
private theorem b917504_7_9 : rowSum 1089913 917504 1043 897 147=(-967) := row_join (v:=1089913) (i:=917504) (s:=1043) (a:=897) (n:=128) (m:=19) (l:=(-833)) (r:=(-134)) b917504_7_8 b917504_8_9
private theorem b917504_6_9 : rowSum 1089913 917504 1043 769 275=(-65) := row_join (v:=1089913) (i:=917504) (s:=1043) (a:=769) (n:=128) (m:=147) (l:=902) (r:=(-967)) b917504_6_7 b917504_7_9
private theorem b917504_4_9 : rowSum 1089913 917504 1043 513 531=1817 := row_join (v:=1089913) (i:=917504) (s:=1043) (a:=513) (n:=256) (m:=275) (l:=1882) (r:=(-65)) b917504_4_6 b917504_6_9
private theorem b917504_0_9 : rowSum 1089913 917504 1043 1 1043=1 := row_join (v:=1089913) (i:=917504) (s:=1043) (a:=1) (n:=512) (m:=531) (l:=(-1816)) (r:=1817) b917504_0_4 b917504_4_9
theorem r917504 : ValidRow 917504 := by
  have root : 1043 = (A/917504).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b917504_0_9
private theorem b933888_0_1 : rowSum 1070792 933888 1034 1 128=1199 := run_cert (by decide +kernel)
private theorem b933888_1_2 : rowSum 1070792 933888 1034 129 128=4220 := run_cert (by decide +kernel)
private theorem b933888_0_2 : rowSum 1070792 933888 1034 1 256=5419 := row_join (v:=1070792) (i:=933888) (s:=1034) (a:=1) (n:=128) (m:=128) (l:=1199) (r:=4220) b933888_0_1 b933888_1_2
private theorem b933888_2_3 : rowSum 1070792 933888 1034 257 128=(-4024) := run_cert (by decide +kernel)
private theorem b933888_3_4 : rowSum 1070792 933888 1034 385 128=(-3125) := run_cert (by decide +kernel)
private theorem b933888_2_4 : rowSum 1070792 933888 1034 257 256=(-7149) := row_join (v:=1070792) (i:=933888) (s:=1034) (a:=257) (n:=128) (m:=128) (l:=(-4024)) (r:=(-3125)) b933888_2_3 b933888_3_4
private theorem b933888_0_4 : rowSum 1070792 933888 1034 1 512=(-1730) := row_join (v:=1070792) (i:=933888) (s:=1034) (a:=1) (n:=256) (m:=256) (l:=5419) (r:=(-7149)) b933888_0_2 b933888_2_4
private theorem b933888_4_5 : rowSum 1070792 933888 1034 513 128=3783 := run_cert (by decide +kernel)
private theorem b933888_5_6 : rowSum 1070792 933888 1034 641 128=(-1841) := run_cert (by decide +kernel)
private theorem b933888_4_6 : rowSum 1070792 933888 1034 513 256=1942 := row_join (v:=1070792) (i:=933888) (s:=1034) (a:=513) (n:=128) (m:=128) (l:=3783) (r:=(-1841)) b933888_4_5 b933888_5_6
private theorem b933888_6_7 : rowSum 1070792 933888 1034 769 128=684 := run_cert (by decide +kernel)
private theorem b933888_7_8 : rowSum 1070792 933888 1034 897 128=(-825) := run_cert (by decide +kernel)
private theorem b933888_8_9 : rowSum 1070792 933888 1034 1025 10=(-70) := run_cert (by decide +kernel)
private theorem b933888_7_9 : rowSum 1070792 933888 1034 897 138=(-895) := row_join (v:=1070792) (i:=933888) (s:=1034) (a:=897) (n:=128) (m:=10) (l:=(-825)) (r:=(-70)) b933888_7_8 b933888_8_9
private theorem b933888_6_9 : rowSum 1070792 933888 1034 769 266=(-211) := row_join (v:=1070792) (i:=933888) (s:=1034) (a:=769) (n:=128) (m:=138) (l:=684) (r:=(-895)) b933888_6_7 b933888_7_9
private theorem b933888_4_9 : rowSum 1070792 933888 1034 513 522=1731 := row_join (v:=1070792) (i:=933888) (s:=1034) (a:=513) (n:=256) (m:=266) (l:=1942) (r:=(-211)) b933888_4_6 b933888_6_9
private theorem b933888_0_9 : rowSum 1070792 933888 1034 1 1034=1 := row_join (v:=1070792) (i:=933888) (s:=1034) (a:=1) (n:=512) (m:=522) (l:=(-1730)) (r:=1731) b933888_0_4 b933888_4_9
theorem r933888 : ValidRow 933888 := by
  have root : 1034 = (A/933888).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b933888_0_9
private theorem b950272_0_1 : rowSum 1052330 950272 1025 1 128=1277 := run_cert (by decide +kernel)
private theorem b950272_1_2 : rowSum 1052330 950272 1025 129 128=3992 := run_cert (by decide +kernel)
private theorem b950272_0_2 : rowSum 1052330 950272 1025 1 256=5269 := row_join (v:=1052330) (i:=950272) (s:=1025) (a:=1) (n:=128) (m:=128) (l:=1277) (r:=3992) b950272_0_1 b950272_1_2
private theorem b950272_2_3 : rowSum 1052330 950272 1025 257 128=(-3986) := run_cert (by decide +kernel)
private theorem b950272_3_4 : rowSum 1052330 950272 1025 385 128=(-2879) := run_cert (by decide +kernel)
private theorem b950272_2_4 : rowSum 1052330 950272 1025 257 256=(-6865) := row_join (v:=1052330) (i:=950272) (s:=1025) (a:=257) (n:=128) (m:=128) (l:=(-3986)) (r:=(-2879)) b950272_2_3 b950272_3_4
private theorem b950272_0_4 : rowSum 1052330 950272 1025 1 512=(-1596) := row_join (v:=1052330) (i:=950272) (s:=1025) (a:=1) (n:=256) (m:=256) (l:=5269) (r:=(-6865)) b950272_0_2 b950272_2_4
private theorem b950272_4_5 : rowSum 1052330 950272 1025 513 128=3512 := run_cert (by decide +kernel)
private theorem b950272_5_6 : rowSum 1052330 950272 1025 641 128=(-1589) := run_cert (by decide +kernel)
private theorem b950272_4_6 : rowSum 1052330 950272 1025 513 256=1923 := row_join (v:=1052330) (i:=950272) (s:=1025) (a:=513) (n:=128) (m:=128) (l:=3512) (r:=(-1589)) b950272_4_5 b950272_5_6
private theorem b950272_6_7 : rowSum 1052330 950272 1025 769 128=469 := run_cert (by decide +kernel)
private theorem b950272_7_8 : rowSum 1052330 950272 1025 897 128=(-791) := run_cert (by decide +kernel)
private theorem b950272_8_9 : rowSum 1052330 950272 1025 1025 1=(-4) := run_cert (by decide +kernel)
private theorem b950272_7_9 : rowSum 1052330 950272 1025 897 129=(-795) := row_join (v:=1052330) (i:=950272) (s:=1025) (a:=897) (n:=128) (m:=1) (l:=(-791)) (r:=(-4)) b950272_7_8 b950272_8_9
private theorem b950272_6_9 : rowSum 1052330 950272 1025 769 257=(-326) := row_join (v:=1052330) (i:=950272) (s:=1025) (a:=769) (n:=128) (m:=129) (l:=469) (r:=(-795)) b950272_6_7 b950272_7_9
private theorem b950272_4_9 : rowSum 1052330 950272 1025 513 513=1597 := row_join (v:=1052330) (i:=950272) (s:=1025) (a:=513) (n:=256) (m:=257) (l:=1923) (r:=(-326)) b950272_4_6 b950272_6_9
private theorem b950272_0_9 : rowSum 1052330 950272 1025 1 1025=1 := row_join (v:=1052330) (i:=950272) (s:=1025) (a:=1) (n:=512) (m:=513) (l:=(-1596)) (r:=1597) b950272_0_4 b950272_4_9
theorem r950272 : ValidRow 950272 := by
  have root : 1025 = (A/950272).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b950272_0_9
private theorem b966656_0_1 : rowSum 1034494 966656 1017 1 128=1267 := run_cert (by decide +kernel)
private theorem b966656_1_2 : rowSum 1034494 966656 1017 129 128=3876 := run_cert (by decide +kernel)
private theorem b966656_0_2 : rowSum 1034494 966656 1017 1 256=5143 := row_join (v:=1034494) (i:=966656) (s:=1017) (a:=1) (n:=128) (m:=128) (l:=1267) (r:=3876) b966656_0_1 b966656_1_2
private theorem b966656_2_3 : rowSum 1034494 966656 1017 257 128=(-3898) := run_cert (by decide +kernel)
private theorem b966656_3_4 : rowSum 1034494 966656 1017 385 128=(-2750) := run_cert (by decide +kernel)
private theorem b966656_2_4 : rowSum 1034494 966656 1017 257 256=(-6648) := row_join (v:=1034494) (i:=966656) (s:=1017) (a:=257) (n:=128) (m:=128) (l:=(-3898)) (r:=(-2750)) b966656_2_3 b966656_3_4
private theorem b966656_0_4 : rowSum 1034494 966656 1017 1 512=(-1505) := row_join (v:=1034494) (i:=966656) (s:=1017) (a:=1) (n:=256) (m:=256) (l:=5143) (r:=(-6648)) b966656_0_2 b966656_2_4
private theorem b966656_4_5 : rowSum 1034494 966656 1017 513 128=3239 := run_cert (by decide +kernel)
private theorem b966656_5_6 : rowSum 1034494 966656 1017 641 128=(-1318) := run_cert (by decide +kernel)
private theorem b966656_4_6 : rowSum 1034494 966656 1017 513 256=1921 := row_join (v:=1034494) (i:=966656) (s:=1017) (a:=513) (n:=128) (m:=128) (l:=3239) (r:=(-1318)) b966656_4_5 b966656_5_6
private theorem b966656_6_7 : rowSum 1034494 966656 1017 769 128=287 := run_cert (by decide +kernel)
private theorem b966656_7_8 : rowSum 1034494 966656 1017 897 121=(-702) := run_cert (by decide +kernel)
private theorem b966656_6_8 : rowSum 1034494 966656 1017 769 249=(-415) := row_join (v:=1034494) (i:=966656) (s:=1017) (a:=769) (n:=128) (m:=121) (l:=287) (r:=(-702)) b966656_6_7 b966656_7_8
private theorem b966656_4_8 : rowSum 1034494 966656 1017 513 505=1506 := row_join (v:=1034494) (i:=966656) (s:=1017) (a:=513) (n:=256) (m:=249) (l:=1921) (r:=(-415)) b966656_4_6 b966656_6_8
private theorem b966656_0_8 : rowSum 1034494 966656 1017 1 1017=1 := row_join (v:=1034494) (i:=966656) (s:=1017) (a:=1) (n:=512) (m:=505) (l:=(-1505)) (r:=1506) b966656_0_4 b966656_4_8
theorem r966656 : ValidRow 966656 := by
  have root : 1017 = (A/966656).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b966656_0_8
private theorem b983040_0_1 : rowSum 1017252 983040 1008 1 128=1289 := run_cert (by decide +kernel)
private theorem b983040_1_2 : rowSum 1017252 983040 1008 129 128=3715 := run_cert (by decide +kernel)
private theorem b983040_0_2 : rowSum 1017252 983040 1008 1 256=5004 := row_join (v:=1017252) (i:=983040) (s:=1008) (a:=1) (n:=128) (m:=128) (l:=1289) (r:=3715) b983040_0_1 b983040_1_2
private theorem b983040_2_3 : rowSum 1017252 983040 1008 257 128=(-3740) := run_cert (by decide +kernel)
private theorem b983040_3_4 : rowSum 1017252 983040 1008 385 128=(-2694) := run_cert (by decide +kernel)
private theorem b983040_2_4 : rowSum 1017252 983040 1008 257 256=(-6434) := row_join (v:=1017252) (i:=983040) (s:=1008) (a:=257) (n:=128) (m:=128) (l:=(-3740)) (r:=(-2694)) b983040_2_3 b983040_3_4
private theorem b983040_0_4 : rowSum 1017252 983040 1008 1 512=(-1430) := row_join (v:=1017252) (i:=983040) (s:=1008) (a:=1) (n:=256) (m:=256) (l:=5004) (r:=(-6434)) b983040_0_2 b983040_2_4
private theorem b983040_4_5 : rowSum 1017252 983040 1008 513 128=3045 := run_cert (by decide +kernel)
private theorem b983040_5_6 : rowSum 1017252 983040 1008 641 128=(-1201) := run_cert (by decide +kernel)
private theorem b983040_4_6 : rowSum 1017252 983040 1008 513 256=1844 := row_join (v:=1017252) (i:=983040) (s:=1008) (a:=513) (n:=128) (m:=128) (l:=3045) (r:=(-1201)) b983040_4_5 b983040_5_6
private theorem b983040_6_7 : rowSum 1017252 983040 1008 769 128=155 := run_cert (by decide +kernel)
private theorem b983040_7_8 : rowSum 1017252 983040 1008 897 112=(-568) := run_cert (by decide +kernel)
private theorem b983040_6_8 : rowSum 1017252 983040 1008 769 240=(-413) := row_join (v:=1017252) (i:=983040) (s:=1008) (a:=769) (n:=128) (m:=112) (l:=155) (r:=(-568)) b983040_6_7 b983040_7_8
private theorem b983040_4_8 : rowSum 1017252 983040 1008 513 496=1431 := row_join (v:=1017252) (i:=983040) (s:=1008) (a:=513) (n:=256) (m:=240) (l:=1844) (r:=(-413)) b983040_4_6 b983040_6_8
private theorem b983040_0_8 : rowSum 1017252 983040 1008 1 1008=1 := row_join (v:=1017252) (i:=983040) (s:=1008) (a:=1) (n:=512) (m:=496) (l:=(-1430)) (r:=1431) b983040_0_4 b983040_4_8
theorem r983040 : ValidRow 983040 := by
  have root : 1008 = (A/983040).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b983040_0_8
private theorem b999424_0_1 : rowSum 1000576 999424 1000 1 128=1307 := run_cert (by decide +kernel)
private theorem b999424_1_2 : rowSum 1000576 999424 1000 129 128=3577 := run_cert (by decide +kernel)
private theorem b999424_0_2 : rowSum 1000576 999424 1000 1 256=4884 := row_join (v:=1000576) (i:=999424) (s:=1000) (a:=1) (n:=128) (m:=128) (l:=1307) (r:=3577) b999424_0_1 b999424_1_2
private theorem b999424_2_3 : rowSum 1000576 999424 1000 257 128=(-3573) := run_cert (by decide +kernel)
private theorem b999424_3_4 : rowSum 1000576 999424 1000 385 128=(-2644) := run_cert (by decide +kernel)
private theorem b999424_2_4 : rowSum 1000576 999424 1000 257 256=(-6217) := row_join (v:=1000576) (i:=999424) (s:=1000) (a:=257) (n:=128) (m:=128) (l:=(-3573)) (r:=(-2644)) b999424_2_3 b999424_3_4
private theorem b999424_0_4 : rowSum 1000576 999424 1000 1 512=(-1333) := row_join (v:=1000576) (i:=999424) (s:=1000) (a:=1) (n:=256) (m:=256) (l:=4884) (r:=(-6217)) b999424_0_2 b999424_2_4
private theorem b999424_4_5 : rowSum 1000576 999424 1000 513 128=2901 := run_cert (by decide +kernel)
private theorem b999424_5_6 : rowSum 1000576 999424 1000 641 128=(-1152) := run_cert (by decide +kernel)
private theorem b999424_4_6 : rowSum 1000576 999424 1000 513 256=1749 := row_join (v:=1000576) (i:=999424) (s:=1000) (a:=513) (n:=128) (m:=128) (l:=2901) (r:=(-1152)) b999424_4_5 b999424_5_6
private theorem b999424_6_7 : rowSum 1000576 999424 1000 769 128=(-33) := run_cert (by decide +kernel)
private theorem b999424_7_8 : rowSum 1000576 999424 1000 897 104=(-382) := run_cert (by decide +kernel)
private theorem b999424_6_8 : rowSum 1000576 999424 1000 769 232=(-415) := row_join (v:=1000576) (i:=999424) (s:=1000) (a:=769) (n:=128) (m:=104) (l:=(-33)) (r:=(-382)) b999424_6_7 b999424_7_8
private theorem b999424_4_8 : rowSum 1000576 999424 1000 513 488=1334 := row_join (v:=1000576) (i:=999424) (s:=1000) (a:=513) (n:=256) (m:=232) (l:=1749) (r:=(-415)) b999424_4_6 b999424_6_8
private theorem b999424_0_8 : rowSum 1000576 999424 1000 1 1000=1 := row_join (v:=1000576) (i:=999424) (s:=1000) (a:=1) (n:=512) (m:=488) (l:=(-1333)) (r:=1334) b999424_0_4 b999424_4_8
theorem r999424 : ValidRow 999424 := by
  have root : 1000 = (A/999424).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b999424_0_8
end ButheAnchor.Seven.Diag16384Part006
