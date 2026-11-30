module
public import RectOps
namespace ButheNumeric.Rect.RectHead27Part01
private theorem s0_1 : Sum (candidate 27) 32769 192 11024 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 27) 32961 192 5490 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 27) 32769 384 16514 := join (a:=32769) (n:=192) (m:=192) (z:=11024) (w:=5490) s0_1 s1_2
private theorem s2_3 : Sum (candidate 27) 33153 192 2235 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 27) 33345 192 25468 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 27) 33537 192 38612 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 27) 33345 384 64080 := join (a:=33345) (n:=192) (m:=192) (z:=25468) (w:=38612) s3_4 s4_5
private theorem s2_5 : Sum (candidate 27) 33153 576 66315 := join (a:=33153) (n:=192) (m:=384) (z:=2235) (w:=64080) s2_3 s3_5
private theorem s0_5 : Sum (candidate 27) 32769 960 82829 := join (a:=32769) (n:=384) (m:=576) (z:=16514) (w:=66315) s0_2 s2_5
private theorem s5_6 : Sum (candidate 27) 33729 192 32146 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 27) 33921 192 52764 := checked (by decide +kernel)
private theorem s7_8 : Sum (candidate 27) 34113 192 51083 := checked (by decide +kernel)
private theorem s6_8 : Sum (candidate 27) 33921 384 103847 := join (a:=33921) (n:=192) (m:=192) (z:=52764) (w:=51083) s6_7 s7_8
private theorem s5_8 : Sum (candidate 27) 33729 576 135993 := join (a:=33729) (n:=192) (m:=384) (z:=32146) (w:=103847) s5_6 s6_8
private theorem s8_9 : Sum (candidate 27) 34305 192 67024 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 27) 34497 192 68187 := checked (by decide +kernel)
private theorem s10_11 : Sum (candidate 27) 34689 192 76618 := checked (by decide +kernel)
private theorem s9_11 : Sum (candidate 27) 34497 384 144805 := join (a:=34497) (n:=192) (m:=192) (z:=68187) (w:=76618) s9_10 s10_11
private theorem s8_11 : Sum (candidate 27) 34305 576 211829 := join (a:=34305) (n:=192) (m:=384) (z:=67024) (w:=144805) s8_9 s9_11
private theorem s5_11 : Sum (candidate 27) 33729 1152 347822 := join (a:=33729) (n:=576) (m:=576) (z:=135993) (w:=211829) s5_8 s8_11
private theorem s0_11 : Sum (candidate 27) 32769 2112 430651 := join (a:=32769) (n:=960) (m:=1152) (z:=82829) (w:=347822) s0_5 s5_11
private theorem s11_12 : Sum (candidate 27) 34881 192 67356 := checked (by decide +kernel)
private theorem s12_13 : Sum (candidate 27) 35073 192 66611 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 27) 35265 192 50656 := checked (by decide +kernel)
private theorem s12_14 : Sum (candidate 27) 35073 384 117267 := join (a:=35073) (n:=192) (m:=192) (z:=66611) (w:=50656) s12_13 s13_14
private theorem s11_14 : Sum (candidate 27) 34881 576 184623 := join (a:=34881) (n:=192) (m:=384) (z:=67356) (w:=117267) s11_12 s12_14
private theorem s14_15 : Sum (candidate 27) 35457 192 46388 := checked (by decide +kernel)
private theorem s15_16 : Sum (candidate 27) 35649 192 33609 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 27) 35841 192 15690 := checked (by decide +kernel)
private theorem s15_17 : Sum (candidate 27) 35649 384 49299 := join (a:=35649) (n:=192) (m:=192) (z:=33609) (w:=15690) s15_16 s16_17
private theorem s14_17 : Sum (candidate 27) 35457 576 95687 := join (a:=35457) (n:=192) (m:=384) (z:=46388) (w:=49299) s14_15 s15_17
private theorem s11_17 : Sum (candidate 27) 34881 1152 280310 := join (a:=34881) (n:=576) (m:=576) (z:=184623) (w:=95687) s11_14 s14_17
private theorem s17_18 : Sum (candidate 27) 36033 192 12888 := checked (by decide +kernel)
private theorem s18_19 : Sum (candidate 27) 36225 192 20051 := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 27) 36417 192 32732 := checked (by decide +kernel)
private theorem s18_20 : Sum (candidate 27) 36225 384 52783 := join (a:=36225) (n:=192) (m:=192) (z:=20051) (w:=32732) s18_19 s19_20
private theorem s17_20 : Sum (candidate 27) 36033 576 65671 := join (a:=36033) (n:=192) (m:=384) (z:=12888) (w:=52783) s17_18 s18_20
private theorem s20_21 : Sum (candidate 27) 36609 192 29017 := checked (by decide +kernel)
private theorem s21_22 : Sum (candidate 27) 36801 192 37207 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 27) 36993 66 14208 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 27) 36801 258 51415 := join (a:=36801) (n:=192) (m:=66) (z:=37207) (w:=14208) s21_22 s22_23
private theorem s20_23 : Sum (candidate 27) 36609 450 80432 := join (a:=36609) (n:=192) (m:=258) (z:=29017) (w:=51415) s20_21 s21_23
private theorem s17_23 : Sum (candidate 27) 36033 1026 146103 := join (a:=36033) (n:=576) (m:=450) (z:=65671) (w:=80432) s17_20 s20_23
private theorem s11_23 : Sum (candidate 27) 34881 2178 426413 := join (a:=34881) (n:=1152) (m:=1026) (z:=280310) (w:=146103) s11_17 s17_23
private theorem s0_23 : Sum (candidate 27) 32769 4290 857064 := join (a:=32769) (n:=2112) (m:=2178) (z:=430651) (w:=426413) s0_11 s11_23
public theorem bound : Sum (candidate 27) 32769 4290 857064 := s0_23
end ButheNumeric.Rect.RectHead27Part01
