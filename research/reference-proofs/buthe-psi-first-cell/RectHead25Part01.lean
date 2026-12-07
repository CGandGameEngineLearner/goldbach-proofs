module
public import RectOps
namespace ButheNumeric.Rect.RectHead25Part01
private theorem s0_1 : Sum (candidate 25) 32769 192 (-18407) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 25) 32961 192 (-6153) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 25) 32769 384 (-24560) := join (a:=32769) (n:=192) (m:=192) (z:=(-18407)) (w:=(-6153)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 25) 33153 192 (-20444) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 25) 33345 192 (-29363) := checked (by decide +kernel)
private theorem s2_4 : Sum (candidate 25) 33153 384 (-49807) := join (a:=33153) (n:=192) (m:=192) (z:=(-20444)) (w:=(-29363)) s2_3 s3_4
private theorem s0_4 : Sum (candidate 25) 32769 768 (-74367) := join (a:=32769) (n:=384) (m:=384) (z:=(-24560)) (w:=(-49807)) s0_2 s2_4
private theorem s4_5 : Sum (candidate 25) 33537 192 (-29913) := checked (by decide +kernel)
private theorem s5_6 : Sum (candidate 25) 33729 192 (-22374) := checked (by decide +kernel)
private theorem s4_6 : Sum (candidate 25) 33537 384 (-52287) := join (a:=33537) (n:=192) (m:=192) (z:=(-29913)) (w:=(-22374)) s4_5 s5_6
private theorem s6_7 : Sum (candidate 25) 33921 192 625 := checked (by decide +kernel)
private theorem s7_8 : Sum (candidate 25) 34113 192 (-10153) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 25) 34305 192 (-3047) := checked (by decide +kernel)
private theorem s7_9 : Sum (candidate 25) 34113 384 (-13200) := join (a:=34113) (n:=192) (m:=192) (z:=(-10153)) (w:=(-3047)) s7_8 s8_9
private theorem s6_9 : Sum (candidate 25) 33921 576 (-12575) := join (a:=33921) (n:=192) (m:=384) (z:=625) (w:=(-13200)) s6_7 s7_9
private theorem s4_9 : Sum (candidate 25) 33537 960 (-64862) := join (a:=33537) (n:=384) (m:=576) (z:=(-52287)) (w:=(-12575)) s4_6 s6_9
private theorem s0_9 : Sum (candidate 25) 32769 1728 (-139229) := join (a:=32769) (n:=768) (m:=960) (z:=(-74367)) (w:=(-64862)) s0_4 s4_9
private theorem s9_10 : Sum (candidate 25) 34497 192 13489 := checked (by decide +kernel)
private theorem s10_11 : Sum (candidate 25) 34689 192 10578 := checked (by decide +kernel)
private theorem s9_11 : Sum (candidate 25) 34497 384 24067 := join (a:=34497) (n:=192) (m:=192) (z:=13489) (w:=10578) s9_10 s10_11
private theorem s11_12 : Sum (candidate 25) 34881 192 2449 := checked (by decide +kernel)
private theorem s12_13 : Sum (candidate 25) 35073 192 (-7020) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 25) 35265 192 7148 := checked (by decide +kernel)
private theorem s12_14 : Sum (candidate 25) 35073 384 128 := join (a:=35073) (n:=192) (m:=192) (z:=(-7020)) (w:=7148) s12_13 s13_14
private theorem s11_14 : Sum (candidate 25) 34881 576 2577 := join (a:=34881) (n:=192) (m:=384) (z:=2449) (w:=128) s11_12 s12_14
private theorem s9_14 : Sum (candidate 25) 34497 960 26644 := join (a:=34497) (n:=384) (m:=576) (z:=24067) (w:=2577) s9_11 s11_14
private theorem s14_15 : Sum (candidate 25) 35457 192 9997 := checked (by decide +kernel)
private theorem s15_16 : Sum (candidate 25) 35649 192 2732 := checked (by decide +kernel)
private theorem s14_16 : Sum (candidate 25) 35457 384 12729 := join (a:=35457) (n:=192) (m:=192) (z:=9997) (w:=2732) s14_15 s15_16
private theorem s16_17 : Sum (candidate 25) 35841 192 5237 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 25) 36033 192 26217 := checked (by decide +kernel)
private theorem s18_19 : Sum (candidate 25) 36225 192 38799 := checked (by decide +kernel)
private theorem s17_19 : Sum (candidate 25) 36033 384 65016 := join (a:=36033) (n:=192) (m:=192) (z:=26217) (w:=38799) s17_18 s18_19
private theorem s16_19 : Sum (candidate 25) 35841 576 70253 := join (a:=35841) (n:=192) (m:=384) (z:=5237) (w:=65016) s16_17 s17_19
private theorem s14_19 : Sum (candidate 25) 35457 960 82982 := join (a:=35457) (n:=384) (m:=576) (z:=12729) (w:=70253) s14_16 s16_19
private theorem s9_19 : Sum (candidate 25) 34497 1920 109626 := join (a:=34497) (n:=960) (m:=960) (z:=26644) (w:=82982) s9_14 s14_19
private theorem s0_19 : Sum (candidate 25) 32769 3648 (-29603) := join (a:=32769) (n:=1728) (m:=1920) (z:=(-139229)) (w:=109626) s0_9 s9_19
private theorem s19_20 : Sum (candidate 25) 36417 192 31171 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 25) 36609 192 51393 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 25) 36417 384 82564 := join (a:=36417) (n:=192) (m:=192) (z:=31171) (w:=51393) s19_20 s20_21
private theorem s21_22 : Sum (candidate 25) 36801 192 50094 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 25) 36993 192 62599 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 25) 36801 384 112693 := join (a:=36801) (n:=192) (m:=192) (z:=50094) (w:=62599) s21_22 s22_23
private theorem s19_23 : Sum (candidate 25) 36417 768 195257 := join (a:=36417) (n:=384) (m:=384) (z:=82564) (w:=112693) s19_21 s21_23
private theorem s23_24 : Sum (candidate 25) 37185 192 66710 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 25) 37377 192 75906 := checked (by decide +kernel)
private theorem s23_25 : Sum (candidate 25) 37185 384 142616 := join (a:=37185) (n:=192) (m:=192) (z:=66710) (w:=75906) s23_24 s24_25
private theorem s25_26 : Sum (candidate 25) 37569 192 71284 := checked (by decide +kernel)
private theorem s26_27 : Sum (candidate 25) 37761 192 68754 := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 25) 37953 192 60086 := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 25) 37761 384 128840 := join (a:=37761) (n:=192) (m:=192) (z:=68754) (w:=60086) s26_27 s27_28
private theorem s25_28 : Sum (candidate 25) 37569 576 200124 := join (a:=37569) (n:=192) (m:=384) (z:=71284) (w:=128840) s25_26 s26_28
private theorem s23_28 : Sum (candidate 25) 37185 960 342740 := join (a:=37185) (n:=384) (m:=576) (z:=142616) (w:=200124) s23_25 s25_28
private theorem s19_28 : Sum (candidate 25) 36417 1728 537997 := join (a:=36417) (n:=768) (m:=960) (z:=195257) (w:=342740) s19_23 s23_28
private theorem s28_29 : Sum (candidate 25) 38145 192 50049 := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 25) 38337 192 45079 := checked (by decide +kernel)
private theorem s28_30 : Sum (candidate 25) 38145 384 95128 := join (a:=38145) (n:=192) (m:=192) (z:=50049) (w:=45079) s28_29 s29_30
private theorem s30_31 : Sum (candidate 25) 38529 192 32103 := checked (by decide +kernel)
private theorem s31_32 : Sum (candidate 25) 38721 192 14820 := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 25) 38913 192 12922 := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 25) 38721 384 27742 := join (a:=38721) (n:=192) (m:=192) (z:=14820) (w:=12922) s31_32 s32_33
private theorem s30_33 : Sum (candidate 25) 38529 576 59845 := join (a:=38529) (n:=192) (m:=384) (z:=32103) (w:=27742) s30_31 s31_33
private theorem s28_33 : Sum (candidate 25) 38145 960 154973 := join (a:=38145) (n:=384) (m:=576) (z:=95128) (w:=59845) s28_30 s30_33
private theorem s33_34 : Sum (candidate 25) 39105 192 18216 := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 25) 39297 192 31545 := checked (by decide +kernel)
private theorem s33_35 : Sum (candidate 25) 39105 384 49761 := join (a:=39105) (n:=192) (m:=192) (z:=18216) (w:=31545) s33_34 s34_35
private theorem s35_36 : Sum (candidate 25) 39489 192 30576 := checked (by decide +kernel)
private theorem s36_37 : Sum (candidate 25) 39681 192 32058 := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 25) 39873 151 32734 := checked (by decide +kernel)
private theorem s36_38 : Sum (candidate 25) 39681 343 64792 := join (a:=39681) (n:=192) (m:=151) (z:=32058) (w:=32734) s36_37 s37_38
private theorem s35_38 : Sum (candidate 25) 39489 535 95368 := join (a:=39489) (n:=192) (m:=343) (z:=30576) (w:=64792) s35_36 s36_38
private theorem s33_38 : Sum (candidate 25) 39105 919 145129 := join (a:=39105) (n:=384) (m:=535) (z:=49761) (w:=95368) s33_35 s35_38
private theorem s28_38 : Sum (candidate 25) 38145 1879 300102 := join (a:=38145) (n:=960) (m:=919) (z:=154973) (w:=145129) s28_33 s33_38
private theorem s19_38 : Sum (candidate 25) 36417 3607 838099 := join (a:=36417) (n:=1728) (m:=1879) (z:=537997) (w:=300102) s19_28 s28_38
private theorem s0_38 : Sum (candidate 25) 32769 7255 808496 := join (a:=32769) (n:=3648) (m:=3607) (z:=(-29603)) (w:=838099) s0_19 s19_38
public theorem bound : Sum (candidate 25) 32769 7255 808496 := s0_38
end ButheNumeric.Rect.RectHead25Part01
