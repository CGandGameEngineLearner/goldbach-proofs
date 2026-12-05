module
public import RectOps
namespace ButheNumeric.Rect.RectHead29Part01
private theorem s0_1 : Sum (candidate 29) 32769 192 54896 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 29) 32961 192 46809 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 29) 32769 384 101705 := join (a:=32769) (n:=192) (m:=192) (z:=54896) (w:=46809) s0_1 s1_2
private theorem s2_3 : Sum (candidate 29) 33153 192 36985 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 29) 33345 192 16811 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 29) 33537 192 13274 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 29) 33345 384 30085 := join (a:=33345) (n:=192) (m:=192) (z:=16811) (w:=13274) s3_4 s4_5
private theorem s2_5 : Sum (candidate 29) 33153 576 67070 := join (a:=33153) (n:=192) (m:=384) (z:=36985) (w:=30085) s2_3 s3_5
private theorem s0_5 : Sum (candidate 29) 32769 960 168775 := join (a:=32769) (n:=384) (m:=576) (z:=101705) (w:=67070) s0_2 s2_5
private theorem s5_6 : Sum (candidate 29) 33729 192 20907 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 29) 33921 192 33447 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 29) 33729 384 54354 := join (a:=33729) (n:=192) (m:=192) (z:=20907) (w:=33447) s5_6 s6_7
private theorem s7_8 : Sum (candidate 29) 34113 192 28610 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 29) 34305 192 39511 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 29) 34497 6 1370 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 29) 34305 198 40881 := join (a:=34305) (n:=192) (m:=6) (z:=39511) (w:=1370) s8_9 s9_10
private theorem s7_10 : Sum (candidate 29) 34113 390 69491 := join (a:=34113) (n:=192) (m:=198) (z:=28610) (w:=40881) s7_8 s8_10
private theorem s5_10 : Sum (candidate 29) 33729 774 123845 := join (a:=33729) (n:=384) (m:=390) (z:=54354) (w:=69491) s5_7 s7_10
private theorem s0_10 : Sum (candidate 29) 32769 1734 292620 := join (a:=32769) (n:=960) (m:=774) (z:=168775) (w:=123845) s0_5 s5_10
public theorem bound : Sum (candidate 29) 32769 1734 292620 := s0_10
end ButheNumeric.Rect.RectHead29Part01
