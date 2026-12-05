module
public import RectOps
namespace ButheNumeric.Rect.RectHead5Part06
private theorem s0_1 : Sum (candidate 5) 196609 192 28681 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 5) 196801 192 31919 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 5) 196609 384 60600 := join (a:=196609) (n:=192) (m:=192) (z:=28681) (w:=31919) s0_1 s1_2
private theorem s2_3 : Sum (candidate 5) 196993 192 35331 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 5) 197185 192 33292 := checked (by decide +kernel)
private theorem s2_4 : Sum (candidate 5) 196993 384 68623 := join (a:=196993) (n:=192) (m:=192) (z:=35331) (w:=33292) s2_3 s3_4
private theorem s0_4 : Sum (candidate 5) 196609 768 129223 := join (a:=196609) (n:=384) (m:=384) (z:=60600) (w:=68623) s0_2 s2_4
private theorem s4_5 : Sum (candidate 5) 197377 192 31744 := checked (by decide +kernel)
private theorem s5_6 : Sum (candidate 5) 197569 192 36121 := checked (by decide +kernel)
private theorem s4_6 : Sum (candidate 5) 197377 384 67865 := join (a:=197377) (n:=192) (m:=192) (z:=31744) (w:=36121) s4_5 s5_6
private theorem s6_7 : Sum (candidate 5) 197761 192 35249 := checked (by decide +kernel)
private theorem s7_8 : Sum (candidate 5) 197953 192 26869 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 5) 198145 192 24916 := checked (by decide +kernel)
private theorem s7_9 : Sum (candidate 5) 197953 384 51785 := join (a:=197953) (n:=192) (m:=192) (z:=26869) (w:=24916) s7_8 s8_9
private theorem s6_9 : Sum (candidate 5) 197761 576 87034 := join (a:=197761) (n:=192) (m:=384) (z:=35249) (w:=51785) s6_7 s7_9
private theorem s4_9 : Sum (candidate 5) 197377 960 154899 := join (a:=197377) (n:=384) (m:=576) (z:=67865) (w:=87034) s4_6 s6_9
private theorem s0_9 : Sum (candidate 5) 196609 1728 284122 := join (a:=196609) (n:=768) (m:=960) (z:=129223) (w:=154899) s0_4 s4_9
private theorem s9_10 : Sum (candidate 5) 198337 192 27359 := checked (by decide +kernel)
private theorem s10_11 : Sum (candidate 5) 198529 192 27482 := checked (by decide +kernel)
private theorem s9_11 : Sum (candidate 5) 198337 384 54841 := join (a:=198337) (n:=192) (m:=192) (z:=27359) (w:=27482) s9_10 s10_11
private theorem s11_12 : Sum (candidate 5) 198721 192 31483 := checked (by decide +kernel)
private theorem s12_13 : Sum (candidate 5) 198913 192 34174 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 5) 199105 192 35772 := checked (by decide +kernel)
private theorem s12_14 : Sum (candidate 5) 198913 384 69946 := join (a:=198913) (n:=192) (m:=192) (z:=34174) (w:=35772) s12_13 s13_14
private theorem s11_14 : Sum (candidate 5) 198721 576 101429 := join (a:=198721) (n:=192) (m:=384) (z:=31483) (w:=69946) s11_12 s12_14
private theorem s9_14 : Sum (candidate 5) 198337 960 156270 := join (a:=198337) (n:=384) (m:=576) (z:=54841) (w:=101429) s9_11 s11_14
private theorem s14_15 : Sum (candidate 5) 199297 192 39442 := checked (by decide +kernel)
private theorem s15_16 : Sum (candidate 5) 199489 192 43510 := checked (by decide +kernel)
private theorem s14_16 : Sum (candidate 5) 199297 384 82952 := join (a:=199297) (n:=192) (m:=192) (z:=39442) (w:=43510) s14_15 s15_16
private theorem s16_17 : Sum (candidate 5) 199681 192 40040 := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 5) 199873 192 41858 := checked (by decide +kernel)
private theorem s18_19 : Sum (candidate 5) 200065 51 11668 := checked (by decide +kernel)
private theorem s17_19 : Sum (candidate 5) 199873 243 53526 := join (a:=199873) (n:=192) (m:=51) (z:=41858) (w:=11668) s17_18 s18_19
private theorem s16_19 : Sum (candidate 5) 199681 435 93566 := join (a:=199681) (n:=192) (m:=243) (z:=40040) (w:=53526) s16_17 s17_19
private theorem s14_19 : Sum (candidate 5) 199297 819 176518 := join (a:=199297) (n:=384) (m:=435) (z:=82952) (w:=93566) s14_16 s16_19
private theorem s9_19 : Sum (candidate 5) 198337 1779 332788 := join (a:=198337) (n:=960) (m:=819) (z:=156270) (w:=176518) s9_14 s14_19
private theorem s0_19 : Sum (candidate 5) 196609 3507 616910 := join (a:=196609) (n:=1728) (m:=1779) (z:=284122) (w:=332788) s0_9 s9_19
public theorem bound : Sum (candidate 5) 196609 3507 616910 := s0_19
end ButheNumeric.Rect.RectHead5Part06
