module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup031
private theorem s11959x0_1 : Sum (candidate 11959) 1 192 (-441) := checked (by decide +kernel)
private theorem s11959x1_2 : Sum (candidate 11959) 193 187 (-1625) := checked (by decide +kernel)
private theorem s11959x0_2 : Sum (candidate 11959) 1 379 (-2066) := join (a:=1) (n:=192) (m:=187) (z:=(-441)) (w:=(-1625)) s11959x0_1 s11959x1_2
private theorem p11959x0_1 : Sum (page 11959) 0 32 76992 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11959x1_2 : Sum (page 11959) 32 32 (-61940) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11959x2_3 : Sum (page 11959) 64 32 (-79297) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11959x1_3 : Sum (page 11959) 32 64 (-141237) := join (a:=32) (n:=32) (m:=32) (z:=(-61940)) (w:=(-79297)) p11959x1_2 p11959x2_3
private theorem p11959x0_3 : Sum (page 11959) 0 96 (-64245) := join (a:=0) (n:=32) (m:=64) (z:=76992) (w:=(-141237)) p11959x0_1 p11959x1_3
private theorem p11959x3_4 : Sum (page 11959) 96 32 56205 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11959x4_5 : Sum (page 11959) 128 32 8376 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11959x3_5 : Sum (page 11959) 96 64 64581 := join (a:=96) (n:=32) (m:=32) (z:=56205) (w:=8376) p11959x3_4 p11959x4_5
private theorem p11959x5_6 : Sum (page 11959) 160 32 2770 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11959x6_7 : Sum (page 11959) 192 23 (-7861) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11959x5_7 : Sum (page 11959) 160 55 (-5091) := join (a:=160) (n:=32) (m:=23) (z:=2770) (w:=(-7861)) p11959x5_6 p11959x6_7
private theorem p11959x3_7 : Sum (page 11959) 96 119 59490 := join (a:=96) (n:=64) (m:=55) (z:=64581) (w:=(-5091)) p11959x3_5 p11959x5_7
private theorem p11959x0_7 : Sum (page 11959) 0 215 (-4755) := join (a:=0) (n:=96) (m:=119) (z:=(-64245)) (w:=59490) p11959x0_3 p11959x3_7
private theorem r11959 : Mixed 11959 11960 := rect_one (certify (K:=379) (blocks:=215) (s:=(-2066)) (t:=(-4755)) (by decide +kernel) s11959x0_2 p11959x0_7 (by decide +kernel))
private theorem g11959 : Mixed 11960 11969 := from_sparse (skip_interval (n:=9) (w:=0x40018080a04038083608) (by decide +kernel))
private theorem s11969x0_1 : Sum (candidate 11969) 1 192 (-320) := checked (by decide +kernel)
private theorem s11969x1_2 : Sum (candidate 11969) 193 187 (-1615) := checked (by decide +kernel)
private theorem s11969x0_2 : Sum (candidate 11969) 1 379 (-1935) := join (a:=1) (n:=192) (m:=187) (z:=(-320)) (w:=(-1615)) s11969x0_1 s11969x1_2
private theorem p11969x0_1 : Sum (page 11969) 0 32 76928 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11969x1_2 : Sum (page 11969) 32 32 (-61993) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11969x2_3 : Sum (page 11969) 64 32 (-79204) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11969x1_3 : Sum (page 11969) 32 64 (-141197) := join (a:=32) (n:=32) (m:=32) (z:=(-61993)) (w:=(-79204)) p11969x1_2 p11969x2_3
private theorem p11969x0_3 : Sum (page 11969) 0 96 (-64269) := join (a:=0) (n:=32) (m:=64) (z:=76928) (w:=(-141197)) p11969x0_1 p11969x1_3
private theorem p11969x3_4 : Sum (page 11969) 96 32 56191 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11969x4_5 : Sum (page 11969) 128 32 8337 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11969x3_5 : Sum (page 11969) 96 64 64528 := join (a:=96) (n:=32) (m:=32) (z:=56191) (w:=8337) p11969x3_4 p11969x4_5
private theorem p11969x5_6 : Sum (page 11969) 160 32 2666 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11969x6_7 : Sum (page 11969) 192 23 (-7811) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11969x5_7 : Sum (page 11969) 160 55 (-5145) := join (a:=160) (n:=32) (m:=23) (z:=2666) (w:=(-7811)) p11969x5_6 p11969x6_7
private theorem p11969x3_7 : Sum (page 11969) 96 119 59383 := join (a:=96) (n:=64) (m:=55) (z:=64528) (w:=(-5145)) p11969x3_5 p11969x5_7
private theorem p11969x0_7 : Sum (page 11969) 0 215 (-4886) := join (a:=0) (n:=96) (m:=119) (z:=(-64269)) (w:=59383) p11969x0_3 p11969x3_7
private theorem r11969 : Mixed 11969 11970 := rect_one (certify (K:=379) (blocks:=215) (s:=(-1935)) (t:=(-4886)) (by decide +kernel) s11969x0_2 p11969x0_7 (by decide +kernel))
private theorem g11969 : Mixed 11970 11971 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s11971x0_1 : Sum (candidate 11971) 1 192 (-383) := checked (by decide +kernel)
private theorem s11971x1_2 : Sum (candidate 11971) 193 187 (-1571) := checked (by decide +kernel)
private theorem s11971x0_2 : Sum (candidate 11971) 1 379 (-1954) := join (a:=1) (n:=192) (m:=187) (z:=(-383)) (w:=(-1571)) s11971x0_1 s11971x1_2
private theorem p11971x0_1 : Sum (page 11971) 0 32 76942 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11971x1_2 : Sum (page 11971) 32 32 (-62000) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11971x2_3 : Sum (page 11971) 64 32 (-79215) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11971x1_3 : Sum (page 11971) 32 64 (-141215) := join (a:=32) (n:=32) (m:=32) (z:=(-62000)) (w:=(-79215)) p11971x1_2 p11971x2_3
private theorem p11971x0_3 : Sum (page 11971) 0 96 (-64273) := join (a:=0) (n:=32) (m:=64) (z:=76942) (w:=(-141215)) p11971x0_1 p11971x1_3
private theorem p11971x3_4 : Sum (page 11971) 96 32 56209 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11971x4_5 : Sum (page 11971) 128 32 8333 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11971x3_5 : Sum (page 11971) 96 64 64542 := join (a:=96) (n:=32) (m:=32) (z:=56209) (w:=8333) p11971x3_4 p11971x4_5
private theorem p11971x5_6 : Sum (page 11971) 160 32 2680 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11971x6_7 : Sum (page 11971) 192 23 (-7816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11971x5_7 : Sum (page 11971) 160 55 (-5136) := join (a:=160) (n:=32) (m:=23) (z:=2680) (w:=(-7816)) p11971x5_6 p11971x6_7
private theorem p11971x3_7 : Sum (page 11971) 96 119 59406 := join (a:=96) (n:=64) (m:=55) (z:=64542) (w:=(-5136)) p11971x3_5 p11971x5_7
private theorem p11971x0_7 : Sum (page 11971) 0 215 (-4867) := join (a:=0) (n:=96) (m:=119) (z:=(-64273)) (w:=59406) p11971x0_3 p11971x3_7
private theorem r11971 : Mixed 11971 11972 := rect_one (certify (K:=379) (blocks:=215) (s:=(-1954)) (t:=(-4867)) (by decide +kernel) s11971x0_2 p11971x0_7 (by decide +kernel))
private theorem g11971 : Mixed 11972 11981 := from_sparse (skip_interval (n:=9) (w:=0x4048080e080c8080604) (by decide +kernel))
private theorem s11981x0_1 : Sum (candidate 11981) 1 192 (-498) := checked (by decide +kernel)
private theorem s11981x1_2 : Sum (candidate 11981) 193 187 (-1386) := checked (by decide +kernel)
private theorem s11981x0_2 : Sum (candidate 11981) 1 379 (-1884) := join (a:=1) (n:=192) (m:=187) (z:=(-498)) (w:=(-1386)) s11981x0_1 s11981x1_2
private theorem p11981x0_1 : Sum (page 11981) 0 32 76882 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11981x1_2 : Sum (page 11981) 32 32 (-61989) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11981x2_3 : Sum (page 11981) 64 32 (-79118) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11981x1_3 : Sum (page 11981) 32 64 (-141107) := join (a:=32) (n:=32) (m:=32) (z:=(-61989)) (w:=(-79118)) p11981x1_2 p11981x2_3
private theorem p11981x0_3 : Sum (page 11981) 0 96 (-64225) := join (a:=0) (n:=32) (m:=64) (z:=76882) (w:=(-141107)) p11981x0_1 p11981x1_3
private theorem p11981x3_4 : Sum (page 11981) 96 32 56079 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11981x4_5 : Sum (page 11981) 128 32 8327 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11981x3_5 : Sum (page 11981) 96 64 64406 := join (a:=96) (n:=32) (m:=32) (z:=56079) (w:=8327) p11981x3_4 p11981x4_5
private theorem p11981x5_6 : Sum (page 11981) 160 32 2715 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11981x6_7 : Sum (page 11981) 192 23 (-7833) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11981x5_7 : Sum (page 11981) 160 55 (-5118) := join (a:=160) (n:=32) (m:=23) (z:=2715) (w:=(-7833)) p11981x5_6 p11981x6_7
private theorem p11981x3_7 : Sum (page 11981) 96 119 59288 := join (a:=96) (n:=64) (m:=55) (z:=64406) (w:=(-5118)) p11981x3_5 p11981x5_7
private theorem p11981x0_7 : Sum (page 11981) 0 215 (-4937) := join (a:=0) (n:=96) (m:=119) (z:=(-64225)) (w:=59288) p11981x0_3 p11981x3_7
private theorem r11981 : Mixed 11981 11982 := rect_one (certify (K:=379) (blocks:=215) (s:=(-1884)) (t:=(-4937)) (by decide +kernel) s11981x0_2 p11981x0_7 (by decide +kernel))
private theorem g11981 : Mixed 11982 11987 := from_sparse (skip_interval (n:=5) (w:=0x2018402e02) (by decide +kernel))
private theorem s11987x0_1 : Sum (candidate 11987) 1 192 (-694) := checked (by decide +kernel)
private theorem s11987x1_2 : Sum (candidate 11987) 193 186 (-1345) := checked (by decide +kernel)
private theorem s11987x0_2 : Sum (candidate 11987) 1 378 (-2039) := join (a:=1) (n:=192) (m:=186) (z:=(-694)) (w:=(-1345)) s11987x0_1 s11987x1_2
private theorem p11987x0_1 : Sum (page 11987) 0 32 76879 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11987x1_2 : Sum (page 11987) 32 32 (-61934) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11987x2_3 : Sum (page 11987) 64 32 (-79123) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11987x1_3 : Sum (page 11987) 32 64 (-141057) := join (a:=32) (n:=32) (m:=32) (z:=(-61934)) (w:=(-79123)) p11987x1_2 p11987x2_3
private theorem p11987x0_3 : Sum (page 11987) 0 96 (-64178) := join (a:=0) (n:=32) (m:=64) (z:=76879) (w:=(-141057)) p11987x0_1 p11987x1_3
private theorem p11987x3_4 : Sum (page 11987) 96 32 56103 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11987x4_5 : Sum (page 11987) 128 32 8327 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11987x3_5 : Sum (page 11987) 96 64 64430 := join (a:=96) (n:=32) (m:=32) (z:=56103) (w:=8327) p11987x3_4 p11987x4_5
private theorem p11987x5_6 : Sum (page 11987) 160 32 2792 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11987x6_7 : Sum (page 11987) 192 23 (-7808) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11987x5_7 : Sum (page 11987) 160 55 (-5016) := join (a:=160) (n:=32) (m:=23) (z:=2792) (w:=(-7808)) p11987x5_6 p11987x6_7
private theorem p11987x3_7 : Sum (page 11987) 96 119 59414 := join (a:=96) (n:=64) (m:=55) (z:=64430) (w:=(-5016)) p11987x3_5 p11987x5_7
private theorem p11987x0_7 : Sum (page 11987) 0 215 (-4764) := join (a:=0) (n:=96) (m:=119) (z:=(-64178)) (w:=59414) p11987x0_3 p11987x3_7
private theorem r11987 : Mixed 11987 11988 := rect_one (certify (K:=378) (blocks:=215) (s:=(-2039)) (t:=(-4764)) (by decide +kernel) s11987x0_2 p11987x0_7 (by decide +kernel))
private theorem g11987 : Mixed 11988 12007 := from_sparse (skip_interval (n:=19) (w:=0x80a04018081620238081204028088608018082604) (by decide +kernel))
private theorem s12007x0_1 : Sum (candidate 12007) 1 192 (-338) := checked (by decide +kernel)
private theorem s12007x1_2 : Sum (candidate 12007) 193 188 (-1673) := checked (by decide +kernel)
private theorem s12007x0_2 : Sum (candidate 12007) 1 380 (-2011) := join (a:=1) (n:=192) (m:=188) (z:=(-338)) (w:=(-1673)) s12007x0_1 s12007x1_2
private theorem p12007x0_1 : Sum (page 12007) 0 32 76642 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12007x1_2 : Sum (page 12007) 32 32 (-61827) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12007x2_3 : Sum (page 12007) 64 32 (-78900) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12007x1_3 : Sum (page 12007) 32 64 (-140727) := join (a:=32) (n:=32) (m:=32) (z:=(-61827)) (w:=(-78900)) p12007x1_2 p12007x2_3
private theorem p12007x0_3 : Sum (page 12007) 0 96 (-64085) := join (a:=0) (n:=32) (m:=64) (z:=76642) (w:=(-140727)) p12007x0_1 p12007x1_3
private theorem p12007x3_4 : Sum (page 12007) 96 32 56068 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12007x4_5 : Sum (page 12007) 128 32 8314 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12007x3_5 : Sum (page 12007) 96 64 64382 := join (a:=96) (n:=32) (m:=32) (z:=56068) (w:=8314) p12007x3_4 p12007x4_5
private theorem p12007x5_6 : Sum (page 12007) 160 32 2686 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12007x6_7 : Sum (page 12007) 192 22 (-2111) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12007x5_7 : Sum (page 12007) 160 54 575 := join (a:=160) (n:=32) (m:=22) (z:=2686) (w:=(-2111)) p12007x5_6 p12007x6_7
private theorem p12007x3_7 : Sum (page 12007) 96 118 64957 := join (a:=96) (n:=64) (m:=54) (z:=64382) (w:=575) p12007x3_5 p12007x5_7
private theorem p12007x0_7 : Sum (page 12007) 0 214 872 := join (a:=0) (n:=96) (m:=118) (z:=(-64085)) (w:=64957) p12007x0_3 p12007x3_7
private theorem r12007 : Mixed 12007 12008 := rect_one (certify (K:=380) (blocks:=214) (s:=(-2011)) (t:=872) (by decide +kernel) s12007x0_2 p12007x0_7 (by decide +kernel))
private theorem g12007 : Mixed 12008 12011 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s12011x0_1 : Sum (candidate 12011) 1 192 (-376) := checked (by decide +kernel)
private theorem s12011x1_2 : Sum (candidate 12011) 193 187 (-1497) := checked (by decide +kernel)
private theorem s12011x0_2 : Sum (candidate 12011) 1 379 (-1873) := join (a:=1) (n:=192) (m:=187) (z:=(-376)) (w:=(-1497)) s12011x0_1 s12011x1_2
private theorem p12011x0_1 : Sum (page 12011) 0 32 76680 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12011x1_2 : Sum (page 12011) 32 32 (-61755) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12011x2_3 : Sum (page 12011) 64 32 (-79004) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12011x1_3 : Sum (page 12011) 32 64 (-140759) := join (a:=32) (n:=32) (m:=32) (z:=(-61755)) (w:=(-79004)) p12011x1_2 p12011x2_3
private theorem p12011x0_3 : Sum (page 12011) 0 96 (-64079) := join (a:=0) (n:=32) (m:=64) (z:=76680) (w:=(-140759)) p12011x0_1 p12011x1_3
private theorem p12011x3_4 : Sum (page 12011) 96 32 55935 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12011x4_5 : Sum (page 12011) 128 32 8249 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12011x3_5 : Sum (page 12011) 96 64 64184 := join (a:=96) (n:=32) (m:=32) (z:=55935) (w:=8249) p12011x3_4 p12011x4_5
private theorem p12011x5_6 : Sum (page 12011) 160 32 2770 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12011x6_7 : Sum (page 12011) 192 22 (-2138) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12011x5_7 : Sum (page 12011) 160 54 632 := join (a:=160) (n:=32) (m:=22) (z:=2770) (w:=(-2138)) p12011x5_6 p12011x6_7
private theorem p12011x3_7 : Sum (page 12011) 96 118 64816 := join (a:=96) (n:=64) (m:=54) (z:=64184) (w:=632) p12011x3_5 p12011x5_7
private theorem p12011x0_7 : Sum (page 12011) 0 214 737 := join (a:=0) (n:=96) (m:=118) (z:=(-64079)) (w:=64816) p12011x0_3 p12011x3_7
private theorem r12011 : Mixed 12011 12012 := rect_one (certify (K:=379) (blocks:=214) (s:=(-1873)) (t:=737) (by decide +kernel) s12011x0_2 p12011x0_7 (by decide +kernel))
private theorem g12011 : Mixed 12012 12037 := from_sparse (skip_interval (n:=25) (w:=0x402808122f1a8082e04018083208058080604038087a100d8085204) (by decide +kernel))
private theorem s12037x0_1 : Sum (candidate 12037) 1 192 (-453) := checked (by decide +kernel)
private theorem s12037x1_2 : Sum (candidate 12037) 193 187 (-1624) := checked (by decide +kernel)
private theorem s12037x0_2 : Sum (candidate 12037) 1 379 (-2077) := join (a:=1) (n:=192) (m:=187) (z:=(-453)) (w:=(-1624)) s12037x0_1 s12037x1_2
private theorem p12037x0_1 : Sum (page 12037) 0 32 76535 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12037x1_2 : Sum (page 12037) 32 32 (-61704) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12037x2_3 : Sum (page 12037) 64 32 (-78736) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12037x1_3 : Sum (page 12037) 32 64 (-140440) := join (a:=32) (n:=32) (m:=32) (z:=(-61704)) (w:=(-78736)) p12037x1_2 p12037x2_3
private theorem p12037x0_3 : Sum (page 12037) 0 96 (-63905) := join (a:=0) (n:=32) (m:=64) (z:=76535) (w:=(-140440)) p12037x0_1 p12037x1_3
private theorem p12037x3_4 : Sum (page 12037) 96 32 55967 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12037x4_5 : Sum (page 12037) 128 32 8243 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12037x3_5 : Sum (page 12037) 96 64 64210 := join (a:=96) (n:=32) (m:=32) (z:=55967) (w:=8243) p12037x3_4 p12037x4_5
private theorem p12037x5_6 : Sum (page 12037) 160 32 2762 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12037x6_7 : Sum (page 12037) 192 22 (-2126) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12037x5_7 : Sum (page 12037) 160 54 636 := join (a:=160) (n:=32) (m:=22) (z:=2762) (w:=(-2126)) p12037x5_6 p12037x6_7
private theorem p12037x3_7 : Sum (page 12037) 96 118 64846 := join (a:=96) (n:=64) (m:=54) (z:=64210) (w:=636) p12037x3_5 p12037x5_7
private theorem p12037x0_7 : Sum (page 12037) 0 214 941 := join (a:=0) (n:=96) (m:=118) (z:=(-63905)) (w:=64846) p12037x0_3 p12037x3_7
private theorem r12037 : Mixed 12037 12038 := rect_one (certify (K:=379) (blocks:=214) (s:=(-2077)) (t:=941) (by decide +kernel) s12037x0_2 p12037x0_7 (by decide +kernel))
private theorem g12037 : Mixed 12038 12041 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s12041x0_1 : Sum (candidate 12041) 1 192 (-573) := checked (by decide +kernel)
private theorem s12041x1_2 : Sum (candidate 12041) 193 186 (-1540) := checked (by decide +kernel)
private theorem s12041x0_2 : Sum (candidate 12041) 1 378 (-2113) := join (a:=1) (n:=192) (m:=186) (z:=(-573)) (w:=(-1540)) s12041x0_1 s12041x1_2
private theorem p12041x0_1 : Sum (page 12041) 0 32 76505 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12041x1_2 : Sum (page 12041) 32 32 (-61677) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12041x2_3 : Sum (page 12041) 64 32 (-78726) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12041x1_3 : Sum (page 12041) 32 64 (-140403) := join (a:=32) (n:=32) (m:=32) (z:=(-61677)) (w:=(-78726)) p12041x1_2 p12041x2_3
private theorem p12041x0_3 : Sum (page 12041) 0 96 (-63898) := join (a:=0) (n:=32) (m:=64) (z:=76505) (w:=(-140403)) p12041x0_1 p12041x1_3
private theorem p12041x3_4 : Sum (page 12041) 96 32 55966 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12041x4_5 : Sum (page 12041) 128 32 8330 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12041x3_5 : Sum (page 12041) 96 64 64296 := join (a:=96) (n:=32) (m:=32) (z:=55966) (w:=8330) p12041x3_4 p12041x4_5
private theorem p12041x5_6 : Sum (page 12041) 160 32 2718 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12041x6_7 : Sum (page 12041) 192 22 (-2136) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12041x5_7 : Sum (page 12041) 160 54 582 := join (a:=160) (n:=32) (m:=22) (z:=2718) (w:=(-2136)) p12041x5_6 p12041x6_7
private theorem p12041x3_7 : Sum (page 12041) 96 118 64878 := join (a:=96) (n:=64) (m:=54) (z:=64296) (w:=582) p12041x3_5 p12041x5_7
private theorem p12041x0_7 : Sum (page 12041) 0 214 980 := join (a:=0) (n:=96) (m:=118) (z:=(-63898)) (w:=64878) p12041x0_3 p12041x3_7
private theorem r12041 : Mixed 12041 12042 := rect_one (certify (K:=378) (blocks:=214) (s:=(-2113)) (t:=980) (by decide +kernel) s12041x0_2 p12041x0_7 (by decide +kernel))
private theorem g12041 : Mixed 12042 12043 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s12043x0_1 : Sum (candidate 12043) 1 192 (-601) := checked (by decide +kernel)
private theorem s12043x1_2 : Sum (candidate 12043) 193 186 (-1465) := checked (by decide +kernel)
private theorem s12043x0_2 : Sum (candidate 12043) 1 378 (-2066) := join (a:=1) (n:=192) (m:=186) (z:=(-601)) (w:=(-1465)) s12043x0_1 s12043x1_2
private theorem p12043x0_1 : Sum (page 12043) 0 32 76447 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12043x1_2 : Sum (page 12043) 32 32 (-61576) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12043x2_3 : Sum (page 12043) 64 32 (-78775) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12043x1_3 : Sum (page 12043) 32 64 (-140351) := join (a:=32) (n:=32) (m:=32) (z:=(-61576)) (w:=(-78775)) p12043x1_2 p12043x2_3
private theorem p12043x0_3 : Sum (page 12043) 0 96 (-63904) := join (a:=0) (n:=32) (m:=64) (z:=76447) (w:=(-140351)) p12043x0_1 p12043x1_3
private theorem p12043x3_4 : Sum (page 12043) 96 32 55829 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12043x4_5 : Sum (page 12043) 128 32 8405 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12043x3_5 : Sum (page 12043) 96 64 64234 := join (a:=96) (n:=32) (m:=32) (z:=55829) (w:=8405) p12043x3_4 p12043x4_5
private theorem p12043x5_6 : Sum (page 12043) 160 32 2716 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12043x6_7 : Sum (page 12043) 192 22 (-2113) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12043x5_7 : Sum (page 12043) 160 54 603 := join (a:=160) (n:=32) (m:=22) (z:=2716) (w:=(-2113)) p12043x5_6 p12043x6_7
private theorem p12043x3_7 : Sum (page 12043) 96 118 64837 := join (a:=96) (n:=64) (m:=54) (z:=64234) (w:=603) p12043x3_5 p12043x5_7
private theorem p12043x0_7 : Sum (page 12043) 0 214 933 := join (a:=0) (n:=96) (m:=118) (z:=(-63904)) (w:=64837) p12043x0_3 p12043x3_7
private theorem r12043 : Mixed 12043 12044 := rect_one (certify (K:=378) (blocks:=214) (s:=(-2066)) (t:=933) (by decide +kernel) s12043x0_2 p12043x0_7 (by decide +kernel))
private theorem g12043 : Mixed 12044 12049 := from_sparse (skip_interval (n:=5) (w:=0x10038080604) (by decide +kernel))
private theorem s12049x0_1 : Sum (candidate 12049) 1 192 (-341) := checked (by decide +kernel)
private theorem s12049x1_2 : Sum (candidate 12049) 193 186 (-1600) := checked (by decide +kernel)
private theorem s12049x0_2 : Sum (candidate 12049) 1 378 (-1941) := join (a:=1) (n:=192) (m:=186) (z:=(-341)) (w:=(-1600)) s12049x0_1 s12049x1_2
private theorem p12049x0_1 : Sum (page 12049) 0 32 76483 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12049x1_2 : Sum (page 12049) 32 32 (-61631) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12049x2_3 : Sum (page 12049) 64 32 (-78673) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12049x1_3 : Sum (page 12049) 32 64 (-140304) := join (a:=32) (n:=32) (m:=32) (z:=(-61631)) (w:=(-78673)) p12049x1_2 p12049x2_3
private theorem p12049x0_3 : Sum (page 12049) 0 96 (-63821) := join (a:=0) (n:=32) (m:=64) (z:=76483) (w:=(-140304)) p12049x0_1 p12049x1_3
private theorem p12049x3_4 : Sum (page 12049) 96 32 55758 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12049x4_5 : Sum (page 12049) 128 32 8290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12049x3_5 : Sum (page 12049) 96 64 64048 := join (a:=96) (n:=32) (m:=32) (z:=55758) (w:=8290) p12049x3_4 p12049x4_5
private theorem p12049x5_6 : Sum (page 12049) 160 32 2665 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12049x6_7 : Sum (page 12049) 192 22 (-2084) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12049x5_7 : Sum (page 12049) 160 54 581 := join (a:=160) (n:=32) (m:=22) (z:=2665) (w:=(-2084)) p12049x5_6 p12049x6_7
private theorem p12049x3_7 : Sum (page 12049) 96 118 64629 := join (a:=96) (n:=64) (m:=54) (z:=64048) (w:=581) p12049x3_5 p12049x5_7
private theorem p12049x0_7 : Sum (page 12049) 0 214 808 := join (a:=0) (n:=96) (m:=118) (z:=(-63821)) (w:=64629) p12049x0_3 p12049x3_7
private theorem r12049 : Mixed 12049 12050 := rect_one (certify (K:=378) (blocks:=214) (s:=(-1941)) (t:=808) (by decide +kernel) s12049x0_2 p12049x0_7 (by decide +kernel))
private theorem g12049 : Mixed 12050 12071 := from_sparse (skip_interval (n:=21) (w:=0x2288101602028800602038103e02018200a02088101202) (by decide +kernel))
private theorem s12071x0_1 : Sum (candidate 12071) 1 192 (-395) := checked (by decide +kernel)
private theorem s12071x1_2 : Sum (candidate 12071) 193 186 (-1601) := checked (by decide +kernel)
private theorem s12071x0_2 : Sum (candidate 12071) 1 378 (-1996) := join (a:=1) (n:=192) (m:=186) (z:=(-395)) (w:=(-1601)) s12071x0_1 s12071x1_2
private theorem p12071x0_1 : Sum (page 12071) 0 32 76304 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12071x1_2 : Sum (page 12071) 32 32 (-61495) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12071x2_3 : Sum (page 12071) 64 32 (-78635) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12071x1_3 : Sum (page 12071) 32 64 (-140130) := join (a:=32) (n:=32) (m:=32) (z:=(-61495)) (w:=(-78635)) p12071x1_2 p12071x2_3
private theorem p12071x0_3 : Sum (page 12071) 0 96 (-63826) := join (a:=0) (n:=32) (m:=64) (z:=76304) (w:=(-140130)) p12071x0_1 p12071x1_3
private theorem p12071x3_4 : Sum (page 12071) 96 32 55745 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12071x4_5 : Sum (page 12071) 128 32 8317 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12071x3_5 : Sum (page 12071) 96 64 64062 := join (a:=96) (n:=32) (m:=32) (z:=55745) (w:=8317) p12071x3_4 p12071x4_5
private theorem p12071x5_6 : Sum (page 12071) 160 32 2742 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12071x6_7 : Sum (page 12071) 192 22 (-2115) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12071x5_7 : Sum (page 12071) 160 54 627 := join (a:=160) (n:=32) (m:=22) (z:=2742) (w:=(-2115)) p12071x5_6 p12071x6_7
private theorem p12071x3_7 : Sum (page 12071) 96 118 64689 := join (a:=96) (n:=64) (m:=54) (z:=64062) (w:=627) p12071x3_5 p12071x5_7
private theorem p12071x0_7 : Sum (page 12071) 0 214 863 := join (a:=0) (n:=96) (m:=118) (z:=(-63826)) (w:=64689) p12071x0_3 p12071x3_7
private theorem r12071 : Mixed 12071 12072 := rect_one (certify (K:=378) (blocks:=214) (s:=(-1996)) (t:=863) (by decide +kernel) s12071x0_2 p12071x0_7 (by decide +kernel))
private theorem g12071 : Mixed 12072 12073 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s12073x0_1 : Sum (candidate 12073) 1 192 (-416) := checked (by decide +kernel)
private theorem s12073x1_2 : Sum (candidate 12073) 193 185 (-1627) := checked (by decide +kernel)
private theorem s12073x0_2 : Sum (candidate 12073) 1 377 (-2043) := join (a:=1) (n:=192) (m:=185) (z:=(-416)) (w:=(-1627)) s12073x0_1 s12073x1_2
private theorem p12073x0_1 : Sum (page 12073) 0 32 76264 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12073x1_2 : Sum (page 12073) 32 32 (-61497) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12073x2_3 : Sum (page 12073) 64 32 (-78547) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12073x1_3 : Sum (page 12073) 32 64 (-140044) := join (a:=32) (n:=32) (m:=32) (z:=(-61497)) (w:=(-78547)) p12073x1_2 p12073x2_3
private theorem p12073x0_3 : Sum (page 12073) 0 96 (-63780) := join (a:=0) (n:=32) (m:=64) (z:=76264) (w:=(-140044)) p12073x0_1 p12073x1_3
private theorem p12073x3_4 : Sum (page 12073) 96 32 55829 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12073x4_5 : Sum (page 12073) 128 32 8271 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12073x3_5 : Sum (page 12073) 96 64 64100 := join (a:=96) (n:=32) (m:=32) (z:=55829) (w:=8271) p12073x3_4 p12073x4_5
private theorem p12073x5_6 : Sum (page 12073) 160 32 2730 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12073x6_7 : Sum (page 12073) 192 22 (-2137) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12073x5_7 : Sum (page 12073) 160 54 593 := join (a:=160) (n:=32) (m:=22) (z:=2730) (w:=(-2137)) p12073x5_6 p12073x6_7
private theorem p12073x3_7 : Sum (page 12073) 96 118 64693 := join (a:=96) (n:=64) (m:=54) (z:=64100) (w:=593) p12073x3_5 p12073x5_7
private theorem p12073x0_7 : Sum (page 12073) 0 214 913 := join (a:=0) (n:=96) (m:=118) (z:=(-63780)) (w:=64693) p12073x0_3 p12073x3_7
private theorem r12073 : Mixed 12073 12074 := rect_one (certify (K:=377) (blocks:=214) (s:=(-2043)) (t:=913) (by decide +kernel) s12073x0_2 p12073x0_7 (by decide +kernel))
private theorem g12073 : Mixed 12074 12097 := from_sparse (skip_interval (n:=23) (w:=0x1000a0201810d602038201202028105602018405e02068100602) (by decide +kernel))
private theorem s12097x0_1 : Sum (candidate 12097) 1 192 (-265) := checked (by decide +kernel)
private theorem s12097x1_2 : Sum (candidate 12097) 193 185 (-1610) := checked (by decide +kernel)
private theorem s12097x0_2 : Sum (candidate 12097) 1 377 (-1875) := join (a:=1) (n:=192) (m:=185) (z:=(-265)) (w:=(-1610)) s12097x0_1 s12097x1_2
private theorem p12097x0_1 : Sum (page 12097) 0 32 76149 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12097x1_2 : Sum (page 12097) 32 32 (-61297) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12097x2_3 : Sum (page 12097) 64 32 (-78391) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12097x1_3 : Sum (page 12097) 32 64 (-139688) := join (a:=32) (n:=32) (m:=32) (z:=(-61297)) (w:=(-78391)) p12097x1_2 p12097x2_3
private theorem p12097x0_3 : Sum (page 12097) 0 96 (-63539) := join (a:=0) (n:=32) (m:=64) (z:=76149) (w:=(-139688)) p12097x0_1 p12097x1_3
private theorem p12097x3_4 : Sum (page 12097) 96 32 55538 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12097x4_5 : Sum (page 12097) 128 32 8204 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12097x3_5 : Sum (page 12097) 96 64 63742 := join (a:=96) (n:=32) (m:=32) (z:=55538) (w:=8204) p12097x3_4 p12097x4_5
private theorem p12097x5_6 : Sum (page 12097) 160 32 2690 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12097x6_7 : Sum (page 12097) 192 22 (-2148) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12097x5_7 : Sum (page 12097) 160 54 542 := join (a:=160) (n:=32) (m:=22) (z:=2690) (w:=(-2148)) p12097x5_6 p12097x6_7
private theorem p12097x3_7 : Sum (page 12097) 96 118 64284 := join (a:=96) (n:=64) (m:=54) (z:=63742) (w:=542) p12097x3_5 p12097x5_7
private theorem p12097x0_7 : Sum (page 12097) 0 214 745 := join (a:=0) (n:=96) (m:=118) (z:=(-63539)) (w:=64284) p12097x0_3 p12097x3_7
private theorem r12097 : Mixed 12097 12098 := rect_one (certify (K:=377) (blocks:=214) (s:=(-1875)) (t:=745) (by decide +kernel) s12097x0_2 p12097x0_7 (by decide +kernel))
private theorem g12097 : Mixed 12098 12101 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s12101x0_1 : Sum (candidate 12101) 1 192 (-350) := checked (by decide +kernel)
private theorem s12101x1_2 : Sum (candidate 12101) 193 185 (-1544) := checked (by decide +kernel)
private theorem s12101x0_2 : Sum (candidate 12101) 1 377 (-1894) := join (a:=1) (n:=192) (m:=185) (z:=(-350)) (w:=(-1544)) s12101x0_1 s12101x1_2
private theorem p12101x0_1 : Sum (page 12101) 0 32 76121 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12101x1_2 : Sum (page 12101) 32 32 (-61393) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12101x2_3 : Sum (page 12101) 64 32 (-78344) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12101x1_3 : Sum (page 12101) 32 64 (-139737) := join (a:=32) (n:=32) (m:=32) (z:=(-61393)) (w:=(-78344)) p12101x1_2 p12101x2_3
private theorem p12101x0_3 : Sum (page 12101) 0 96 (-63616) := join (a:=0) (n:=32) (m:=64) (z:=76121) (w:=(-139737)) p12101x0_1 p12101x1_3
private theorem p12101x3_4 : Sum (page 12101) 96 32 55553 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12101x4_5 : Sum (page 12101) 128 32 8224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12101x3_5 : Sum (page 12101) 96 64 63777 := join (a:=96) (n:=32) (m:=32) (z:=55553) (w:=8224) p12101x3_4 p12101x4_5
private theorem p12101x5_6 : Sum (page 12101) 160 32 2711 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12101x6_7 : Sum (page 12101) 192 22 (-2108) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12101x5_7 : Sum (page 12101) 160 54 603 := join (a:=160) (n:=32) (m:=22) (z:=2711) (w:=(-2108)) p12101x5_6 p12101x6_7
private theorem p12101x3_7 : Sum (page 12101) 96 118 64380 := join (a:=96) (n:=64) (m:=54) (z:=63777) (w:=603) p12101x3_5 p12101x5_7
private theorem p12101x0_7 : Sum (page 12101) 0 214 764 := join (a:=0) (n:=96) (m:=118) (z:=(-63616)) (w:=64380) p12101x0_3 p12101x3_7
private theorem r12101 : Mixed 12101 12102 := rect_one (certify (K:=377) (blocks:=214) (s:=(-1894)) (t:=764) (by decide +kernel) s12101x0_2 p12101x0_7 (by decide +kernel))
private theorem g12101 : Mixed 12102 12107 := from_sparse (skip_interval (n:=5) (w:=0x2048206202) (by decide +kernel))
private theorem s12107x0_1 : Sum (candidate 12107) 1 192 (-474) := checked (by decide +kernel)
private theorem s12107x1_2 : Sum (candidate 12107) 193 186 (-1594) := checked (by decide +kernel)
private theorem s12107x0_2 : Sum (candidate 12107) 1 378 (-2068) := join (a:=1) (n:=192) (m:=186) (z:=(-474)) (w:=(-1594)) s12107x0_1 s12107x1_2
private theorem p12107x0_1 : Sum (page 12107) 0 32 76116 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12107x1_2 : Sum (page 12107) 32 32 (-61313) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12107x2_3 : Sum (page 12107) 64 32 (-78255) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12107x1_3 : Sum (page 12107) 32 64 (-139568) := join (a:=32) (n:=32) (m:=32) (z:=(-61313)) (w:=(-78255)) p12107x1_2 p12107x2_3
private theorem p12107x0_3 : Sum (page 12107) 0 96 (-63452) := join (a:=0) (n:=32) (m:=64) (z:=76116) (w:=(-139568)) p12107x0_1 p12107x1_3
private theorem p12107x3_4 : Sum (page 12107) 96 32 55593 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12107x4_5 : Sum (page 12107) 128 32 8220 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12107x3_5 : Sum (page 12107) 96 64 63813 := join (a:=96) (n:=32) (m:=32) (z:=55593) (w:=8220) p12107x3_4 p12107x4_5
private theorem p12107x5_6 : Sum (page 12107) 160 32 2658 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12107x6_7 : Sum (page 12107) 192 21 (-5486) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12107x5_7 : Sum (page 12107) 160 53 (-2828) := join (a:=160) (n:=32) (m:=21) (z:=2658) (w:=(-5486)) p12107x5_6 p12107x6_7
private theorem p12107x3_7 : Sum (page 12107) 96 117 60985 := join (a:=96) (n:=64) (m:=53) (z:=63813) (w:=(-2828)) p12107x3_5 p12107x5_7
private theorem p12107x0_7 : Sum (page 12107) 0 213 (-2467) := join (a:=0) (n:=96) (m:=117) (z:=(-63452)) (w:=60985) p12107x0_3 p12107x3_7
private theorem r12107 : Mixed 12107 12108 := rect_one (certify (K:=378) (blocks:=213) (s:=(-2068)) (t:=(-2467)) (by decide +kernel) s12107x0_2 p12107x0_7 (by decide +kernel))
private theorem g12107 : Mixed 12108 12109 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s12109x0_1 : Sum (candidate 12109) 1 192 (-447) := checked (by decide +kernel)
private theorem s12109x1_2 : Sum (candidate 12109) 193 186 (-1632) := checked (by decide +kernel)
private theorem s12109x0_2 : Sum (candidate 12109) 1 378 (-2079) := join (a:=1) (n:=192) (m:=186) (z:=(-447)) (w:=(-1632)) s12109x0_1 s12109x1_2
private theorem p12109x0_1 : Sum (page 12109) 0 32 76095 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12109x1_2 : Sum (page 12109) 32 32 (-61298) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12109x2_3 : Sum (page 12109) 64 32 (-78304) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12109x1_3 : Sum (page 12109) 32 64 (-139602) := join (a:=32) (n:=32) (m:=32) (z:=(-61298)) (w:=(-78304)) p12109x1_2 p12109x2_3
private theorem p12109x0_3 : Sum (page 12109) 0 96 (-63507) := join (a:=0) (n:=32) (m:=64) (z:=76095) (w:=(-139602)) p12109x0_1 p12109x1_3
private theorem p12109x3_4 : Sum (page 12109) 96 32 55565 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12109x4_5 : Sum (page 12109) 128 32 8259 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12109x3_5 : Sum (page 12109) 96 64 63824 := join (a:=96) (n:=32) (m:=32) (z:=55565) (w:=8259) p12109x3_4 p12109x4_5
private theorem p12109x5_6 : Sum (page 12109) 160 32 2709 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12109x6_7 : Sum (page 12109) 192 21 (-5482) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12109x5_7 : Sum (page 12109) 160 53 (-2773) := join (a:=160) (n:=32) (m:=21) (z:=2709) (w:=(-5482)) p12109x5_6 p12109x6_7
private theorem p12109x3_7 : Sum (page 12109) 96 117 61051 := join (a:=96) (n:=64) (m:=53) (z:=63824) (w:=(-2773)) p12109x3_5 p12109x5_7
private theorem p12109x0_7 : Sum (page 12109) 0 213 (-2456) := join (a:=0) (n:=96) (m:=117) (z:=(-63507)) (w:=61051) p12109x0_3 p12109x3_7
private theorem r12109 : Mixed 12109 12110 := rect_one (certify (K:=378) (blocks:=213) (s:=(-2079)) (t:=(-2456)) (by decide +kernel) s12109x0_2 p12109x0_7 (by decide +kernel))
private theorem g12109 : Mixed 12110 12113 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s12113x0_1 : Sum (candidate 12113) 1 192 (-324) := checked (by decide +kernel)
private theorem s12113x1_2 : Sum (candidate 12113) 193 186 (-1638) := checked (by decide +kernel)
private theorem s12113x0_2 : Sum (candidate 12113) 1 378 (-1962) := join (a:=1) (n:=192) (m:=186) (z:=(-324)) (w:=(-1638)) s12113x0_1 s12113x1_2
private theorem p12113x0_1 : Sum (page 12113) 0 32 76049 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12113x1_2 : Sum (page 12113) 32 32 (-61291) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12113x2_3 : Sum (page 12113) 64 32 (-78334) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12113x1_3 : Sum (page 12113) 32 64 (-139625) := join (a:=32) (n:=32) (m:=32) (z:=(-61291)) (w:=(-78334)) p12113x1_2 p12113x2_3
private theorem p12113x0_3 : Sum (page 12113) 0 96 (-63576) := join (a:=0) (n:=32) (m:=64) (z:=76049) (w:=(-139625)) p12113x0_1 p12113x1_3
private theorem p12113x3_4 : Sum (page 12113) 96 32 55523 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12113x4_5 : Sum (page 12113) 128 32 8328 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12113x3_5 : Sum (page 12113) 96 64 63851 := join (a:=96) (n:=32) (m:=32) (z:=55523) (w:=8328) p12113x3_4 p12113x4_5
private theorem p12113x5_6 : Sum (page 12113) 160 32 2624 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12113x6_7 : Sum (page 12113) 192 21 (-5472) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12113x5_7 : Sum (page 12113) 160 53 (-2848) := join (a:=160) (n:=32) (m:=21) (z:=2624) (w:=(-5472)) p12113x5_6 p12113x6_7
private theorem p12113x3_7 : Sum (page 12113) 96 117 61003 := join (a:=96) (n:=64) (m:=53) (z:=63851) (w:=(-2848)) p12113x3_5 p12113x5_7
private theorem p12113x0_7 : Sum (page 12113) 0 213 (-2573) := join (a:=0) (n:=96) (m:=117) (z:=(-63576)) (w:=61003) p12113x0_3 p12113x3_7
private theorem r12113 : Mixed 12113 12114 := rect_one (certify (K:=378) (blocks:=213) (s:=(-1962)) (t:=(-2573)) (by decide +kernel) s12113x0_2 p12113x0_7 (by decide +kernel))
private theorem g12113 : Mixed 12114 12119 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s12119x0_1 : Sum (candidate 12119) 1 192 (-304) := checked (by decide +kernel)
private theorem s12119x1_2 : Sum (candidate 12119) 193 186 (-1753) := checked (by decide +kernel)
private theorem s12119x0_2 : Sum (candidate 12119) 1 378 (-2057) := join (a:=1) (n:=192) (m:=186) (z:=(-304)) (w:=(-1753)) s12119x0_1 s12119x1_2
private theorem p12119x0_1 : Sum (page 12119) 0 32 76012 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12119x1_2 : Sum (page 12119) 32 32 (-61286) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12119x2_3 : Sum (page 12119) 64 32 (-78132) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12119x1_3 : Sum (page 12119) 32 64 (-139418) := join (a:=32) (n:=32) (m:=32) (z:=(-61286)) (w:=(-78132)) p12119x1_2 p12119x2_3
private theorem p12119x0_3 : Sum (page 12119) 0 96 (-63406) := join (a:=0) (n:=32) (m:=64) (z:=76012) (w:=(-139418)) p12119x0_1 p12119x1_3
private theorem p12119x3_4 : Sum (page 12119) 96 32 55453 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12119x4_5 : Sum (page 12119) 128 32 8215 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12119x3_5 : Sum (page 12119) 96 64 63668 := join (a:=96) (n:=32) (m:=32) (z:=55453) (w:=8215) p12119x3_4 p12119x4_5
private theorem p12119x5_6 : Sum (page 12119) 160 32 2707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12119x6_7 : Sum (page 12119) 192 21 (-5447) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12119x5_7 : Sum (page 12119) 160 53 (-2740) := join (a:=160) (n:=32) (m:=21) (z:=2707) (w:=(-5447)) p12119x5_6 p12119x6_7
private theorem p12119x3_7 : Sum (page 12119) 96 117 60928 := join (a:=96) (n:=64) (m:=53) (z:=63668) (w:=(-2740)) p12119x3_5 p12119x5_7
private theorem p12119x0_7 : Sum (page 12119) 0 213 (-2478) := join (a:=0) (n:=96) (m:=117) (z:=(-63406)) (w:=60928) p12119x0_3 p12119x3_7
private theorem r12119 : Mixed 12119 12120 := rect_one (certify (K:=378) (blocks:=213) (s:=(-2057)) (t:=(-2478)) (by decide +kernel) s12119x0_2 p12119x0_7 (by decide +kernel))
private theorem g12119 : Mixed 12120 12143 := from_sparse (skip_interval (n:=23) (w:=0x812041e8086a0801808160403808062021808c2040d8082208) (by decide +kernel))
private theorem s12143x0_1 : Sum (candidate 12143) 1 192 (-455) := checked (by decide +kernel)
private theorem s12143x1_2 : Sum (candidate 12143) 193 185 (-1495) := checked (by decide +kernel)
private theorem s12143x0_2 : Sum (candidate 12143) 1 377 (-1950) := join (a:=1) (n:=192) (m:=185) (z:=(-455)) (w:=(-1495)) s12143x0_1 s12143x1_2
private theorem p12143x0_1 : Sum (page 12143) 0 32 75889 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12143x1_2 : Sum (page 12143) 32 32 (-61145) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12143x2_3 : Sum (page 12143) 64 32 (-78116) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12143x1_3 : Sum (page 12143) 32 64 (-139261) := join (a:=32) (n:=32) (m:=32) (z:=(-61145)) (w:=(-78116)) p12143x1_2 p12143x2_3
private theorem p12143x0_3 : Sum (page 12143) 0 96 (-63372) := join (a:=0) (n:=32) (m:=64) (z:=75889) (w:=(-139261)) p12143x0_1 p12143x1_3
private theorem p12143x3_4 : Sum (page 12143) 96 32 55366 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12143x4_5 : Sum (page 12143) 128 32 8223 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12143x3_5 : Sum (page 12143) 96 64 63589 := join (a:=96) (n:=32) (m:=32) (z:=55366) (w:=8223) p12143x3_4 p12143x4_5
private theorem p12143x5_6 : Sum (page 12143) 160 32 2642 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12143x6_7 : Sum (page 12143) 192 21 (-5432) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12143x5_7 : Sum (page 12143) 160 53 (-2790) := join (a:=160) (n:=32) (m:=21) (z:=2642) (w:=(-5432)) p12143x5_6 p12143x6_7
private theorem p12143x3_7 : Sum (page 12143) 96 117 60799 := join (a:=96) (n:=64) (m:=53) (z:=63589) (w:=(-2790)) p12143x3_5 p12143x5_7
private theorem p12143x0_7 : Sum (page 12143) 0 213 (-2573) := join (a:=0) (n:=96) (m:=117) (z:=(-63372)) (w:=60799) p12143x0_3 p12143x3_7
private theorem r12143 : Mixed 12143 12144 := rect_one (certify (K:=377) (blocks:=213) (s:=(-1950)) (t:=(-2573)) (by decide +kernel) s12143x0_2 p12143x0_7 (by decide +kernel))
private theorem g12143 : Mixed 12144 12149 := from_sparse (skip_interval (n:=5) (w:=0x4018080a10) (by decide +kernel))
private theorem s12149x0_1 : Sum (candidate 12149) 1 192 (-227) := checked (by decide +kernel)
private theorem s12149x1_2 : Sum (candidate 12149) 193 185 (-1788) := checked (by decide +kernel)
private theorem s12149x0_2 : Sum (candidate 12149) 1 377 (-2015) := join (a:=1) (n:=192) (m:=185) (z:=(-227)) (w:=(-1788)) s12149x0_1 s12149x1_2
private theorem p12149x0_1 : Sum (page 12149) 0 32 75830 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12149x1_2 : Sum (page 12149) 32 32 (-61078) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12149x2_3 : Sum (page 12149) 64 32 (-78029) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12149x1_3 : Sum (page 12149) 32 64 (-139107) := join (a:=32) (n:=32) (m:=32) (z:=(-61078)) (w:=(-78029)) p12149x1_2 p12149x2_3
private theorem p12149x0_3 : Sum (page 12149) 0 96 (-63277) := join (a:=0) (n:=32) (m:=64) (z:=75830) (w:=(-139107)) p12149x0_1 p12149x1_3
private theorem p12149x3_4 : Sum (page 12149) 96 32 55343 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12149x4_5 : Sum (page 12149) 128 32 8189 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12149x3_5 : Sum (page 12149) 96 64 63532 := join (a:=96) (n:=32) (m:=32) (z:=55343) (w:=8189) p12149x3_4 p12149x4_5
private theorem p12149x5_6 : Sum (page 12149) 160 32 2686 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12149x6_7 : Sum (page 12149) 192 21 (-5449) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12149x5_7 : Sum (page 12149) 160 53 (-2763) := join (a:=160) (n:=32) (m:=21) (z:=2686) (w:=(-5449)) p12149x5_6 p12149x6_7
private theorem p12149x3_7 : Sum (page 12149) 96 117 60769 := join (a:=96) (n:=64) (m:=53) (z:=63532) (w:=(-2763)) p12149x3_5 p12149x5_7
private theorem p12149x0_7 : Sum (page 12149) 0 213 (-2508) := join (a:=0) (n:=96) (m:=117) (z:=(-63277)) (w:=60769) p12149x0_3 p12149x3_7
private theorem r12149 : Mixed 12149 12150 := rect_one (certify (K:=377) (blocks:=213) (s:=(-2015)) (t:=(-2508)) (by decide +kernel) s12149x0_2 p12149x0_7 (by decide +kernel))
private theorem g12149 : Mixed 12150 12157 := from_sparse (skip_interval (n:=7) (w:=0x100a02018203a02) (by decide +kernel))
private theorem s12157x0_1 : Sum (candidate 12157) 1 192 (-233) := checked (by decide +kernel)
private theorem s12157x1_2 : Sum (candidate 12157) 193 185 (-1835) := checked (by decide +kernel)
private theorem s12157x0_2 : Sum (candidate 12157) 1 377 (-2068) := join (a:=1) (n:=192) (m:=185) (z:=(-233)) (w:=(-1835)) s12157x0_1 s12157x1_2
private theorem p12157x0_1 : Sum (page 12157) 0 32 75779 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12157x1_2 : Sum (page 12157) 32 32 (-61058) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12157x2_3 : Sum (page 12157) 64 32 (-77926) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12157x1_3 : Sum (page 12157) 32 64 (-138984) := join (a:=32) (n:=32) (m:=32) (z:=(-61058)) (w:=(-77926)) p12157x1_2 p12157x2_3
private theorem p12157x0_3 : Sum (page 12157) 0 96 (-63205) := join (a:=0) (n:=32) (m:=64) (z:=75779) (w:=(-138984)) p12157x0_1 p12157x1_3
private theorem p12157x3_4 : Sum (page 12157) 96 32 55330 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12157x4_5 : Sum (page 12157) 128 32 8223 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12157x3_5 : Sum (page 12157) 96 64 63553 := join (a:=96) (n:=32) (m:=32) (z:=55330) (w:=8223) p12157x3_4 p12157x4_5
private theorem p12157x5_6 : Sum (page 12157) 160 32 2692 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12157x6_7 : Sum (page 12157) 192 21 (-5495) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12157x5_7 : Sum (page 12157) 160 53 (-2803) := join (a:=160) (n:=32) (m:=21) (z:=2692) (w:=(-5495)) p12157x5_6 p12157x6_7
private theorem p12157x3_7 : Sum (page 12157) 96 117 60750 := join (a:=96) (n:=64) (m:=53) (z:=63553) (w:=(-2803)) p12157x3_5 p12157x5_7
private theorem p12157x0_7 : Sum (page 12157) 0 213 (-2455) := join (a:=0) (n:=96) (m:=117) (z:=(-63205)) (w:=60750) p12157x0_3 p12157x3_7
private theorem r12157 : Mixed 12157 12158 := rect_one (certify (K:=377) (blocks:=213) (s:=(-2068)) (t:=(-2455)) (by decide +kernel) s12157x0_2 p12157x0_7 (by decide +kernel))
private theorem g12157 : Mixed 12158 12161 := from_sparse (skip_interval (n:=3) (w:=0x17c1202) (by decide +kernel))
private theorem s12161x0_1 : Sum (candidate 12161) 1 192 (-211) := checked (by decide +kernel)
private theorem s12161x1_2 : Sum (candidate 12161) 193 185 (-1668) := checked (by decide +kernel)
private theorem s12161x0_2 : Sum (candidate 12161) 1 377 (-1879) := join (a:=1) (n:=192) (m:=185) (z:=(-211)) (w:=(-1668)) s12161x0_1 s12161x1_2
private theorem p12161x0_1 : Sum (page 12161) 0 32 75715 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12161x1_2 : Sum (page 12161) 32 32 (-61073) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12161x2_3 : Sum (page 12161) 64 32 (-77891) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12161x1_3 : Sum (page 12161) 32 64 (-138964) := join (a:=32) (n:=32) (m:=32) (z:=(-61073)) (w:=(-77891)) p12161x1_2 p12161x2_3
private theorem p12161x0_3 : Sum (page 12161) 0 96 (-63249) := join (a:=0) (n:=32) (m:=64) (z:=75715) (w:=(-138964)) p12161x0_1 p12161x1_3
private theorem p12161x3_4 : Sum (page 12161) 96 32 55234 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12161x4_5 : Sum (page 12161) 128 32 8227 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12161x3_5 : Sum (page 12161) 96 64 63461 := join (a:=96) (n:=32) (m:=32) (z:=55234) (w:=8227) p12161x3_4 p12161x4_5
private theorem p12161x5_6 : Sum (page 12161) 160 32 2669 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12161x6_7 : Sum (page 12161) 192 21 (-5525) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12161x5_7 : Sum (page 12161) 160 53 (-2856) := join (a:=160) (n:=32) (m:=21) (z:=2669) (w:=(-5525)) p12161x5_6 p12161x6_7
private theorem p12161x3_7 : Sum (page 12161) 96 117 60605 := join (a:=96) (n:=64) (m:=53) (z:=63461) (w:=(-2856)) p12161x3_5 p12161x5_7
private theorem p12161x0_7 : Sum (page 12161) 0 213 (-2644) := join (a:=0) (n:=96) (m:=117) (z:=(-63249)) (w:=60605) p12161x0_3 p12161x3_7
private theorem r12161 : Mixed 12161 12162 := rect_one (certify (K:=377) (blocks:=213) (s:=(-1879)) (t:=(-2644)) (by decide +kernel) s12161x0_2 p12161x0_7 (by decide +kernel))
private theorem g12161 : Mixed 12162 12163 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s12163x0_1 : Sum (candidate 12163) 1 192 (-219) := checked (by decide +kernel)
private theorem s12163x1_2 : Sum (candidate 12163) 193 184 (-1581) := checked (by decide +kernel)
private theorem s12163x0_2 : Sum (candidate 12163) 1 376 (-1800) := join (a:=1) (n:=192) (m:=184) (z:=(-219)) (w:=(-1581)) s12163x0_1 s12163x1_2
private theorem p12163x0_1 : Sum (page 12163) 0 32 75712 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12163x1_2 : Sum (page 12163) 32 32 (-61026) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12163x2_3 : Sum (page 12163) 64 32 (-78012) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12163x1_3 : Sum (page 12163) 32 64 (-139038) := join (a:=32) (n:=32) (m:=32) (z:=(-61026)) (w:=(-78012)) p12163x1_2 p12163x2_3
private theorem p12163x0_3 : Sum (page 12163) 0 96 (-63326) := join (a:=0) (n:=32) (m:=64) (z:=75712) (w:=(-139038)) p12163x0_1 p12163x1_3
private theorem p12163x3_4 : Sum (page 12163) 96 32 55225 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12163x4_5 : Sum (page 12163) 128 32 8254 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12163x3_5 : Sum (page 12163) 96 64 63479 := join (a:=96) (n:=32) (m:=32) (z:=55225) (w:=8254) p12163x3_4 p12163x4_5
private theorem p12163x5_6 : Sum (page 12163) 160 32 2637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12163x6_7 : Sum (page 12163) 192 21 (-5501) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12163x5_7 : Sum (page 12163) 160 53 (-2864) := join (a:=160) (n:=32) (m:=21) (z:=2637) (w:=(-5501)) p12163x5_6 p12163x6_7
private theorem p12163x3_7 : Sum (page 12163) 96 117 60615 := join (a:=96) (n:=64) (m:=53) (z:=63479) (w:=(-2864)) p12163x3_5 p12163x5_7
private theorem p12163x0_7 : Sum (page 12163) 0 213 (-2711) := join (a:=0) (n:=96) (m:=117) (z:=(-63326)) (w:=60615) p12163x0_3 p12163x3_7
private theorem r12163 : Mixed 12163 12164 := rect_one (certify (K:=376) (blocks:=213) (s:=(-1800)) (t:=(-2711)) (by decide +kernel) s12163x0_2 p12163x0_7 (by decide +kernel))
private theorem g12163 : Mixed 12164 12167 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s12167x0_1 : Sum (candidate 12167) 1 192 (-374) := checked (by decide +kernel)
private theorem s12167x1_2 : Sum (candidate 12167) 193 184 (-1622) := checked (by decide +kernel)
private theorem s12167x0_2 : Sum (candidate 12167) 1 376 (-1996) := join (a:=1) (n:=192) (m:=184) (z:=(-374)) (w:=(-1622)) s12167x0_1 s12167x1_2
private theorem p12167x0_1 : Sum (page 12167) 0 32 75747 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12167x1_2 : Sum (page 12167) 32 32 (-61010) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12167x2_3 : Sum (page 12167) 64 32 (-77958) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12167x1_3 : Sum (page 12167) 32 64 (-138968) := join (a:=32) (n:=32) (m:=32) (z:=(-61010)) (w:=(-77958)) p12167x1_2 p12167x2_3
private theorem p12167x0_3 : Sum (page 12167) 0 96 (-63221) := join (a:=0) (n:=32) (m:=64) (z:=75747) (w:=(-138968)) p12167x0_1 p12167x1_3
private theorem p12167x3_4 : Sum (page 12167) 96 32 55304 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12167x4_5 : Sum (page 12167) 128 32 8139 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12167x3_5 : Sum (page 12167) 96 64 63443 := join (a:=96) (n:=32) (m:=32) (z:=55304) (w:=8139) p12167x3_4 p12167x4_5
private theorem p12167x5_6 : Sum (page 12167) 160 32 2694 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12167x6_7 : Sum (page 12167) 192 21 (-5431) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12167x5_7 : Sum (page 12167) 160 53 (-2737) := join (a:=160) (n:=32) (m:=21) (z:=2694) (w:=(-5431)) p12167x5_6 p12167x6_7
private theorem p12167x3_7 : Sum (page 12167) 96 117 60706 := join (a:=96) (n:=64) (m:=53) (z:=63443) (w:=(-2737)) p12167x3_5 p12167x5_7
private theorem p12167x0_7 : Sum (page 12167) 0 213 (-2515) := join (a:=0) (n:=96) (m:=117) (z:=(-63221)) (w:=60706) p12167x0_3 p12167x3_7
private theorem r12167 : Mixed 12167 12168 := rect_one (certify (K:=376) (blocks:=213) (s:=(-1996)) (t:=(-2515)) (by decide +kernel) s12167x0_2 p12167x0_7 (by decide +kernel))
private theorem g12167 : Mixed 12168 12197 := from_sparse (skip_interval (n:=29) (w:=0x404808b220248080604038080a08018081a040980836100c8080e04018085608) (by decide +kernel))
private theorem s12197x0_1 : Sum (candidate 12197) 1 192 (-2) := checked (by decide +kernel)
private theorem s12197x1_2 : Sum (candidate 12197) 193 183 (-1770) := checked (by decide +kernel)
private theorem s12197x0_2 : Sum (candidate 12197) 1 375 (-1772) := join (a:=1) (n:=192) (m:=183) (z:=(-2)) (w:=(-1770)) s12197x0_1 s12197x1_2
private theorem p12197x0_1 : Sum (page 12197) 0 32 75521 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12197x1_2 : Sum (page 12197) 32 32 (-60899) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12197x2_3 : Sum (page 12197) 64 32 (-77751) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12197x1_3 : Sum (page 12197) 32 64 (-138650) := join (a:=32) (n:=32) (m:=32) (z:=(-60899)) (w:=(-77751)) p12197x1_2 p12197x2_3
private theorem p12197x0_3 : Sum (page 12197) 0 96 (-63129) := join (a:=0) (n:=32) (m:=64) (z:=75521) (w:=(-138650)) p12197x0_1 p12197x1_3
private theorem p12197x3_4 : Sum (page 12197) 96 32 55078 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12197x4_5 : Sum (page 12197) 128 32 8133 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12197x3_5 : Sum (page 12197) 96 64 63211 := join (a:=96) (n:=32) (m:=32) (z:=55078) (w:=8133) p12197x3_4 p12197x4_5
private theorem p12197x5_6 : Sum (page 12197) 160 32 2613 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12197x6_7 : Sum (page 12197) 192 21 (-5422) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12197x5_7 : Sum (page 12197) 160 53 (-2809) := join (a:=160) (n:=32) (m:=21) (z:=2613) (w:=(-5422)) p12197x5_6 p12197x6_7
private theorem p12197x3_7 : Sum (page 12197) 96 117 60402 := join (a:=96) (n:=64) (m:=53) (z:=63211) (w:=(-2809)) p12197x3_5 p12197x5_7
private theorem p12197x0_7 : Sum (page 12197) 0 213 (-2727) := join (a:=0) (n:=96) (m:=117) (z:=(-63129)) (w:=60402) p12197x0_3 p12197x3_7
private theorem r12197 : Mixed 12197 12198 := rect_one (certify (K:=375) (blocks:=213) (s:=(-1772)) (t:=(-2727)) (by decide +kernel) s12197x0_2 p12197x0_7 (by decide +kernel))
private theorem g12197 : Mixed 12198 12203 := from_sparse (skip_interval (n:=5) (w:=0x2018201602) (by decide +kernel))
private theorem s12203x0_1 : Sum (candidate 12203) 1 192 (-171) := checked (by decide +kernel)
private theorem s12203x1_2 : Sum (candidate 12203) 193 183 (-1892) := checked (by decide +kernel)
private theorem s12203x0_2 : Sum (candidate 12203) 1 375 (-2063) := join (a:=1) (n:=192) (m:=183) (z:=(-171)) (w:=(-1892)) s12203x0_1 s12203x1_2
private theorem p12203x0_1 : Sum (page 12203) 0 32 75434 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12203x1_2 : Sum (page 12203) 32 32 (-60828) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12203x2_3 : Sum (page 12203) 64 32 (-77645) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12203x1_3 : Sum (page 12203) 32 64 (-138473) := join (a:=32) (n:=32) (m:=32) (z:=(-60828)) (w:=(-77645)) p12203x1_2 p12203x2_3
private theorem p12203x0_3 : Sum (page 12203) 0 96 (-63039) := join (a:=0) (n:=32) (m:=64) (z:=75434) (w:=(-138473)) p12203x0_1 p12203x1_3
private theorem p12203x3_4 : Sum (page 12203) 96 32 55135 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12203x4_5 : Sum (page 12203) 128 32 8202 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12203x3_5 : Sum (page 12203) 96 64 63337 := join (a:=96) (n:=32) (m:=32) (z:=55135) (w:=8202) p12203x3_4 p12203x4_5
private theorem p12203x5_6 : Sum (page 12203) 160 32 2686 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12203x6_7 : Sum (page 12203) 192 21 (-5420) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12203x5_7 : Sum (page 12203) 160 53 (-2734) := join (a:=160) (n:=32) (m:=21) (z:=2686) (w:=(-5420)) p12203x5_6 p12203x6_7
private theorem p12203x3_7 : Sum (page 12203) 96 117 60603 := join (a:=96) (n:=64) (m:=53) (z:=63337) (w:=(-2734)) p12203x3_5 p12203x5_7
private theorem p12203x0_7 : Sum (page 12203) 0 213 (-2436) := join (a:=0) (n:=96) (m:=117) (z:=(-63039)) (w:=60603) p12203x0_3 p12203x3_7
private theorem r12203 : Mixed 12203 12204 := rect_one (certify (K:=375) (blocks:=213) (s:=(-2063)) (t:=(-2436)) (by decide +kernel) s12203x0_2 p12203x0_7 (by decide +kernel))
private theorem g12203 : Mixed 12204 12211 := from_sparse (skip_interval (n:=7) (w:=0x83a10018080a04) (by decide +kernel))
private theorem s12211x0_1 : Sum (candidate 12211) 1 192 (-288) := checked (by decide +kernel)
private theorem s12211x1_2 : Sum (candidate 12211) 193 183 (-1763) := checked (by decide +kernel)
private theorem s12211x0_2 : Sum (candidate 12211) 1 375 (-2051) := join (a:=1) (n:=192) (m:=183) (z:=(-288)) (w:=(-1763)) s12211x0_1 s12211x1_2
private theorem p12211x0_1 : Sum (page 12211) 0 32 75468 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12211x1_2 : Sum (page 12211) 32 32 (-60816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12211x2_3 : Sum (page 12211) 64 32 (-77645) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12211x1_3 : Sum (page 12211) 32 64 (-138461) := join (a:=32) (n:=32) (m:=32) (z:=(-60816)) (w:=(-77645)) p12211x1_2 p12211x2_3
private theorem p12211x0_3 : Sum (page 12211) 0 96 (-62993) := join (a:=0) (n:=32) (m:=64) (z:=75468) (w:=(-138461)) p12211x0_1 p12211x1_3
private theorem p12211x3_4 : Sum (page 12211) 96 32 55029 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12211x4_5 : Sum (page 12211) 128 32 8249 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12211x3_5 : Sum (page 12211) 96 64 63278 := join (a:=96) (n:=32) (m:=32) (z:=55029) (w:=8249) p12211x3_4 p12211x4_5
private theorem p12211x5_6 : Sum (page 12211) 160 32 2709 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12211x6_7 : Sum (page 12211) 192 21 (-5442) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12211x5_7 : Sum (page 12211) 160 53 (-2733) := join (a:=160) (n:=32) (m:=21) (z:=2709) (w:=(-5442)) p12211x5_6 p12211x6_7
private theorem p12211x3_7 : Sum (page 12211) 96 117 60545 := join (a:=96) (n:=64) (m:=53) (z:=63278) (w:=(-2733)) p12211x3_5 p12211x5_7
private theorem p12211x0_7 : Sum (page 12211) 0 213 (-2448) := join (a:=0) (n:=96) (m:=117) (z:=(-62993)) (w:=60545) p12211x0_3 p12211x3_7
private theorem r12211 : Mixed 12211 12212 := rect_one (certify (K:=375) (blocks:=213) (s:=(-2051)) (t:=(-2448)) (by decide +kernel) s12211x0_2 p12211x0_7 (by decide +kernel))
private theorem g12211 : Mixed 12212 12227 := from_sparse (skip_interval (n:=15) (w:=0x8064008808ca04018082608028081204) (by decide +kernel))
private theorem s12227x0_1 : Sum (candidate 12227) 1 192 (-71) := checked (by decide +kernel)
private theorem s12227x1_2 : Sum (candidate 12227) 193 184 (-1835) := checked (by decide +kernel)
private theorem s12227x0_2 : Sum (candidate 12227) 1 376 (-1906) := join (a:=1) (n:=192) (m:=184) (z:=(-71)) (w:=(-1835)) s12227x0_1 s12227x1_2
private theorem p12227x0_1 : Sum (page 12227) 0 32 75301 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12227x1_2 : Sum (page 12227) 32 32 (-60723) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12227x2_3 : Sum (page 12227) 64 32 (-77507) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12227x1_3 : Sum (page 12227) 32 64 (-138230) := join (a:=32) (n:=32) (m:=32) (z:=(-60723)) (w:=(-77507)) p12227x1_2 p12227x2_3
private theorem p12227x0_3 : Sum (page 12227) 0 96 (-62929) := join (a:=0) (n:=32) (m:=64) (z:=75301) (w:=(-138230)) p12227x0_1 p12227x1_3
private theorem p12227x3_4 : Sum (page 12227) 96 32 55010 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12227x4_5 : Sum (page 12227) 128 32 8153 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12227x3_5 : Sum (page 12227) 96 64 63163 := join (a:=96) (n:=32) (m:=32) (z:=55010) (w:=8153) p12227x3_4 p12227x4_5
private theorem p12227x5_6 : Sum (page 12227) 160 32 2578 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12227x6_7 : Sum (page 12227) 192 20 (-8425) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12227x5_7 : Sum (page 12227) 160 52 (-5847) := join (a:=160) (n:=32) (m:=20) (z:=2578) (w:=(-8425)) p12227x5_6 p12227x6_7
private theorem p12227x3_7 : Sum (page 12227) 96 116 57316 := join (a:=96) (n:=64) (m:=52) (z:=63163) (w:=(-5847)) p12227x3_5 p12227x5_7
private theorem p12227x0_7 : Sum (page 12227) 0 212 (-5613) := join (a:=0) (n:=96) (m:=116) (z:=(-62929)) (w:=57316) p12227x0_3 p12227x3_7
private theorem r12227 : Mixed 12227 12228 := rect_one (certify (K:=376) (blocks:=212) (s:=(-1906)) (t:=(-5613)) (by decide +kernel) s12227x0_2 p12227x0_7 (by decide +kernel))
private theorem g12227 : Mixed 12228 12239 := from_sparse (skip_interval (n:=11) (w:=0x80604028081a08288080e04) (by decide +kernel))
private theorem s12239x0_1 : Sum (candidate 12239) 1 192 (-36) := checked (by decide +kernel)
private theorem s12239x1_2 : Sum (candidate 12239) 193 184 (-1995) := checked (by decide +kernel)
private theorem s12239x0_2 : Sum (candidate 12239) 1 376 (-2031) := join (a:=1) (n:=192) (m:=184) (z:=(-36)) (w:=(-1995)) s12239x0_1 s12239x1_2
private theorem p12239x0_1 : Sum (page 12239) 0 32 75265 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12239x1_2 : Sum (page 12239) 32 32 (-60669) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12239x2_3 : Sum (page 12239) 64 32 (-77425) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12239x1_3 : Sum (page 12239) 32 64 (-138094) := join (a:=32) (n:=32) (m:=32) (z:=(-60669)) (w:=(-77425)) p12239x1_2 p12239x2_3
private theorem p12239x0_3 : Sum (page 12239) 0 96 (-62829) := join (a:=0) (n:=32) (m:=64) (z:=75265) (w:=(-138094)) p12239x0_1 p12239x1_3
private theorem p12239x3_4 : Sum (page 12239) 96 32 54941 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12239x4_5 : Sum (page 12239) 128 32 8132 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12239x3_5 : Sum (page 12239) 96 64 63073 := join (a:=96) (n:=32) (m:=32) (z:=54941) (w:=8132) p12239x3_4 p12239x4_5
private theorem p12239x5_6 : Sum (page 12239) 160 32 2632 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12239x6_7 : Sum (page 12239) 192 20 (-8364) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12239x5_7 : Sum (page 12239) 160 52 (-5732) := join (a:=160) (n:=32) (m:=20) (z:=2632) (w:=(-8364)) p12239x5_6 p12239x6_7
private theorem p12239x3_7 : Sum (page 12239) 96 116 57341 := join (a:=96) (n:=64) (m:=52) (z:=63073) (w:=(-5732)) p12239x3_5 p12239x5_7
private theorem p12239x0_7 : Sum (page 12239) 0 212 (-5488) := join (a:=0) (n:=96) (m:=116) (z:=(-62829)) (w:=57341) p12239x0_3 p12239x3_7
private theorem r12239 : Mixed 12239 12240 := rect_one (certify (K:=376) (blocks:=212) (s:=(-2031)) (t:=(-5488)) (by decide +kernel) s12239x0_2 p12239x0_7 (by decide +kernel))
private theorem g12239 : Mixed 12240 12241 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s12241x0_1 : Sum (candidate 12241) 1 192 (-130) := checked (by decide +kernel)
private theorem s12241x1_2 : Sum (candidate 12241) 193 184 (-1962) := checked (by decide +kernel)
private theorem s12241x0_2 : Sum (candidate 12241) 1 376 (-2092) := join (a:=1) (n:=192) (m:=184) (z:=(-130)) (w:=(-1962)) s12241x0_1 s12241x1_2
private theorem p12241x0_1 : Sum (page 12241) 0 32 75267 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12241x1_2 : Sum (page 12241) 32 32 (-60568) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12241x2_3 : Sum (page 12241) 64 32 (-77471) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12241x1_3 : Sum (page 12241) 32 64 (-138039) := join (a:=32) (n:=32) (m:=32) (z:=(-60568)) (w:=(-77471)) p12241x1_2 p12241x2_3
private theorem p12241x0_3 : Sum (page 12241) 0 96 (-62772) := join (a:=0) (n:=32) (m:=64) (z:=75267) (w:=(-138039)) p12241x0_1 p12241x1_3
private theorem p12241x3_4 : Sum (page 12241) 96 32 54980 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12241x4_5 : Sum (page 12241) 128 32 8103 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12241x3_5 : Sum (page 12241) 96 64 63083 := join (a:=96) (n:=32) (m:=32) (z:=54980) (w:=8103) p12241x3_4 p12241x4_5
private theorem p12241x5_6 : Sum (page 12241) 160 32 2667 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12241x6_7 : Sum (page 12241) 192 20 (-8405) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12241x5_7 : Sum (page 12241) 160 52 (-5738) := join (a:=160) (n:=32) (m:=20) (z:=2667) (w:=(-8405)) p12241x5_6 p12241x6_7
private theorem p12241x3_7 : Sum (page 12241) 96 116 57345 := join (a:=96) (n:=64) (m:=52) (z:=63083) (w:=(-5738)) p12241x3_5 p12241x5_7
private theorem p12241x0_7 : Sum (page 12241) 0 212 (-5427) := join (a:=0) (n:=96) (m:=116) (z:=(-62772)) (w:=57345) p12241x0_3 p12241x3_7
private theorem r12241 : Mixed 12241 12242 := rect_one (certify (K:=376) (blocks:=212) (s:=(-2092)) (t:=(-5427)) (by decide +kernel) s12241x0_2 p12241x0_7 (by decide +kernel))
private theorem g12241 : Mixed 12242 12251 := from_sparse (skip_interval (n:=9) (w:=0x2048204a02028100602) (by decide +kernel))
private theorem s12251x0_1 : Sum (candidate 12251) 1 192 20 := checked (by decide +kernel)
private theorem s12251x1_2 : Sum (candidate 12251) 193 184 (-1825) := checked (by decide +kernel)
private theorem s12251x0_2 : Sum (candidate 12251) 1 376 (-1805) := join (a:=1) (n:=192) (m:=184) (z:=20) (w:=(-1825)) s12251x0_1 s12251x1_2
private theorem p12251x0_1 : Sum (page 12251) 0 32 75178 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12251x1_2 : Sum (page 12251) 32 32 (-60605) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12251x2_3 : Sum (page 12251) 64 32 (-77439) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12251x1_3 : Sum (page 12251) 32 64 (-138044) := join (a:=32) (n:=32) (m:=32) (z:=(-60605)) (w:=(-77439)) p12251x1_2 p12251x2_3
private theorem p12251x0_3 : Sum (page 12251) 0 96 (-62866) := join (a:=0) (n:=32) (m:=64) (z:=75178) (w:=(-138044)) p12251x0_1 p12251x1_3
private theorem p12251x3_4 : Sum (page 12251) 96 32 54822 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12251x4_5 : Sum (page 12251) 128 32 8166 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12251x3_5 : Sum (page 12251) 96 64 62988 := join (a:=96) (n:=32) (m:=32) (z:=54822) (w:=8166) p12251x3_4 p12251x4_5
private theorem p12251x5_6 : Sum (page 12251) 160 32 2638 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12251x6_7 : Sum (page 12251) 192 20 (-8474) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12251x5_7 : Sum (page 12251) 160 52 (-5836) := join (a:=160) (n:=32) (m:=20) (z:=2638) (w:=(-8474)) p12251x5_6 p12251x6_7
private theorem p12251x3_7 : Sum (page 12251) 96 116 57152 := join (a:=96) (n:=64) (m:=52) (z:=62988) (w:=(-5836)) p12251x3_5 p12251x5_7
private theorem p12251x0_7 : Sum (page 12251) 0 212 (-5714) := join (a:=0) (n:=96) (m:=116) (z:=(-62866)) (w:=57152) p12251x0_3 p12251x3_7
private theorem r12251 : Mixed 12251 12252 := rect_one (certify (K:=376) (blocks:=212) (s:=(-1805)) (t:=(-5714)) (by decide +kernel) s12251x0_2 p12251x0_7 (by decide +kernel))
private theorem g12251 : Mixed 12252 12253 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s12253x0_1 : Sum (candidate 12253) 1 192 82 := checked (by decide +kernel)
private theorem s12253x1_2 : Sum (candidate 12253) 193 183 (-1987) := checked (by decide +kernel)
private theorem s12253x0_2 : Sum (candidate 12253) 1 375 (-1905) := join (a:=1) (n:=192) (m:=183) (z:=82) (w:=(-1987)) s12253x0_1 s12253x1_2
private theorem p12253x0_1 : Sum (page 12253) 0 32 75121 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12253x1_2 : Sum (page 12253) 32 32 (-60643) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12253x2_3 : Sum (page 12253) 64 32 (-77331) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12253x1_3 : Sum (page 12253) 32 64 (-137974) := join (a:=32) (n:=32) (m:=32) (z:=(-60643)) (w:=(-77331)) p12253x1_2 p12253x2_3
private theorem p12253x0_3 : Sum (page 12253) 0 96 (-62853) := join (a:=0) (n:=32) (m:=64) (z:=75121) (w:=(-137974)) p12253x0_1 p12253x1_3
private theorem p12253x3_4 : Sum (page 12253) 96 32 54896 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12253x4_5 : Sum (page 12253) 128 32 8221 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12253x3_5 : Sum (page 12253) 96 64 63117 := join (a:=96) (n:=32) (m:=32) (z:=54896) (w:=8221) p12253x3_4 p12253x4_5
private theorem p12253x5_6 : Sum (page 12253) 160 32 2612 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12253x6_7 : Sum (page 12253) 192 20 (-8470) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12253x5_7 : Sum (page 12253) 160 52 (-5858) := join (a:=160) (n:=32) (m:=20) (z:=2612) (w:=(-8470)) p12253x5_6 p12253x6_7
private theorem p12253x3_7 : Sum (page 12253) 96 116 57259 := join (a:=96) (n:=64) (m:=52) (z:=63117) (w:=(-5858)) p12253x3_5 p12253x5_7
private theorem p12253x0_7 : Sum (page 12253) 0 212 (-5594) := join (a:=0) (n:=96) (m:=116) (z:=(-62853)) (w:=57259) p12253x0_3 p12253x3_7
private theorem r12253 : Mixed 12253 12254 := rect_one (certify (K:=375) (blocks:=212) (s:=(-1905)) (t:=(-5594)) (by decide +kernel) s12253x0_2 p12253x0_7 (by decide +kernel))
private theorem g12253 : Mixed 12254 12263 := from_sparse (skip_interval (n:=9) (w:=0x2018101a02038800602) (by decide +kernel))
private theorem s12263x0_1 : Sum (candidate 12263) 1 192 (-21) := checked (by decide +kernel)
private theorem s12263x1_2 : Sum (candidate 12263) 193 183 (-2011) := checked (by decide +kernel)
private theorem s12263x0_2 : Sum (candidate 12263) 1 375 (-2032) := join (a:=1) (n:=192) (m:=183) (z:=(-21)) (w:=(-2011)) s12263x0_1 s12263x1_2
private theorem p12263x0_1 : Sum (page 12263) 0 32 75101 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12263x1_2 : Sum (page 12263) 32 32 (-60489) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12263x2_3 : Sum (page 12263) 64 32 (-77339) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12263x1_3 : Sum (page 12263) 32 64 (-137828) := join (a:=32) (n:=32) (m:=32) (z:=(-60489)) (w:=(-77339)) p12263x1_2 p12263x2_3
private theorem p12263x0_3 : Sum (page 12263) 0 96 (-62727) := join (a:=0) (n:=32) (m:=64) (z:=75101) (w:=(-137828)) p12263x0_1 p12263x1_3
private theorem p12263x3_4 : Sum (page 12263) 96 32 54846 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12263x4_5 : Sum (page 12263) 128 32 8080 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12263x3_5 : Sum (page 12263) 96 64 62926 := join (a:=96) (n:=32) (m:=32) (z:=54846) (w:=8080) p12263x3_4 p12263x4_5
private theorem p12263x5_6 : Sum (page 12263) 160 32 2714 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12263x6_7 : Sum (page 12263) 192 20 (-8380) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12263x5_7 : Sum (page 12263) 160 52 (-5666) := join (a:=160) (n:=32) (m:=20) (z:=2714) (w:=(-8380)) p12263x5_6 p12263x6_7
private theorem p12263x3_7 : Sum (page 12263) 96 116 57260 := join (a:=96) (n:=64) (m:=52) (z:=62926) (w:=(-5666)) p12263x3_5 p12263x5_7
private theorem p12263x0_7 : Sum (page 12263) 0 212 (-5467) := join (a:=0) (n:=96) (m:=116) (z:=(-62727)) (w:=57260) p12263x0_3 p12263x3_7
private theorem r12263 : Mixed 12263 12264 := rect_one (certify (K:=375) (blocks:=212) (s:=(-2032)) (t:=(-5467)) (by decide +kernel) s12263x0_2 p12263x0_7 (by decide +kernel))
private theorem g12263 : Mixed 12264 12269 := from_sparse (skip_interval (n:=5) (w:=0x4048080a08) (by decide +kernel))
private theorem s12269x0_1 : Sum (candidate 12269) 1 192 (-64) := checked (by decide +kernel)
private theorem s12269x1_2 : Sum (candidate 12269) 193 183 (-1907) := checked (by decide +kernel)
private theorem s12269x0_2 : Sum (candidate 12269) 1 375 (-1971) := join (a:=1) (n:=192) (m:=183) (z:=(-64)) (w:=(-1907)) s12269x0_1 s12269x1_2
private theorem p12269x0_1 : Sum (page 12269) 0 32 75026 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12269x1_2 : Sum (page 12269) 32 32 (-60509) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12269x2_3 : Sum (page 12269) 64 32 (-77207) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12269x1_3 : Sum (page 12269) 32 64 (-137716) := join (a:=32) (n:=32) (m:=32) (z:=(-60509)) (w:=(-77207)) p12269x1_2 p12269x2_3
private theorem p12269x0_3 : Sum (page 12269) 0 96 (-62690) := join (a:=0) (n:=32) (m:=64) (z:=75026) (w:=(-137716)) p12269x0_1 p12269x1_3
private theorem p12269x3_4 : Sum (page 12269) 96 32 54807 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12269x4_5 : Sum (page 12269) 128 32 8050 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12269x3_5 : Sum (page 12269) 96 64 62857 := join (a:=96) (n:=32) (m:=32) (z:=54807) (w:=8050) p12269x3_4 p12269x4_5
private theorem p12269x5_6 : Sum (page 12269) 160 32 2650 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12269x6_7 : Sum (page 12269) 192 20 (-8345) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12269x5_7 : Sum (page 12269) 160 52 (-5695) := join (a:=160) (n:=32) (m:=20) (z:=2650) (w:=(-8345)) p12269x5_6 p12269x6_7
private theorem p12269x3_7 : Sum (page 12269) 96 116 57162 := join (a:=96) (n:=64) (m:=52) (z:=62857) (w:=(-5695)) p12269x3_5 p12269x5_7
private theorem p12269x0_7 : Sum (page 12269) 0 212 (-5528) := join (a:=0) (n:=96) (m:=116) (z:=(-62690)) (w:=57162) p12269x0_3 p12269x3_7
private theorem r12269 : Mixed 12269 12270 := rect_one (certify (K:=375) (blocks:=212) (s:=(-1971)) (t:=(-5528)) (by decide +kernel) s12269x0_2 p12269x0_7 (by decide +kernel))
private theorem g12269 : Mixed 12270 12277 := from_sparse (skip_interval (n:=7) (w:=0x103202018400e02) (by decide +kernel))
private theorem s12277x0_1 : Sum (candidate 12277) 1 192 (-37) := checked (by decide +kernel)
private theorem s12277x1_2 : Sum (candidate 12277) 193 183 (-1925) := checked (by decide +kernel)
private theorem s12277x0_2 : Sum (candidate 12277) 1 375 (-1962) := join (a:=1) (n:=192) (m:=183) (z:=(-37)) (w:=(-1925)) s12277x0_1 s12277x1_2
private theorem p12277x0_1 : Sum (page 12277) 0 32 75036 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12277x1_2 : Sum (page 12277) 32 32 (-60494) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12277x2_3 : Sum (page 12277) 64 32 (-77257) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12277x1_3 : Sum (page 12277) 32 64 (-137751) := join (a:=32) (n:=32) (m:=32) (z:=(-60494)) (w:=(-77257)) p12277x1_2 p12277x2_3
private theorem p12277x0_3 : Sum (page 12277) 0 96 (-62715) := join (a:=0) (n:=32) (m:=64) (z:=75036) (w:=(-137751)) p12277x0_1 p12277x1_3
private theorem p12277x3_4 : Sum (page 12277) 96 32 54780 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12277x4_5 : Sum (page 12277) 128 32 8189 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12277x3_5 : Sum (page 12277) 96 64 62969 := join (a:=96) (n:=32) (m:=32) (z:=54780) (w:=8189) p12277x3_4 p12277x4_5
private theorem p12277x5_6 : Sum (page 12277) 160 32 2626 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12277x6_7 : Sum (page 12277) 192 20 (-8417) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12277x5_7 : Sum (page 12277) 160 52 (-5791) := join (a:=160) (n:=32) (m:=20) (z:=2626) (w:=(-8417)) p12277x5_6 p12277x6_7
private theorem p12277x3_7 : Sum (page 12277) 96 116 57178 := join (a:=96) (n:=64) (m:=52) (z:=62969) (w:=(-5791)) p12277x3_5 p12277x5_7
private theorem p12277x0_7 : Sum (page 12277) 0 212 (-5537) := join (a:=0) (n:=96) (m:=116) (z:=(-62715)) (w:=57178) p12277x0_3 p12277x3_7
private theorem r12277 : Mixed 12277 12278 := rect_one (certify (K:=375) (blocks:=212) (s:=(-1962)) (t:=(-5537)) (by decide +kernel) s12277x0_2 p12277x0_7 (by decide +kernel))
private theorem g12277 : Mixed 12278 12281 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s12281x0_1 : Sum (candidate 12281) 1 192 14 := checked (by decide +kernel)
private theorem s12281x1_2 : Sum (candidate 12281) 193 183 (-1985) := checked (by decide +kernel)
private theorem s12281x0_2 : Sum (candidate 12281) 1 375 (-1971) := join (a:=1) (n:=192) (m:=183) (z:=14) (w:=(-1985)) s12281x0_1 s12281x1_2
private theorem p12281x0_1 : Sum (page 12281) 0 32 75017 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12281x1_2 : Sum (page 12281) 32 32 (-60431) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12281x2_3 : Sum (page 12281) 64 32 (-77152) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12281x1_3 : Sum (page 12281) 32 64 (-137583) := join (a:=32) (n:=32) (m:=32) (z:=(-60431)) (w:=(-77152)) p12281x1_2 p12281x2_3
private theorem p12281x0_3 : Sum (page 12281) 0 96 (-62566) := join (a:=0) (n:=32) (m:=64) (z:=75017) (w:=(-137583)) p12281x0_1 p12281x1_3
private theorem p12281x3_4 : Sum (page 12281) 96 32 54706 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12281x4_5 : Sum (page 12281) 128 32 8183 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12281x3_5 : Sum (page 12281) 96 64 62889 := join (a:=96) (n:=32) (m:=32) (z:=54706) (w:=8183) p12281x3_4 p12281x4_5
private theorem p12281x5_6 : Sum (page 12281) 160 32 2594 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12281x6_7 : Sum (page 12281) 192 20 (-8445) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12281x5_7 : Sum (page 12281) 160 52 (-5851) := join (a:=160) (n:=32) (m:=20) (z:=2594) (w:=(-8445)) p12281x5_6 p12281x6_7
private theorem p12281x3_7 : Sum (page 12281) 96 116 57038 := join (a:=96) (n:=64) (m:=52) (z:=62889) (w:=(-5851)) p12281x3_5 p12281x5_7
private theorem p12281x0_7 : Sum (page 12281) 0 212 (-5528) := join (a:=0) (n:=96) (m:=116) (z:=(-62566)) (w:=57038) p12281x0_3 p12281x3_7
private theorem r12281 : Mixed 12281 12282 := rect_one (certify (K:=375) (blocks:=212) (s:=(-1971)) (t:=(-5528)) (by decide +kernel) s12281x0_2 p12281x0_7 (by decide +kernel))
private theorem g12281 : Mixed 12282 12289 := from_sparse (skip_interval (n:=7) (w:=0xc16020d8108e02) (by decide +kernel))
private theorem s12289x0_1 : Sum (candidate 12289) 1 192 50 := checked (by decide +kernel)
private theorem s12289x1_2 : Sum (candidate 12289) 193 182 (-1989) := checked (by decide +kernel)
private theorem s12289x0_2 : Sum (candidate 12289) 1 374 (-1939) := join (a:=1) (n:=192) (m:=182) (z:=50) (w:=(-1989)) s12289x0_1 s12289x1_2
private theorem p12289x0_1 : Sum (page 12289) 0 32 74927 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12289x1_2 : Sum (page 12289) 32 32 (-60385) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12289x2_3 : Sum (page 12289) 64 32 (-77145) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12289x1_3 : Sum (page 12289) 32 64 (-137530) := join (a:=32) (n:=32) (m:=32) (z:=(-60385)) (w:=(-77145)) p12289x1_2 p12289x2_3
private theorem p12289x0_3 : Sum (page 12289) 0 96 (-62603) := join (a:=0) (n:=32) (m:=64) (z:=74927) (w:=(-137530)) p12289x0_1 p12289x1_3
private theorem p12289x3_4 : Sum (page 12289) 96 32 54734 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12289x4_5 : Sum (page 12289) 128 32 8054 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12289x3_5 : Sum (page 12289) 96 64 62788 := join (a:=96) (n:=32) (m:=32) (z:=54734) (w:=8054) p12289x3_4 p12289x4_5
private theorem p12289x5_6 : Sum (page 12289) 160 32 2676 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12289x6_7 : Sum (page 12289) 192 20 (-8401) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12289x5_7 : Sum (page 12289) 160 52 (-5725) := join (a:=160) (n:=32) (m:=20) (z:=2676) (w:=(-8401)) p12289x5_6 p12289x6_7
private theorem p12289x3_7 : Sum (page 12289) 96 116 57063 := join (a:=96) (n:=64) (m:=52) (z:=62788) (w:=(-5725)) p12289x3_5 p12289x5_7
private theorem p12289x0_7 : Sum (page 12289) 0 212 (-5540) := join (a:=0) (n:=96) (m:=116) (z:=(-62603)) (w:=57063) p12289x0_3 p12289x3_7
private theorem r12289 : Mixed 12289 12290 := rect_one (certify (K:=374) (blocks:=212) (s:=(-1939)) (t:=(-5540)) (by decide +kernel) s12289x0_2 p12289x0_7 (by decide +kernel))
private theorem g12289 : Mixed 12290 12301 := from_sparse (skip_interval (n:=11) (w:=0x106202018200a02098100602) (by decide +kernel))
private theorem s12301x0_1 : Sum (candidate 12301) 1 192 116 := checked (by decide +kernel)
private theorem s12301x1_2 : Sum (candidate 12301) 193 182 (-2122) := checked (by decide +kernel)
private theorem s12301x0_2 : Sum (candidate 12301) 1 374 (-2006) := join (a:=1) (n:=192) (m:=182) (z:=116) (w:=(-2122)) s12301x0_1 s12301x1_2
private theorem p12301x0_1 : Sum (page 12301) 0 32 74889 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12301x1_2 : Sum (page 12301) 32 32 (-60374) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12301x2_3 : Sum (page 12301) 64 32 (-77103) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12301x1_3 : Sum (page 12301) 32 64 (-137477) := join (a:=32) (n:=32) (m:=32) (z:=(-60374)) (w:=(-77103)) p12301x1_2 p12301x2_3
private theorem p12301x0_3 : Sum (page 12301) 0 96 (-62588) := join (a:=0) (n:=32) (m:=64) (z:=74889) (w:=(-137477)) p12301x0_1 p12301x1_3
private theorem p12301x3_4 : Sum (page 12301) 96 32 54639 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12301x4_5 : Sum (page 12301) 128 32 8175 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12301x3_5 : Sum (page 12301) 96 64 62814 := join (a:=96) (n:=32) (m:=32) (z:=54639) (w:=8175) p12301x3_4 p12301x4_5
private theorem p12301x5_6 : Sum (page 12301) 160 32 2646 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12301x6_7 : Sum (page 12301) 192 20 (-8345) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12301x5_7 : Sum (page 12301) 160 52 (-5699) := join (a:=160) (n:=32) (m:=20) (z:=2646) (w:=(-8345)) p12301x5_6 p12301x6_7
private theorem p12301x3_7 : Sum (page 12301) 96 116 57115 := join (a:=96) (n:=64) (m:=52) (z:=62814) (w:=(-5699)) p12301x3_5 p12301x5_7
private theorem p12301x0_7 : Sum (page 12301) 0 212 (-5473) := join (a:=0) (n:=96) (m:=116) (z:=(-62588)) (w:=57115) p12301x0_3 p12301x3_7
private theorem r12301 : Mixed 12301 12302 := rect_one (certify (K:=374) (blocks:=212) (s:=(-2006)) (t:=(-5473)) (by decide +kernel) s12301x0_2 p12301x0_7 (by decide +kernel))
private theorem g12301 : Mixed 12302 12323 := from_sparse (skip_interval (n:=21) (w:=0x204880c202368100602038201a02018103e02028401202) (by decide +kernel))
private theorem s12323x0_1 : Sum (candidate 12323) 1 192 84 := checked (by decide +kernel)
private theorem s12323x1_2 : Sum (candidate 12323) 193 181 (-2230) := checked (by decide +kernel)
private theorem s12323x0_2 : Sum (candidate 12323) 1 373 (-2146) := join (a:=1) (n:=192) (m:=181) (z:=84) (w:=(-2230)) s12323x0_1 s12323x1_2
private theorem p12323x0_1 : Sum (page 12323) 0 32 74770 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12323x1_2 : Sum (page 12323) 32 32 (-60270) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12323x2_3 : Sum (page 12323) 64 32 (-76822) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12323x1_3 : Sum (page 12323) 32 64 (-137092) := join (a:=32) (n:=32) (m:=32) (z:=(-60270)) (w:=(-76822)) p12323x1_2 p12323x2_3
private theorem p12323x0_3 : Sum (page 12323) 0 96 (-62322) := join (a:=0) (n:=32) (m:=64) (z:=74770) (w:=(-137092)) p12323x0_1 p12323x1_3
private theorem p12323x3_4 : Sum (page 12323) 96 32 54631 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12323x4_5 : Sum (page 12323) 128 32 8132 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12323x3_5 : Sum (page 12323) 96 64 62763 := join (a:=96) (n:=32) (m:=32) (z:=54631) (w:=8132) p12323x3_4 p12323x4_5
private theorem p12323x5_6 : Sum (page 12323) 160 32 2614 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12323x6_7 : Sum (page 12323) 192 20 (-8368) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12323x5_7 : Sum (page 12323) 160 52 (-5754) := join (a:=160) (n:=32) (m:=20) (z:=2614) (w:=(-8368)) p12323x5_6 p12323x6_7
private theorem p12323x3_7 : Sum (page 12323) 96 116 57009 := join (a:=96) (n:=64) (m:=52) (z:=62763) (w:=(-5754)) p12323x3_5 p12323x5_7
private theorem p12323x0_7 : Sum (page 12323) 0 212 (-5313) := join (a:=0) (n:=96) (m:=116) (z:=(-62322)) (w:=57009) p12323x0_3 p12323x3_7
private theorem r12323 : Mixed 12323 12324 := rect_one (certify (K:=373) (blocks:=212) (s:=(-2146)) (t:=(-5313)) (by decide +kernel) s12323x0_2 p12323x0_7 (by decide +kernel))
private theorem g12323 : Mixed 12324 12329 := from_sparse (skip_interval (n:=5) (w:=0x8018083204) (by decide +kernel))
private theorem s12329x0_1 : Sum (candidate 12329) 1 192 48 := checked (by decide +kernel)
private theorem s12329x1_2 : Sum (candidate 12329) 193 181 (-2118) := checked (by decide +kernel)
private theorem s12329x0_2 : Sum (candidate 12329) 1 373 (-2070) := join (a:=1) (n:=192) (m:=181) (z:=48) (w:=(-2118)) s12329x0_1 s12329x1_2
private theorem p12329x0_1 : Sum (page 12329) 0 32 74716 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12329x1_2 : Sum (page 12329) 32 32 (-60200) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12329x2_3 : Sum (page 12329) 64 32 (-76951) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12329x1_3 : Sum (page 12329) 32 64 (-137151) := join (a:=32) (n:=32) (m:=32) (z:=(-60200)) (w:=(-76951)) p12329x1_2 p12329x2_3
private theorem p12329x0_3 : Sum (page 12329) 0 96 (-62435) := join (a:=0) (n:=32) (m:=64) (z:=74716) (w:=(-137151)) p12329x0_1 p12329x1_3
private theorem p12329x3_4 : Sum (page 12329) 96 32 54584 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12329x4_5 : Sum (page 12329) 128 32 8123 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12329x3_5 : Sum (page 12329) 96 64 62707 := join (a:=96) (n:=32) (m:=32) (z:=54584) (w:=8123) p12329x3_4 p12329x4_5
private theorem p12329x5_6 : Sum (page 12329) 160 32 2631 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12329x6_7 : Sum (page 12329) 192 20 (-8292) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12329x5_7 : Sum (page 12329) 160 52 (-5661) := join (a:=160) (n:=32) (m:=20) (z:=2631) (w:=(-8292)) p12329x5_6 p12329x6_7
private theorem p12329x3_7 : Sum (page 12329) 96 116 57046 := join (a:=96) (n:=64) (m:=52) (z:=62707) (w:=(-5661)) p12329x3_5 p12329x5_7
private theorem p12329x0_7 : Sum (page 12329) 0 212 (-5389) := join (a:=0) (n:=96) (m:=116) (z:=(-62435)) (w:=57046) p12329x0_3 p12329x3_7
private theorem r12329 : Mixed 12329 12330 := rect_one (certify (K:=373) (blocks:=212) (s:=(-2070)) (t:=(-5389)) (by decide +kernel) s12329x0_2 p12329x0_7 (by decide +kernel))
private theorem g12329 : Mixed 12330 12343 := from_sparse (skip_interval (n:=13) (w:=0x2038103602248400a02018101602) (by decide +kernel))
private theorem s12343x0_1 : Sum (candidate 12343) 1 192 87 := checked (by decide +kernel)
private theorem s12343x1_2 : Sum (candidate 12343) 193 182 (-2124) := checked (by decide +kernel)
private theorem s12343x0_2 : Sum (candidate 12343) 1 374 (-2037) := join (a:=1) (n:=192) (m:=182) (z:=87) (w:=(-2124)) s12343x0_1 s12343x1_2
private theorem p12343x0_1 : Sum (page 12343) 0 32 74627 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12343x1_2 : Sum (page 12343) 32 32 (-60103) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12343x2_3 : Sum (page 12343) 64 32 (-76796) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12343x1_3 : Sum (page 12343) 32 64 (-136899) := join (a:=32) (n:=32) (m:=32) (z:=(-60103)) (w:=(-76796)) p12343x1_2 p12343x2_3
private theorem p12343x0_3 : Sum (page 12343) 0 96 (-62272) := join (a:=0) (n:=32) (m:=64) (z:=74627) (w:=(-136899)) p12343x0_1 p12343x1_3
private theorem p12343x3_4 : Sum (page 12343) 96 32 54545 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12343x4_5 : Sum (page 12343) 128 32 8062 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12343x3_5 : Sum (page 12343) 96 64 62607 := join (a:=96) (n:=32) (m:=32) (z:=54545) (w:=8062) p12343x3_4 p12343x4_5
private theorem p12343x5_6 : Sum (page 12343) 160 32 2636 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12343x6_7 : Sum (page 12343) 192 19 (-10657) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12343x5_7 : Sum (page 12343) 160 51 (-8021) := join (a:=160) (n:=32) (m:=19) (z:=2636) (w:=(-10657)) p12343x5_6 p12343x6_7
private theorem p12343x3_7 : Sum (page 12343) 96 115 54586 := join (a:=96) (n:=64) (m:=51) (z:=62607) (w:=(-8021)) p12343x3_5 p12343x5_7
private theorem p12343x0_7 : Sum (page 12343) 0 211 (-7686) := join (a:=0) (n:=96) (m:=115) (z:=(-62272)) (w:=54586) p12343x0_3 p12343x3_7
private theorem r12343 : Mixed 12343 12344 := rect_one (certify (K:=374) (blocks:=211) (s:=(-2037)) (t:=(-7686)) (by decide +kernel) s12343x0_2 p12343x0_7 (by decide +kernel))
private theorem g12343 : Mixed 12344 12347 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s12347x0_1 : Sum (candidate 12347) 1 192 221 := checked (by decide +kernel)
private theorem s12347x1_2 : Sum (candidate 12347) 193 182 (-2233) := checked (by decide +kernel)
private theorem s12347x0_2 : Sum (candidate 12347) 1 374 (-2012) := join (a:=1) (n:=192) (m:=182) (z:=221) (w:=(-2233)) s12347x0_1 s12347x1_2
private theorem p12347x0_1 : Sum (page 12347) 0 32 74608 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12347x1_2 : Sum (page 12347) 32 32 (-60119) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12347x2_3 : Sum (page 12347) 64 32 (-76795) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12347x1_3 : Sum (page 12347) 32 64 (-136914) := join (a:=32) (n:=32) (m:=32) (z:=(-60119)) (w:=(-76795)) p12347x1_2 p12347x2_3
private theorem p12347x0_3 : Sum (page 12347) 0 96 (-62306) := join (a:=0) (n:=32) (m:=64) (z:=74608) (w:=(-136914)) p12347x0_1 p12347x1_3
private theorem p12347x3_4 : Sum (page 12347) 96 32 54494 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12347x4_5 : Sum (page 12347) 128 32 8145 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12347x3_5 : Sum (page 12347) 96 64 62639 := join (a:=96) (n:=32) (m:=32) (z:=54494) (w:=8145) p12347x3_4 p12347x4_5
private theorem p12347x5_6 : Sum (page 12347) 160 32 2617 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12347x6_7 : Sum (page 12347) 192 19 (-10661) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12347x5_7 : Sum (page 12347) 160 51 (-8044) := join (a:=160) (n:=32) (m:=19) (z:=2617) (w:=(-10661)) p12347x5_6 p12347x6_7
private theorem p12347x3_7 : Sum (page 12347) 96 115 54595 := join (a:=96) (n:=64) (m:=51) (z:=62639) (w:=(-8044)) p12347x3_5 p12347x5_7
private theorem p12347x0_7 : Sum (page 12347) 0 211 (-7711) := join (a:=0) (n:=96) (m:=115) (z:=(-62306)) (w:=54595) p12347x0_3 p12347x3_7
private theorem r12347 : Mixed 12347 12348 := rect_one (certify (K:=374) (blocks:=211) (s:=(-2012)) (t:=(-7711)) (by decide +kernel) s12347x0_2 p12347x0_7 (by decide +kernel))
private theorem g12347 : Mixed 12348 12373 := from_sparse (skip_interval (n:=25) (w:=0x42c8080610298080a04018085e08088081204028081640018086a04) (by decide +kernel))
private theorem s12373x0_1 : Sum (candidate 12373) 1 192 334 := checked (by decide +kernel)
private theorem s12373x1_2 : Sum (candidate 12373) 193 182 (-2331) := checked (by decide +kernel)
private theorem s12373x0_2 : Sum (candidate 12373) 1 374 (-1997) := join (a:=1) (n:=192) (m:=182) (z:=334) (w:=(-2331)) s12373x0_1 s12373x1_2
private theorem p12373x0_1 : Sum (page 12373) 0 32 74440 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12373x1_2 : Sum (page 12373) 32 32 (-59941) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12373x2_3 : Sum (page 12373) 64 32 (-76614) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12373x1_3 : Sum (page 12373) 32 64 (-136555) := join (a:=32) (n:=32) (m:=32) (z:=(-59941)) (w:=(-76614)) p12373x1_2 p12373x2_3
private theorem p12373x0_3 : Sum (page 12373) 0 96 (-62115) := join (a:=0) (n:=32) (m:=64) (z:=74440) (w:=(-136555)) p12373x0_1 p12373x1_3
private theorem p12373x3_4 : Sum (page 12373) 96 32 54394 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12373x4_5 : Sum (page 12373) 128 32 8055 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12373x3_5 : Sum (page 12373) 96 64 62449 := join (a:=96) (n:=32) (m:=32) (z:=54394) (w:=8055) p12373x3_4 p12373x4_5
private theorem p12373x5_6 : Sum (page 12373) 160 32 2568 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12373x6_7 : Sum (page 12373) 192 19 (-10628) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12373x5_7 : Sum (page 12373) 160 51 (-8060) := join (a:=160) (n:=32) (m:=19) (z:=2568) (w:=(-10628)) p12373x5_6 p12373x6_7
private theorem p12373x3_7 : Sum (page 12373) 96 115 54389 := join (a:=96) (n:=64) (m:=51) (z:=62449) (w:=(-8060)) p12373x3_5 p12373x5_7
private theorem p12373x0_7 : Sum (page 12373) 0 211 (-7726) := join (a:=0) (n:=96) (m:=115) (z:=(-62115)) (w:=54389) p12373x0_3 p12373x3_7
private theorem r12373 : Mixed 12373 12374 := rect_one (certify (K:=374) (blocks:=211) (s:=(-1997)) (t:=(-7726)) (by decide +kernel) s12373x0_2 p12373x0_7 (by decide +kernel))
private theorem g12373 : Mixed 12374 12377 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s12377x0_1 : Sum (candidate 12377) 1 192 181 := checked (by decide +kernel)
private theorem s12377x1_2 : Sum (candidate 12377) 193 181 (-2217) := checked (by decide +kernel)
private theorem s12377x0_2 : Sum (candidate 12377) 1 373 (-2036) := join (a:=1) (n:=192) (m:=181) (z:=181) (w:=(-2217)) s12377x0_1 s12377x1_2
private theorem p12377x0_1 : Sum (page 12377) 0 32 74396 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12377x1_2 : Sum (page 12377) 32 32 (-60029) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12377x2_3 : Sum (page 12377) 64 32 (-76548) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12377x1_3 : Sum (page 12377) 32 64 (-136577) := join (a:=32) (n:=32) (m:=32) (z:=(-60029)) (w:=(-76548)) p12377x1_2 p12377x2_3
private theorem p12377x0_3 : Sum (page 12377) 0 96 (-62181) := join (a:=0) (n:=32) (m:=64) (z:=74396) (w:=(-136577)) p12377x0_1 p12377x1_3
private theorem p12377x3_4 : Sum (page 12377) 96 32 54402 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12377x4_5 : Sum (page 12377) 128 32 8107 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12377x3_5 : Sum (page 12377) 96 64 62509 := join (a:=96) (n:=32) (m:=32) (z:=54402) (w:=8107) p12377x3_4 p12377x4_5
private theorem p12377x5_6 : Sum (page 12377) 160 32 2655 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12377x6_7 : Sum (page 12377) 192 19 (-10644) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12377x5_7 : Sum (page 12377) 160 51 (-7989) := join (a:=160) (n:=32) (m:=19) (z:=2655) (w:=(-10644)) p12377x5_6 p12377x6_7
private theorem p12377x3_7 : Sum (page 12377) 96 115 54520 := join (a:=96) (n:=64) (m:=51) (z:=62509) (w:=(-7989)) p12377x3_5 p12377x5_7
private theorem p12377x0_7 : Sum (page 12377) 0 211 (-7661) := join (a:=0) (n:=96) (m:=115) (z:=(-62181)) (w:=54520) p12377x0_3 p12377x3_7
private theorem r12377 : Mixed 12377 12378 := rect_one (certify (K:=373) (blocks:=211) (s:=(-2036)) (t:=(-7661)) (by decide +kernel) s12377x0_2 p12377x0_7 (by decide +kernel))
private theorem g12377 : Mixed 12378 12379 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s12379x0_1 : Sum (candidate 12379) 1 192 136 := checked (by decide +kernel)
private theorem s12379x1_2 : Sum (candidate 12379) 193 181 (-2210) := checked (by decide +kernel)
private theorem s12379x0_2 : Sum (candidate 12379) 1 373 (-2074) := join (a:=1) (n:=192) (m:=181) (z:=136) (w:=(-2210)) s12379x0_1 s12379x1_2
private theorem p12379x0_1 : Sum (page 12379) 0 32 74425 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12379x1_2 : Sum (page 12379) 32 32 (-59998) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12379x2_3 : Sum (page 12379) 64 32 (-76604) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12379x1_3 : Sum (page 12379) 32 64 (-136602) := join (a:=32) (n:=32) (m:=32) (z:=(-59998)) (w:=(-76604)) p12379x1_2 p12379x2_3
private theorem p12379x0_3 : Sum (page 12379) 0 96 (-62177) := join (a:=0) (n:=32) (m:=64) (z:=74425) (w:=(-136602)) p12379x0_1 p12379x1_3
private theorem p12379x3_4 : Sum (page 12379) 96 32 54370 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12379x4_5 : Sum (page 12379) 128 32 8118 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12379x3_5 : Sum (page 12379) 96 64 62488 := join (a:=96) (n:=32) (m:=32) (z:=54370) (w:=8118) p12379x3_4 p12379x4_5
private theorem p12379x5_6 : Sum (page 12379) 160 32 2664 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12379x6_7 : Sum (page 12379) 192 19 (-10598) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12379x5_7 : Sum (page 12379) 160 51 (-7934) := join (a:=160) (n:=32) (m:=19) (z:=2664) (w:=(-10598)) p12379x5_6 p12379x6_7
private theorem p12379x3_7 : Sum (page 12379) 96 115 54554 := join (a:=96) (n:=64) (m:=51) (z:=62488) (w:=(-7934)) p12379x3_5 p12379x5_7
private theorem p12379x0_7 : Sum (page 12379) 0 211 (-7623) := join (a:=0) (n:=96) (m:=115) (z:=(-62177)) (w:=54554) p12379x0_3 p12379x3_7
private theorem r12379 : Mixed 12379 12380 := rect_one (certify (K:=373) (blocks:=211) (s:=(-2074)) (t:=(-7623)) (by decide +kernel) s12379x0_2 p12379x0_7 (by decide +kernel))
private theorem g12379 : Mixed 12380 12391 := from_sparse (skip_interval (n:=11) (w:=0x81a04018080a20038080604) (by decide +kernel))
private theorem s12391x0_1 : Sum (candidate 12391) 1 192 247 := checked (by decide +kernel)
private theorem s12391x1_2 : Sum (candidate 12391) 193 181 (-2304) := checked (by decide +kernel)
private theorem s12391x0_2 : Sum (candidate 12391) 1 373 (-2057) := join (a:=1) (n:=192) (m:=181) (z:=247) (w:=(-2304)) s12391x0_1 s12391x1_2
private theorem p12391x0_1 : Sum (page 12391) 0 32 74360 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12391x1_2 : Sum (page 12391) 32 32 (-59852) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12391x2_3 : Sum (page 12391) 64 32 (-76554) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12391x1_3 : Sum (page 12391) 32 64 (-136406) := join (a:=32) (n:=32) (m:=32) (z:=(-59852)) (w:=(-76554)) p12391x1_2 p12391x2_3
private theorem p12391x0_3 : Sum (page 12391) 0 96 (-62046) := join (a:=0) (n:=32) (m:=64) (z:=74360) (w:=(-136406)) p12391x0_1 p12391x1_3
private theorem p12391x3_4 : Sum (page 12391) 96 32 54295 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12391x4_5 : Sum (page 12391) 128 32 8017 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12391x3_5 : Sum (page 12391) 96 64 62312 := join (a:=96) (n:=32) (m:=32) (z:=54295) (w:=8017) p12391x3_4 p12391x4_5
private theorem p12391x5_6 : Sum (page 12391) 160 32 2625 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12391x6_7 : Sum (page 12391) 192 19 (-10531) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12391x5_7 : Sum (page 12391) 160 51 (-7906) := join (a:=160) (n:=32) (m:=19) (z:=2625) (w:=(-10531)) p12391x5_6 p12391x6_7
private theorem p12391x3_7 : Sum (page 12391) 96 115 54406 := join (a:=96) (n:=64) (m:=51) (z:=62312) (w:=(-7906)) p12391x3_5 p12391x5_7
private theorem p12391x0_7 : Sum (page 12391) 0 211 (-7640) := join (a:=0) (n:=96) (m:=115) (z:=(-62046)) (w:=54406) p12391x0_3 p12391x3_7
private theorem r12391 : Mixed 12391 12392 := rect_one (certify (K:=373) (blocks:=211) (s:=(-2057)) (t:=(-7640)) (by decide +kernel) s12391x0_2 p12391x0_7 (by decide +kernel))
private theorem g12391 : Mixed 12392 12401 := from_sparse (skip_interval (n:=9) (w:=0x10018086204028082208) (by decide +kernel))
private theorem s12401x0_1 : Sum (candidate 12401) 1 192 353 := checked (by decide +kernel)
private theorem s12401x1_2 : Sum (candidate 12401) 193 181 (-2397) := checked (by decide +kernel)
private theorem s12401x0_2 : Sum (candidate 12401) 1 373 (-2044) := join (a:=1) (n:=192) (m:=181) (z:=353) (w:=(-2397)) s12401x0_1 s12401x1_2
private theorem p12401x0_1 : Sum (page 12401) 0 32 74318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12401x1_2 : Sum (page 12401) 32 32 (-59942) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12401x2_3 : Sum (page 12401) 64 32 (-76385) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12401x1_3 : Sum (page 12401) 32 64 (-136327) := join (a:=32) (n:=32) (m:=32) (z:=(-59942)) (w:=(-76385)) p12401x1_2 p12401x2_3
private theorem p12401x0_3 : Sum (page 12401) 0 96 (-62009) := join (a:=0) (n:=32) (m:=64) (z:=74318) (w:=(-136327)) p12401x0_1 p12401x1_3
private theorem p12401x3_4 : Sum (page 12401) 96 32 54202 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12401x4_5 : Sum (page 12401) 128 32 8079 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12401x3_5 : Sum (page 12401) 96 64 62281 := join (a:=96) (n:=32) (m:=32) (z:=54202) (w:=8079) p12401x3_4 p12401x4_5
private theorem p12401x5_6 : Sum (page 12401) 160 32 2585 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12401x6_7 : Sum (page 12401) 192 19 (-10510) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12401x5_7 : Sum (page 12401) 160 51 (-7925) := join (a:=160) (n:=32) (m:=19) (z:=2585) (w:=(-10510)) p12401x5_6 p12401x6_7
private theorem p12401x3_7 : Sum (page 12401) 96 115 54356 := join (a:=96) (n:=64) (m:=51) (z:=62281) (w:=(-7925)) p12401x3_5 p12401x5_7
private theorem p12401x0_7 : Sum (page 12401) 0 211 (-7653) := join (a:=0) (n:=96) (m:=115) (z:=(-62009)) (w:=54356) p12401x0_3 p12401x3_7
private theorem r12401 : Mixed 12401 12402 := rect_one (certify (K:=373) (blocks:=211) (s:=(-2044)) (t:=(-7653)) (by decide +kernel) s12401x0_2 p12401x0_7 (by decide +kernel))
private theorem g12401 : Mixed 12402 12409 := from_sparse (skip_interval (n:=7) (w:=0x202602018109e02) (by decide +kernel))
private theorem h0_1 : Mixed 11959 11960 := r11959
private theorem h1_2 : Mixed 11960 11969 := g11959
private theorem h2_3 : Mixed 11969 11970 := r11969
private theorem h1_3 : Mixed 11960 11970 := mixed_join (b:=11969) h1_2 h2_3
private theorem h0_3 : Mixed 11959 11970 := mixed_join (b:=11960) h0_1 h1_3
private theorem h3_4 : Mixed 11970 11971 := g11969
private theorem h4_5 : Mixed 11971 11972 := r11971
private theorem h5_6 : Mixed 11972 11981 := g11971
private theorem h4_6 : Mixed 11971 11981 := mixed_join (b:=11972) h4_5 h5_6
private theorem h3_6 : Mixed 11970 11981 := mixed_join (b:=11971) h3_4 h4_6
private theorem h0_6 : Mixed 11959 11981 := mixed_join (b:=11970) h0_3 h3_6
private theorem h6_7 : Mixed 11981 11982 := r11981
private theorem h7_8 : Mixed 11982 11987 := g11981
private theorem h8_9 : Mixed 11987 11988 := r11987
private theorem h7_9 : Mixed 11982 11988 := mixed_join (b:=11987) h7_8 h8_9
private theorem h6_9 : Mixed 11981 11988 := mixed_join (b:=11982) h6_7 h7_9
private theorem h9_10 : Mixed 11988 12007 := g11987
private theorem h10_11 : Mixed 12007 12008 := r12007
private theorem h11_12 : Mixed 12008 12011 := g12007
private theorem h10_12 : Mixed 12007 12011 := mixed_join (b:=12008) h10_11 h11_12
private theorem h9_12 : Mixed 11988 12011 := mixed_join (b:=12007) h9_10 h10_12
private theorem h6_12 : Mixed 11981 12011 := mixed_join (b:=11988) h6_9 h9_12
private theorem h0_12 : Mixed 11959 12011 := mixed_join (b:=11981) h0_6 h6_12
private theorem h12_13 : Mixed 12011 12012 := r12011
private theorem h13_14 : Mixed 12012 12037 := g12011
private theorem h14_15 : Mixed 12037 12038 := r12037
private theorem h13_15 : Mixed 12012 12038 := mixed_join (b:=12037) h13_14 h14_15
private theorem h12_15 : Mixed 12011 12038 := mixed_join (b:=12012) h12_13 h13_15
private theorem h15_16 : Mixed 12038 12041 := g12037
private theorem h16_17 : Mixed 12041 12042 := r12041
private theorem h17_18 : Mixed 12042 12043 := g12041
private theorem h16_18 : Mixed 12041 12043 := mixed_join (b:=12042) h16_17 h17_18
private theorem h15_18 : Mixed 12038 12043 := mixed_join (b:=12041) h15_16 h16_18
private theorem h12_18 : Mixed 12011 12043 := mixed_join (b:=12038) h12_15 h15_18
private theorem h18_19 : Mixed 12043 12044 := r12043
private theorem h19_20 : Mixed 12044 12049 := g12043
private theorem h20_21 : Mixed 12049 12050 := r12049
private theorem h19_21 : Mixed 12044 12050 := mixed_join (b:=12049) h19_20 h20_21
private theorem h18_21 : Mixed 12043 12050 := mixed_join (b:=12044) h18_19 h19_21
private theorem h21_22 : Mixed 12050 12071 := g12049
private theorem h22_23 : Mixed 12071 12072 := r12071
private theorem h23_24 : Mixed 12072 12073 := g12071
private theorem h22_24 : Mixed 12071 12073 := mixed_join (b:=12072) h22_23 h23_24
private theorem h21_24 : Mixed 12050 12073 := mixed_join (b:=12071) h21_22 h22_24
private theorem h18_24 : Mixed 12043 12073 := mixed_join (b:=12050) h18_21 h21_24
private theorem h12_24 : Mixed 12011 12073 := mixed_join (b:=12043) h12_18 h18_24
private theorem h0_24 : Mixed 11959 12073 := mixed_join (b:=12011) h0_12 h12_24
private theorem h24_25 : Mixed 12073 12074 := r12073
private theorem h25_26 : Mixed 12074 12097 := g12073
private theorem h26_27 : Mixed 12097 12098 := r12097
private theorem h25_27 : Mixed 12074 12098 := mixed_join (b:=12097) h25_26 h26_27
private theorem h24_27 : Mixed 12073 12098 := mixed_join (b:=12074) h24_25 h25_27
private theorem h27_28 : Mixed 12098 12101 := g12097
private theorem h28_29 : Mixed 12101 12102 := r12101
private theorem h29_30 : Mixed 12102 12107 := g12101
private theorem h28_30 : Mixed 12101 12107 := mixed_join (b:=12102) h28_29 h29_30
private theorem h27_30 : Mixed 12098 12107 := mixed_join (b:=12101) h27_28 h28_30
private theorem h24_30 : Mixed 12073 12107 := mixed_join (b:=12098) h24_27 h27_30
private theorem h30_31 : Mixed 12107 12108 := r12107
private theorem h31_32 : Mixed 12108 12109 := g12107
private theorem h32_33 : Mixed 12109 12110 := r12109
private theorem h31_33 : Mixed 12108 12110 := mixed_join (b:=12109) h31_32 h32_33
private theorem h30_33 : Mixed 12107 12110 := mixed_join (b:=12108) h30_31 h31_33
private theorem h33_34 : Mixed 12110 12113 := g12109
private theorem h34_35 : Mixed 12113 12114 := r12113
private theorem h35_36 : Mixed 12114 12119 := g12113
private theorem h34_36 : Mixed 12113 12119 := mixed_join (b:=12114) h34_35 h35_36
private theorem h33_36 : Mixed 12110 12119 := mixed_join (b:=12113) h33_34 h34_36
private theorem h30_36 : Mixed 12107 12119 := mixed_join (b:=12110) h30_33 h33_36
private theorem h24_36 : Mixed 12073 12119 := mixed_join (b:=12107) h24_30 h30_36
private theorem h36_37 : Mixed 12119 12120 := r12119
private theorem h37_38 : Mixed 12120 12143 := g12119
private theorem h38_39 : Mixed 12143 12144 := r12143
private theorem h37_39 : Mixed 12120 12144 := mixed_join (b:=12143) h37_38 h38_39
private theorem h36_39 : Mixed 12119 12144 := mixed_join (b:=12120) h36_37 h37_39
private theorem h39_40 : Mixed 12144 12149 := g12143
private theorem h40_41 : Mixed 12149 12150 := r12149
private theorem h41_42 : Mixed 12150 12157 := g12149
private theorem h40_42 : Mixed 12149 12157 := mixed_join (b:=12150) h40_41 h41_42
private theorem h39_42 : Mixed 12144 12157 := mixed_join (b:=12149) h39_40 h40_42
private theorem h36_42 : Mixed 12119 12157 := mixed_join (b:=12144) h36_39 h39_42
private theorem h42_43 : Mixed 12157 12158 := r12157
private theorem h43_44 : Mixed 12158 12161 := g12157
private theorem h44_45 : Mixed 12161 12162 := r12161
private theorem h43_45 : Mixed 12158 12162 := mixed_join (b:=12161) h43_44 h44_45
private theorem h42_45 : Mixed 12157 12162 := mixed_join (b:=12158) h42_43 h43_45
private theorem h45_46 : Mixed 12162 12163 := g12161
private theorem h46_47 : Mixed 12163 12164 := r12163
private theorem h47_48 : Mixed 12164 12167 := g12163
private theorem h46_48 : Mixed 12163 12167 := mixed_join (b:=12164) h46_47 h47_48
private theorem h45_48 : Mixed 12162 12167 := mixed_join (b:=12163) h45_46 h46_48
private theorem h42_48 : Mixed 12157 12167 := mixed_join (b:=12162) h42_45 h45_48
private theorem h36_48 : Mixed 12119 12167 := mixed_join (b:=12157) h36_42 h42_48
private theorem h24_48 : Mixed 12073 12167 := mixed_join (b:=12119) h24_36 h36_48
private theorem h0_48 : Mixed 11959 12167 := mixed_join (b:=12073) h0_24 h24_48
private theorem h48_49 : Mixed 12167 12168 := r12167
private theorem h49_50 : Mixed 12168 12197 := g12167
private theorem h50_51 : Mixed 12197 12198 := r12197
private theorem h49_51 : Mixed 12168 12198 := mixed_join (b:=12197) h49_50 h50_51
private theorem h48_51 : Mixed 12167 12198 := mixed_join (b:=12168) h48_49 h49_51
private theorem h51_52 : Mixed 12198 12203 := g12197
private theorem h52_53 : Mixed 12203 12204 := r12203
private theorem h53_54 : Mixed 12204 12211 := g12203
private theorem h52_54 : Mixed 12203 12211 := mixed_join (b:=12204) h52_53 h53_54
private theorem h51_54 : Mixed 12198 12211 := mixed_join (b:=12203) h51_52 h52_54
private theorem h48_54 : Mixed 12167 12211 := mixed_join (b:=12198) h48_51 h51_54
private theorem h54_55 : Mixed 12211 12212 := r12211
private theorem h55_56 : Mixed 12212 12227 := g12211
private theorem h56_57 : Mixed 12227 12228 := r12227
private theorem h55_57 : Mixed 12212 12228 := mixed_join (b:=12227) h55_56 h56_57
private theorem h54_57 : Mixed 12211 12228 := mixed_join (b:=12212) h54_55 h55_57
private theorem h57_58 : Mixed 12228 12239 := g12227
private theorem h58_59 : Mixed 12239 12240 := r12239
private theorem h59_60 : Mixed 12240 12241 := g12239
private theorem h58_60 : Mixed 12239 12241 := mixed_join (b:=12240) h58_59 h59_60
private theorem h57_60 : Mixed 12228 12241 := mixed_join (b:=12239) h57_58 h58_60
private theorem h54_60 : Mixed 12211 12241 := mixed_join (b:=12228) h54_57 h57_60
private theorem h48_60 : Mixed 12167 12241 := mixed_join (b:=12211) h48_54 h54_60
private theorem h60_61 : Mixed 12241 12242 := r12241
private theorem h61_62 : Mixed 12242 12251 := g12241
private theorem h62_63 : Mixed 12251 12252 := r12251
private theorem h61_63 : Mixed 12242 12252 := mixed_join (b:=12251) h61_62 h62_63
private theorem h60_63 : Mixed 12241 12252 := mixed_join (b:=12242) h60_61 h61_63
private theorem h63_64 : Mixed 12252 12253 := g12251
private theorem h64_65 : Mixed 12253 12254 := r12253
private theorem h65_66 : Mixed 12254 12263 := g12253
private theorem h64_66 : Mixed 12253 12263 := mixed_join (b:=12254) h64_65 h65_66
private theorem h63_66 : Mixed 12252 12263 := mixed_join (b:=12253) h63_64 h64_66
private theorem h60_66 : Mixed 12241 12263 := mixed_join (b:=12252) h60_63 h63_66
private theorem h66_67 : Mixed 12263 12264 := r12263
private theorem h67_68 : Mixed 12264 12269 := g12263
private theorem h68_69 : Mixed 12269 12270 := r12269
private theorem h67_69 : Mixed 12264 12270 := mixed_join (b:=12269) h67_68 h68_69
private theorem h66_69 : Mixed 12263 12270 := mixed_join (b:=12264) h66_67 h67_69
private theorem h69_70 : Mixed 12270 12277 := g12269
private theorem h70_71 : Mixed 12277 12278 := r12277
private theorem h71_72 : Mixed 12278 12281 := g12277
private theorem h70_72 : Mixed 12277 12281 := mixed_join (b:=12278) h70_71 h71_72
private theorem h69_72 : Mixed 12270 12281 := mixed_join (b:=12277) h69_70 h70_72
private theorem h66_72 : Mixed 12263 12281 := mixed_join (b:=12270) h66_69 h69_72
private theorem h60_72 : Mixed 12241 12281 := mixed_join (b:=12263) h60_66 h66_72
private theorem h48_72 : Mixed 12167 12281 := mixed_join (b:=12241) h48_60 h60_72
private theorem h72_73 : Mixed 12281 12282 := r12281
private theorem h73_74 : Mixed 12282 12289 := g12281
private theorem h74_75 : Mixed 12289 12290 := r12289
private theorem h73_75 : Mixed 12282 12290 := mixed_join (b:=12289) h73_74 h74_75
private theorem h72_75 : Mixed 12281 12290 := mixed_join (b:=12282) h72_73 h73_75
private theorem h75_76 : Mixed 12290 12301 := g12289
private theorem h76_77 : Mixed 12301 12302 := r12301
private theorem h77_78 : Mixed 12302 12323 := g12301
private theorem h76_78 : Mixed 12301 12323 := mixed_join (b:=12302) h76_77 h77_78
private theorem h75_78 : Mixed 12290 12323 := mixed_join (b:=12301) h75_76 h76_78
private theorem h72_78 : Mixed 12281 12323 := mixed_join (b:=12290) h72_75 h75_78
private theorem h78_79 : Mixed 12323 12324 := r12323
private theorem h79_80 : Mixed 12324 12329 := g12323
private theorem h80_81 : Mixed 12329 12330 := r12329
private theorem h79_81 : Mixed 12324 12330 := mixed_join (b:=12329) h79_80 h80_81
private theorem h78_81 : Mixed 12323 12330 := mixed_join (b:=12324) h78_79 h79_81
private theorem h81_82 : Mixed 12330 12343 := g12329
private theorem h82_83 : Mixed 12343 12344 := r12343
private theorem h83_84 : Mixed 12344 12347 := g12343
private theorem h82_84 : Mixed 12343 12347 := mixed_join (b:=12344) h82_83 h83_84
private theorem h81_84 : Mixed 12330 12347 := mixed_join (b:=12343) h81_82 h82_84
private theorem h78_84 : Mixed 12323 12347 := mixed_join (b:=12330) h78_81 h81_84
private theorem h72_84 : Mixed 12281 12347 := mixed_join (b:=12323) h72_78 h78_84
private theorem h84_85 : Mixed 12347 12348 := r12347
private theorem h85_86 : Mixed 12348 12373 := g12347
private theorem h86_87 : Mixed 12373 12374 := r12373
private theorem h85_87 : Mixed 12348 12374 := mixed_join (b:=12373) h85_86 h86_87
private theorem h84_87 : Mixed 12347 12374 := mixed_join (b:=12348) h84_85 h85_87
private theorem h87_88 : Mixed 12374 12377 := g12373
private theorem h88_89 : Mixed 12377 12378 := r12377
private theorem h89_90 : Mixed 12378 12379 := g12377
private theorem h88_90 : Mixed 12377 12379 := mixed_join (b:=12378) h88_89 h89_90
private theorem h87_90 : Mixed 12374 12379 := mixed_join (b:=12377) h87_88 h88_90
private theorem h84_90 : Mixed 12347 12379 := mixed_join (b:=12374) h84_87 h87_90
private theorem h90_91 : Mixed 12379 12380 := r12379
private theorem h91_92 : Mixed 12380 12391 := g12379
private theorem h92_93 : Mixed 12391 12392 := r12391
private theorem h91_93 : Mixed 12380 12392 := mixed_join (b:=12391) h91_92 h92_93
private theorem h90_93 : Mixed 12379 12392 := mixed_join (b:=12380) h90_91 h91_93
private theorem h93_94 : Mixed 12392 12401 := g12391
private theorem h94_95 : Mixed 12401 12402 := r12401
private theorem h95_96 : Mixed 12402 12409 := g12401
private theorem h94_96 : Mixed 12401 12409 := mixed_join (b:=12402) h94_95 h95_96
private theorem h93_96 : Mixed 12392 12409 := mixed_join (b:=12401) h93_94 h94_96
private theorem h90_96 : Mixed 12379 12409 := mixed_join (b:=12392) h90_93 h93_96
private theorem h84_96 : Mixed 12347 12409 := mixed_join (b:=12379) h84_90 h90_96
private theorem h72_96 : Mixed 12281 12409 := mixed_join (b:=12347) h72_84 h84_96
private theorem h48_96 : Mixed 12167 12409 := mixed_join (b:=12281) h48_72 h72_96
private theorem h0_96 : Mixed 11959 12409 := mixed_join (b:=12167) h0_48 h48_96
public theorem rows : Mixed 11959 12409 := h0_96
end ButheNumeric.Rect.RectGroup031
