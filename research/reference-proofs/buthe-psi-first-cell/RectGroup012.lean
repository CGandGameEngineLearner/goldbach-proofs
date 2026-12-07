module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup012
private theorem s3881x0_1 : Sum (candidate 3881) 1 192 (-631) := checked (by decide +kernel)
private theorem s3881x1_2 : Sum (candidate 3881) 193 192 2574 := checked (by decide +kernel)
private theorem s3881x0_2 : Sum (candidate 3881) 1 384 1943 := join (a:=1) (n:=192) (m:=192) (z:=(-631)) (w:=2574) s3881x0_1 s3881x1_2
private theorem s3881x2_3 : Sum (candidate 3881) 385 192 (-3102) := checked (by decide +kernel)
private theorem s3881x3_4 : Sum (candidate 3881) 577 91 5093 := checked (by decide +kernel)
private theorem s3881x2_4 : Sum (candidate 3881) 385 283 1991 := join (a:=385) (n:=192) (m:=91) (z:=(-3102)) (w:=5093) s3881x2_3 s3881x3_4
private theorem s3881x0_4 : Sum (candidate 3881) 1 667 3934 := join (a:=1) (n:=384) (m:=283) (z:=1943) (w:=1991) s3881x0_2 s3881x2_4
private theorem p3881x0_1 : Sum (page 3881) 0 32 237362 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3881x1_2 : Sum (page 3881) 32 32 (-191290) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3881x2_3 : Sum (page 3881) 64 32 (-244432) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3881x1_3 : Sum (page 3881) 32 64 (-435722) := join (a:=32) (n:=32) (m:=32) (z:=(-191290)) (w:=(-244432)) p3881x1_2 p3881x2_3
private theorem p3881x0_3 : Sum (page 3881) 0 96 (-198360) := join (a:=0) (n:=32) (m:=64) (z:=237362) (w:=(-435722)) p3881x0_1 p3881x1_3
private theorem p3881x3_4 : Sum (page 3881) 96 32 173413 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3881x4_5 : Sum (page 3881) 128 32 25734 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3881x5_6 : Sum (page 3881) 160 32 8417 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3881x4_6 : Sum (page 3881) 128 64 34151 := join (a:=128) (n:=32) (m:=32) (z:=25734) (w:=8417) p3881x4_5 p3881x5_6
private theorem p3881x3_6 : Sum (page 3881) 96 96 207564 := join (a:=96) (n:=32) (m:=64) (z:=173413) (w:=34151) p3881x3_4 p3881x4_6
private theorem p3881x0_6 : Sum (page 3881) 0 192 9204 := join (a:=0) (n:=96) (m:=96) (z:=(-198360)) (w:=207564) p3881x0_3 p3881x3_6
private theorem p3881x6_7 : Sum (page 3881) 192 32 (-112933) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3881x7_8 : Sum (page 3881) 224 32 124648 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3881x8_9 : Sum (page 3881) 256 32 101107 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3881x7_9 : Sum (page 3881) 224 64 225755 := join (a:=224) (n:=32) (m:=32) (z:=124648) (w:=101107) p3881x7_8 p3881x8_9
private theorem p3881x6_9 : Sum (page 3881) 192 96 112822 := join (a:=192) (n:=32) (m:=64) (z:=(-112933)) (w:=225755) p3881x6_7 p3881x7_9
private theorem p3881x9_10 : Sum (page 3881) 288 32 (-179334) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3881x10_11 : Sum (page 3881) 320 32 (-57906) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3881x11_12 : Sum (page 3881) 352 25 119285 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3881x10_12 : Sum (page 3881) 320 57 61379 := join (a:=320) (n:=32) (m:=25) (z:=(-57906)) (w:=119285) p3881x10_11 p3881x11_12
private theorem p3881x9_12 : Sum (page 3881) 288 89 (-117955) := join (a:=288) (n:=32) (m:=57) (z:=(-179334)) (w:=61379) p3881x9_10 p3881x10_12
private theorem p3881x6_12 : Sum (page 3881) 192 185 (-5133) := join (a:=192) (n:=96) (m:=89) (z:=112822) (w:=(-117955)) p3881x6_9 p3881x9_12
private theorem p3881x0_12 : Sum (page 3881) 0 377 4071 := join (a:=0) (n:=192) (m:=185) (z:=9204) (w:=(-5133)) p3881x0_6 p3881x6_12
private theorem r3881 : Mixed 3881 3882 := rect_one (certify (K:=667) (blocks:=377) (s:=3934) (t:=4071) (by decide +kernel) s3881x0_4 p3881x0_12 (by decide +kernel))
private theorem g3881 : Mixed 3882 3889 := from_sparse (skip_interval (n:=7) (w:=0x402e02018101602) (by decide +kernel))
private theorem s3889x0_1 : Sum (candidate 3889) 1 192 (-684) := checked (by decide +kernel)
private theorem s3889x1_2 : Sum (candidate 3889) 193 192 3154 := checked (by decide +kernel)
private theorem s3889x0_2 : Sum (candidate 3889) 1 384 2470 := join (a:=1) (n:=192) (m:=192) (z:=(-684)) (w:=3154) s3889x0_1 s3889x1_2
private theorem s3889x2_3 : Sum (candidate 3889) 385 192 (-3327) := checked (by decide +kernel)
private theorem s3889x3_4 : Sum (candidate 3889) 577 91 5094 := checked (by decide +kernel)
private theorem s3889x2_4 : Sum (candidate 3889) 385 283 1767 := join (a:=385) (n:=192) (m:=91) (z:=(-3327)) (w:=5094) s3889x2_3 s3889x3_4
private theorem s3889x0_4 : Sum (candidate 3889) 1 667 4237 := join (a:=1) (n:=384) (m:=283) (z:=2470) (w:=1767) s3889x0_2 s3889x2_4
private theorem p3889x0_1 : Sum (page 3889) 0 32 236901 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3889x1_2 : Sum (page 3889) 32 32 (-190893) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3889x2_3 : Sum (page 3889) 64 32 (-243839) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3889x1_3 : Sum (page 3889) 32 64 (-434732) := join (a:=32) (n:=32) (m:=32) (z:=(-190893)) (w:=(-243839)) p3889x1_2 p3889x2_3
private theorem p3889x0_3 : Sum (page 3889) 0 96 (-197831) := join (a:=0) (n:=32) (m:=64) (z:=236901) (w:=(-434732)) p3889x0_1 p3889x1_3
private theorem p3889x3_4 : Sum (page 3889) 96 32 172950 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3889x4_5 : Sum (page 3889) 128 32 25679 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3889x5_6 : Sum (page 3889) 160 32 8318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3889x4_6 : Sum (page 3889) 128 64 33997 := join (a:=128) (n:=32) (m:=32) (z:=25679) (w:=8318) p3889x4_5 p3889x5_6
private theorem p3889x3_6 : Sum (page 3889) 96 96 206947 := join (a:=96) (n:=32) (m:=64) (z:=172950) (w:=33997) p3889x3_4 p3889x4_6
private theorem p3889x0_6 : Sum (page 3889) 0 192 9116 := join (a:=0) (n:=96) (m:=96) (z:=(-197831)) (w:=206947) p3889x0_3 p3889x3_6
private theorem p3889x6_7 : Sum (page 3889) 192 32 (-112675) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3889x7_8 : Sum (page 3889) 224 32 124354 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3889x8_9 : Sum (page 3889) 256 32 100822 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3889x7_9 : Sum (page 3889) 224 64 225176 := join (a:=224) (n:=32) (m:=32) (z:=124354) (w:=100822) p3889x7_8 p3889x8_9
private theorem p3889x6_9 : Sum (page 3889) 192 96 112501 := join (a:=192) (n:=32) (m:=64) (z:=(-112675)) (w:=225176) p3889x6_7 p3889x7_9
private theorem p3889x9_10 : Sum (page 3889) 288 32 (-179103) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3889x10_11 : Sum (page 3889) 320 32 (-57804) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3889x11_12 : Sum (page 3889) 352 24 111721 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3889x10_12 : Sum (page 3889) 320 56 53917 := join (a:=320) (n:=32) (m:=24) (z:=(-57804)) (w:=111721) p3889x10_11 p3889x11_12
private theorem p3889x9_12 : Sum (page 3889) 288 88 (-125186) := join (a:=288) (n:=32) (m:=56) (z:=(-179103)) (w:=53917) p3889x9_10 p3889x10_12
private theorem p3889x6_12 : Sum (page 3889) 192 184 (-12685) := join (a:=192) (n:=96) (m:=88) (z:=112501) (w:=(-125186)) p3889x6_9 p3889x9_12
private theorem p3889x0_12 : Sum (page 3889) 0 376 (-3569) := join (a:=0) (n:=192) (m:=184) (z:=9116) (w:=(-12685)) p3889x0_6 p3889x6_12
private theorem r3889 : Mixed 3889 3890 := rect_one (certify (K:=667) (blocks:=376) (s:=4237) (t:=(-3569)) (by decide +kernel) s3889x0_4 p3889x0_12 (by decide +kernel))
private theorem g3889 : Mixed 3890 3907 := from_sparse (skip_interval (n:=17) (w:=0x2028f40602178100e02048200a02088100602) (by decide +kernel))
private theorem s3907x0_1 : Sum (candidate 3907) 1 192 (-842) := checked (by decide +kernel)
private theorem s3907x1_2 : Sum (candidate 3907) 193 192 3525 := checked (by decide +kernel)
private theorem s3907x0_2 : Sum (candidate 3907) 1 384 2683 := join (a:=1) (n:=192) (m:=192) (z:=(-842)) (w:=3525) s3907x0_1 s3907x1_2
private theorem s3907x2_3 : Sum (candidate 3907) 385 192 (-3841) := checked (by decide +kernel)
private theorem s3907x3_4 : Sum (candidate 3907) 577 90 5083 := checked (by decide +kernel)
private theorem s3907x2_4 : Sum (candidate 3907) 385 282 1242 := join (a:=385) (n:=192) (m:=90) (z:=(-3841)) (w:=5083) s3907x2_3 s3907x3_4
private theorem s3907x0_4 : Sum (candidate 3907) 1 666 3925 := join (a:=1) (n:=384) (m:=282) (z:=2683) (w:=1242) s3907x0_2 s3907x2_4
private theorem p3907x0_1 : Sum (page 3907) 0 32 235801 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3907x1_2 : Sum (page 3907) 32 32 (-190057) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3907x2_3 : Sum (page 3907) 64 32 (-242762) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3907x1_3 : Sum (page 3907) 32 64 (-432819) := join (a:=32) (n:=32) (m:=32) (z:=(-190057)) (w:=(-242762)) p3907x1_2 p3907x2_3
private theorem p3907x0_3 : Sum (page 3907) 0 96 (-197018) := join (a:=0) (n:=32) (m:=64) (z:=235801) (w:=(-432819)) p3907x0_1 p3907x1_3
private theorem p3907x3_4 : Sum (page 3907) 96 32 172137 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3907x4_5 : Sum (page 3907) 128 32 25536 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3907x5_6 : Sum (page 3907) 160 32 8370 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3907x4_6 : Sum (page 3907) 128 64 33906 := join (a:=128) (n:=32) (m:=32) (z:=25536) (w:=8370) p3907x4_5 p3907x5_6
private theorem p3907x3_6 : Sum (page 3907) 96 96 206043 := join (a:=96) (n:=32) (m:=64) (z:=172137) (w:=33906) p3907x3_4 p3907x4_6
private theorem p3907x0_6 : Sum (page 3907) 0 192 9025 := join (a:=0) (n:=96) (m:=96) (z:=(-197018)) (w:=206043) p3907x0_3 p3907x3_6
private theorem p3907x6_7 : Sum (page 3907) 192 32 (-112143) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3907x7_8 : Sum (page 3907) 224 32 123845 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3907x8_9 : Sum (page 3907) 256 32 100479 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3907x7_9 : Sum (page 3907) 224 64 224324 := join (a:=224) (n:=32) (m:=32) (z:=123845) (w:=100479) p3907x7_8 p3907x8_9
private theorem p3907x6_9 : Sum (page 3907) 192 96 112181 := join (a:=192) (n:=32) (m:=64) (z:=(-112143)) (w:=224324) p3907x6_7 p3907x7_9
private theorem p3907x9_10 : Sum (page 3907) 288 32 (-178239) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3907x10_11 : Sum (page 3907) 320 32 (-57424) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3907x11_12 : Sum (page 3907) 352 23 107203 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3907x10_12 : Sum (page 3907) 320 55 49779 := join (a:=320) (n:=32) (m:=23) (z:=(-57424)) (w:=107203) p3907x10_11 p3907x11_12
private theorem p3907x9_12 : Sum (page 3907) 288 87 (-128460) := join (a:=288) (n:=32) (m:=55) (z:=(-178239)) (w:=49779) p3907x9_10 p3907x10_12
private theorem p3907x6_12 : Sum (page 3907) 192 183 (-16279) := join (a:=192) (n:=96) (m:=87) (z:=112181) (w:=(-128460)) p3907x6_9 p3907x9_12
private theorem p3907x0_12 : Sum (page 3907) 0 375 (-7254) := join (a:=0) (n:=192) (m:=183) (z:=9025) (w:=(-16279)) p3907x0_6 p3907x6_12
private theorem r3907 : Mixed 3907 3908 := rect_one (certify (K:=666) (blocks:=375) (s:=3925) (t:=(-7254)) (by decide +kernel) s3907x0_4 p3907x0_12 (by decide +kernel))
private theorem g3907 : Mixed 3908 3911 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s3911x0_1 : Sum (candidate 3911) 1 192 (-763) := checked (by decide +kernel)
private theorem s3911x1_2 : Sum (candidate 3911) 193 192 3631 := checked (by decide +kernel)
private theorem s3911x0_2 : Sum (candidate 3911) 1 384 2868 := join (a:=1) (n:=192) (m:=192) (z:=(-763)) (w:=3631) s3911x0_1 s3911x1_2
private theorem s3911x2_3 : Sum (candidate 3911) 385 192 (-3918) := checked (by decide +kernel)
private theorem s3911x3_4 : Sum (candidate 3911) 577 89 5127 := checked (by decide +kernel)
private theorem s3911x2_4 : Sum (candidate 3911) 385 281 1209 := join (a:=385) (n:=192) (m:=89) (z:=(-3918)) (w:=5127) s3911x2_3 s3911x3_4
private theorem s3911x0_4 : Sum (candidate 3911) 1 665 4077 := join (a:=1) (n:=384) (m:=281) (z:=2868) (w:=1209) s3911x0_2 s3911x2_4
private theorem p3911x0_1 : Sum (page 3911) 0 32 235509 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3911x1_2 : Sum (page 3911) 32 32 (-189826) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3911x2_3 : Sum (page 3911) 64 32 (-242477) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3911x1_3 : Sum (page 3911) 32 64 (-432303) := join (a:=32) (n:=32) (m:=32) (z:=(-189826)) (w:=(-242477)) p3911x1_2 p3911x2_3
private theorem p3911x0_3 : Sum (page 3911) 0 96 (-196794) := join (a:=0) (n:=32) (m:=64) (z:=235509) (w:=(-432303)) p3911x0_1 p3911x1_3
private theorem p3911x3_4 : Sum (page 3911) 96 32 172003 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3911x4_5 : Sum (page 3911) 128 32 25537 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3911x5_6 : Sum (page 3911) 160 32 8218 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3911x4_6 : Sum (page 3911) 128 64 33755 := join (a:=128) (n:=32) (m:=32) (z:=25537) (w:=8218) p3911x4_5 p3911x5_6
private theorem p3911x3_6 : Sum (page 3911) 96 96 205758 := join (a:=96) (n:=32) (m:=64) (z:=172003) (w:=33755) p3911x3_4 p3911x4_6
private theorem p3911x0_6 : Sum (page 3911) 0 192 8964 := join (a:=0) (n:=96) (m:=96) (z:=(-196794)) (w:=205758) p3911x0_3 p3911x3_6
private theorem p3911x6_7 : Sum (page 3911) 192 32 (-112034) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3911x7_8 : Sum (page 3911) 224 32 123774 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3911x8_9 : Sum (page 3911) 256 32 100328 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3911x7_9 : Sum (page 3911) 224 64 224102 := join (a:=224) (n:=32) (m:=32) (z:=123774) (w:=100328) p3911x7_8 p3911x8_9
private theorem p3911x6_9 : Sum (page 3911) 192 96 112068 := join (a:=192) (n:=32) (m:=64) (z:=(-112034)) (w:=224102) p3911x6_7 p3911x7_9
private theorem p3911x9_10 : Sum (page 3911) 288 32 (-178072) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3911x10_11 : Sum (page 3911) 320 32 (-57393) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3911x11_12 : Sum (page 3911) 352 23 107032 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3911x10_12 : Sum (page 3911) 320 55 49639 := join (a:=320) (n:=32) (m:=23) (z:=(-57393)) (w:=107032) p3911x10_11 p3911x11_12
private theorem p3911x9_12 : Sum (page 3911) 288 87 (-128433) := join (a:=288) (n:=32) (m:=55) (z:=(-178072)) (w:=49639) p3911x9_10 p3911x10_12
private theorem p3911x6_12 : Sum (page 3911) 192 183 (-16365) := join (a:=192) (n:=96) (m:=87) (z:=112068) (w:=(-128433)) p3911x6_9 p3911x9_12
private theorem p3911x0_12 : Sum (page 3911) 0 375 (-7401) := join (a:=0) (n:=192) (m:=183) (z:=8964) (w:=(-16365)) p3911x0_6 p3911x6_12
private theorem r3911 : Mixed 3911 3912 := rect_one (certify (K:=665) (blocks:=375) (s:=4077) (t:=(-7401)) (by decide +kernel) s3911x0_4 p3911x0_12 (by decide +kernel))
private theorem g3911 : Mixed 3912 3917 := from_sparse (skip_interval (n:=5) (w:=0x40d8080e08) (by decide +kernel))
private theorem s3917x0_1 : Sum (candidate 3917) 1 192 (-258) := checked (by decide +kernel)
private theorem s3917x1_2 : Sum (candidate 3917) 193 192 3267 := checked (by decide +kernel)
private theorem s3917x0_2 : Sum (candidate 3917) 1 384 3009 := join (a:=1) (n:=192) (m:=192) (z:=(-258)) (w:=3267) s3917x0_1 s3917x1_2
private theorem s3917x2_3 : Sum (candidate 3917) 385 192 (-4093) := checked (by decide +kernel)
private theorem s3917x3_4 : Sum (candidate 3917) 577 88 5214 := checked (by decide +kernel)
private theorem s3917x2_4 : Sum (candidate 3917) 385 280 1121 := join (a:=385) (n:=192) (m:=88) (z:=(-4093)) (w:=5214) s3917x2_3 s3917x3_4
private theorem s3917x0_4 : Sum (candidate 3917) 1 664 4130 := join (a:=1) (n:=384) (m:=280) (z:=3009) (w:=1121) s3917x0_2 s3917x2_4
private theorem p3917x0_1 : Sum (page 3917) 0 32 235143 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3917x1_2 : Sum (page 3917) 32 32 (-189557) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3917x2_3 : Sum (page 3917) 64 32 (-242100) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3917x1_3 : Sum (page 3917) 32 64 (-431657) := join (a:=32) (n:=32) (m:=32) (z:=(-189557)) (w:=(-242100)) p3917x1_2 p3917x2_3
private theorem p3917x0_3 : Sum (page 3917) 0 96 (-196514) := join (a:=0) (n:=32) (m:=64) (z:=235143) (w:=(-431657)) p3917x0_1 p3917x1_3
private theorem p3917x3_4 : Sum (page 3917) 96 32 171770 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3917x4_5 : Sum (page 3917) 128 32 25519 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3917x5_6 : Sum (page 3917) 160 32 8281 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3917x4_6 : Sum (page 3917) 128 64 33800 := join (a:=128) (n:=32) (m:=32) (z:=25519) (w:=8281) p3917x4_5 p3917x5_6
private theorem p3917x3_6 : Sum (page 3917) 96 96 205570 := join (a:=96) (n:=32) (m:=64) (z:=171770) (w:=33800) p3917x3_4 p3917x4_6
private theorem p3917x0_6 : Sum (page 3917) 0 192 9056 := join (a:=0) (n:=96) (m:=96) (z:=(-196514)) (w:=205570) p3917x0_3 p3917x3_6
private theorem p3917x6_7 : Sum (page 3917) 192 32 (-111758) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3917x7_8 : Sum (page 3917) 224 32 123400 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3917x8_9 : Sum (page 3917) 256 32 100208 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3917x7_9 : Sum (page 3917) 224 64 223608 := join (a:=224) (n:=32) (m:=32) (z:=123400) (w:=100208) p3917x7_8 p3917x8_9
private theorem p3917x6_9 : Sum (page 3917) 192 96 111850 := join (a:=192) (n:=32) (m:=64) (z:=(-111758)) (w:=223608) p3917x6_7 p3917x7_9
private theorem p3917x9_10 : Sum (page 3917) 288 32 (-177847) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3917x10_11 : Sum (page 3917) 320 32 (-57371) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3917x11_12 : Sum (page 3917) 352 23 106863 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3917x10_12 : Sum (page 3917) 320 55 49492 := join (a:=320) (n:=32) (m:=23) (z:=(-57371)) (w:=106863) p3917x10_11 p3917x11_12
private theorem p3917x9_12 : Sum (page 3917) 288 87 (-128355) := join (a:=288) (n:=32) (m:=55) (z:=(-177847)) (w:=49492) p3917x9_10 p3917x10_12
private theorem p3917x6_12 : Sum (page 3917) 192 183 (-16505) := join (a:=192) (n:=96) (m:=87) (z:=111850) (w:=(-128355)) p3917x6_9 p3917x9_12
private theorem p3917x0_12 : Sum (page 3917) 0 375 (-7449) := join (a:=0) (n:=192) (m:=183) (z:=9056) (w:=(-16505)) p3917x0_6 p3917x6_12
private theorem r3917 : Mixed 3917 3918 := rect_one (certify (K:=664) (blocks:=375) (s:=4130) (t:=(-7449)) (by decide +kernel) s3917x0_4 p3917x0_12 (by decide +kernel))
private theorem g3917 : Mixed 3918 3919 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s3919x0_1 : Sum (candidate 3919) 1 192 (-678) := checked (by decide +kernel)
private theorem s3919x1_2 : Sum (candidate 3919) 193 192 3703 := checked (by decide +kernel)
private theorem s3919x0_2 : Sum (candidate 3919) 1 384 3025 := join (a:=1) (n:=192) (m:=192) (z:=(-678)) (w:=3703) s3919x0_1 s3919x1_2
private theorem s3919x2_3 : Sum (candidate 3919) 385 192 (-4124) := checked (by decide +kernel)
private theorem s3919x3_4 : Sum (candidate 3919) 577 88 5127 := checked (by decide +kernel)
private theorem s3919x2_4 : Sum (candidate 3919) 385 280 1003 := join (a:=385) (n:=192) (m:=88) (z:=(-4124)) (w:=5127) s3919x2_3 s3919x3_4
private theorem s3919x0_4 : Sum (candidate 3919) 1 664 4028 := join (a:=1) (n:=384) (m:=280) (z:=3025) (w:=1003) s3919x0_2 s3919x2_4
private theorem p3919x0_1 : Sum (page 3919) 0 32 235095 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3919x1_2 : Sum (page 3919) 32 32 (-189464) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3919x2_3 : Sum (page 3919) 64 32 (-242053) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3919x1_3 : Sum (page 3919) 32 64 (-431517) := join (a:=32) (n:=32) (m:=32) (z:=(-189464)) (w:=(-242053)) p3919x1_2 p3919x2_3
private theorem p3919x0_3 : Sum (page 3919) 0 96 (-196422) := join (a:=0) (n:=32) (m:=64) (z:=235095) (w:=(-431517)) p3919x0_1 p3919x1_3
private theorem p3919x3_4 : Sum (page 3919) 96 32 171779 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3919x4_5 : Sum (page 3919) 128 32 25459 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3919x5_6 : Sum (page 3919) 160 32 8285 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3919x4_6 : Sum (page 3919) 128 64 33744 := join (a:=128) (n:=32) (m:=32) (z:=25459) (w:=8285) p3919x4_5 p3919x5_6
private theorem p3919x3_6 : Sum (page 3919) 96 96 205523 := join (a:=96) (n:=32) (m:=64) (z:=171779) (w:=33744) p3919x3_4 p3919x4_6
private theorem p3919x0_6 : Sum (page 3919) 0 192 9101 := join (a:=0) (n:=96) (m:=96) (z:=(-196422)) (w:=205523) p3919x0_3 p3919x3_6
private theorem p3919x6_7 : Sum (page 3919) 192 32 (-111819) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3919x7_8 : Sum (page 3919) 224 32 123416 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3919x8_9 : Sum (page 3919) 256 32 100137 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3919x7_9 : Sum (page 3919) 224 64 223553 := join (a:=224) (n:=32) (m:=32) (z:=123416) (w:=100137) p3919x7_8 p3919x8_9
private theorem p3919x6_9 : Sum (page 3919) 192 96 111734 := join (a:=192) (n:=32) (m:=64) (z:=(-111819)) (w:=223553) p3919x6_7 p3919x7_9
private theorem p3919x9_10 : Sum (page 3919) 288 32 (-177735) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3919x10_11 : Sum (page 3919) 320 32 (-57360) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3919x11_12 : Sum (page 3919) 352 23 106913 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3919x10_12 : Sum (page 3919) 320 55 49553 := join (a:=320) (n:=32) (m:=23) (z:=(-57360)) (w:=106913) p3919x10_11 p3919x11_12
private theorem p3919x9_12 : Sum (page 3919) 288 87 (-128182) := join (a:=288) (n:=32) (m:=55) (z:=(-177735)) (w:=49553) p3919x9_10 p3919x10_12
private theorem p3919x6_12 : Sum (page 3919) 192 183 (-16448) := join (a:=192) (n:=96) (m:=87) (z:=111734) (w:=(-128182)) p3919x6_9 p3919x9_12
private theorem p3919x0_12 : Sum (page 3919) 0 375 (-7347) := join (a:=0) (n:=192) (m:=183) (z:=9101) (w:=(-16448)) p3919x0_6 p3919x6_12
private theorem r3919 : Mixed 3919 3920 := rect_one (certify (K:=664) (blocks:=375) (s:=4028) (t:=(-7347)) (by decide +kernel) s3919x0_4 p3919x0_12 (by decide +kernel))
private theorem g3919 : Mixed 3920 3923 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s3923x0_1 : Sum (candidate 3923) 1 192 (-1113) := checked (by decide +kernel)
private theorem s3923x1_2 : Sum (candidate 3923) 193 192 4054 := checked (by decide +kernel)
private theorem s3923x0_2 : Sum (candidate 3923) 1 384 2941 := join (a:=1) (n:=192) (m:=192) (z:=(-1113)) (w:=4054) s3923x0_1 s3923x1_2
private theorem s3923x2_3 : Sum (candidate 3923) 385 192 (-4066) := checked (by decide +kernel)
private theorem s3923x3_4 : Sum (candidate 3923) 577 87 5205 := checked (by decide +kernel)
private theorem s3923x2_4 : Sum (candidate 3923) 385 279 1139 := join (a:=385) (n:=192) (m:=87) (z:=(-4066)) (w:=5205) s3923x2_3 s3923x3_4
private theorem s3923x0_4 : Sum (candidate 3923) 1 663 4080 := join (a:=1) (n:=384) (m:=279) (z:=2941) (w:=1139) s3923x0_2 s3923x2_4
private theorem p3923x0_1 : Sum (page 3923) 0 32 234752 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3923x1_2 : Sum (page 3923) 32 32 (-189223) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3923x2_3 : Sum (page 3923) 64 32 (-241781) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3923x1_3 : Sum (page 3923) 32 64 (-431004) := join (a:=32) (n:=32) (m:=32) (z:=(-189223)) (w:=(-241781)) p3923x1_2 p3923x2_3
private theorem p3923x0_3 : Sum (page 3923) 0 96 (-196252) := join (a:=0) (n:=32) (m:=64) (z:=234752) (w:=(-431004)) p3923x0_1 p3923x1_3
private theorem p3923x3_4 : Sum (page 3923) 96 32 171516 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3923x4_5 : Sum (page 3923) 128 32 25481 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3923x5_6 : Sum (page 3923) 160 32 8298 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3923x4_6 : Sum (page 3923) 128 64 33779 := join (a:=128) (n:=32) (m:=32) (z:=25481) (w:=8298) p3923x4_5 p3923x5_6
private theorem p3923x3_6 : Sum (page 3923) 96 96 205295 := join (a:=96) (n:=32) (m:=64) (z:=171516) (w:=33779) p3923x3_4 p3923x4_6
private theorem p3923x0_6 : Sum (page 3923) 0 192 9043 := join (a:=0) (n:=96) (m:=96) (z:=(-196252)) (w:=205295) p3923x0_3 p3923x3_6
private theorem p3923x6_7 : Sum (page 3923) 192 32 (-111614) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3923x7_8 : Sum (page 3923) 224 32 123260 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3923x8_9 : Sum (page 3923) 256 32 100064 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3923x7_9 : Sum (page 3923) 224 64 223324 := join (a:=224) (n:=32) (m:=32) (z:=123260) (w:=100064) p3923x7_8 p3923x8_9
private theorem p3923x6_9 : Sum (page 3923) 192 96 111710 := join (a:=192) (n:=32) (m:=64) (z:=(-111614)) (w:=223324) p3923x6_7 p3923x7_9
private theorem p3923x9_10 : Sum (page 3923) 288 32 (-177610) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3923x10_11 : Sum (page 3923) 320 32 (-57224) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3923x11_12 : Sum (page 3923) 352 23 106687 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3923x10_12 : Sum (page 3923) 320 55 49463 := join (a:=320) (n:=32) (m:=23) (z:=(-57224)) (w:=106687) p3923x10_11 p3923x11_12
private theorem p3923x9_12 : Sum (page 3923) 288 87 (-128147) := join (a:=288) (n:=32) (m:=55) (z:=(-177610)) (w:=49463) p3923x9_10 p3923x10_12
private theorem p3923x6_12 : Sum (page 3923) 192 183 (-16437) := join (a:=192) (n:=96) (m:=87) (z:=111710) (w:=(-128147)) p3923x6_9 p3923x9_12
private theorem p3923x0_12 : Sum (page 3923) 0 375 (-7394) := join (a:=0) (n:=192) (m:=183) (z:=9043) (w:=(-16437)) p3923x0_6 p3923x6_12
private theorem r3923 : Mixed 3923 3924 := rect_one (certify (K:=663) (blocks:=375) (s:=4080) (t:=(-7394)) (by decide +kernel) s3923x0_4 p3923x0_12 (by decide +kernel))
private theorem g3923 : Mixed 3924 3929 := from_sparse (skip_interval (n:=5) (w:=0x8018083204) (by decide +kernel))
private theorem s3929x0_1 : Sum (candidate 3929) 1 192 (-567) := checked (by decide +kernel)
private theorem s3929x1_2 : Sum (candidate 3929) 193 192 3814 := checked (by decide +kernel)
private theorem s3929x0_2 : Sum (candidate 3929) 1 384 3247 := join (a:=1) (n:=192) (m:=192) (z:=(-567)) (w:=3814) s3929x0_1 s3929x1_2
private theorem s3929x2_3 : Sum (candidate 3929) 385 192 (-4185) := checked (by decide +kernel)
private theorem s3929x3_4 : Sum (candidate 3929) 577 88 5223 := checked (by decide +kernel)
private theorem s3929x2_4 : Sum (candidate 3929) 385 280 1038 := join (a:=385) (n:=192) (m:=88) (z:=(-4185)) (w:=5223) s3929x2_3 s3929x3_4
private theorem s3929x0_4 : Sum (candidate 3929) 1 664 4285 := join (a:=1) (n:=384) (m:=280) (z:=3247) (w:=1038) s3929x0_2 s3929x2_4
private theorem p3929x0_1 : Sum (page 3929) 0 32 234379 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3929x1_2 : Sum (page 3929) 32 32 (-188933) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3929x2_3 : Sum (page 3929) 64 32 (-241421) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3929x1_3 : Sum (page 3929) 32 64 (-430354) := join (a:=32) (n:=32) (m:=32) (z:=(-188933)) (w:=(-241421)) p3929x1_2 p3929x2_3
private theorem p3929x0_3 : Sum (page 3929) 0 96 (-195975) := join (a:=0) (n:=32) (m:=64) (z:=234379) (w:=(-430354)) p3929x0_1 p3929x1_3
private theorem p3929x3_4 : Sum (page 3929) 96 32 171257 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3929x4_5 : Sum (page 3929) 128 32 25457 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3929x5_6 : Sum (page 3929) 160 32 8218 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3929x4_6 : Sum (page 3929) 128 64 33675 := join (a:=128) (n:=32) (m:=32) (z:=25457) (w:=8218) p3929x4_5 p3929x5_6
private theorem p3929x3_6 : Sum (page 3929) 96 96 204932 := join (a:=96) (n:=32) (m:=64) (z:=171257) (w:=33675) p3929x3_4 p3929x4_6
private theorem p3929x0_6 : Sum (page 3929) 0 192 8957 := join (a:=0) (n:=96) (m:=96) (z:=(-195975)) (w:=204932) p3929x0_3 p3929x3_6
private theorem p3929x6_7 : Sum (page 3929) 192 32 (-111559) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3929x7_8 : Sum (page 3929) 224 32 123055 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3929x8_9 : Sum (page 3929) 256 32 99828 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3929x7_9 : Sum (page 3929) 224 64 222883 := join (a:=224) (n:=32) (m:=32) (z:=123055) (w:=99828) p3929x7_8 p3929x8_9
private theorem p3929x6_9 : Sum (page 3929) 192 96 111324 := join (a:=192) (n:=32) (m:=64) (z:=(-111559)) (w:=222883) p3929x6_7 p3929x7_9
private theorem p3929x9_10 : Sum (page 3929) 288 32 (-177282) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3929x10_11 : Sum (page 3929) 320 32 (-57155) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3929x11_12 : Sum (page 3929) 352 22 119832 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3929x10_12 : Sum (page 3929) 320 54 62677 := join (a:=320) (n:=32) (m:=22) (z:=(-57155)) (w:=119832) p3929x10_11 p3929x11_12
private theorem p3929x9_12 : Sum (page 3929) 288 86 (-114605) := join (a:=288) (n:=32) (m:=54) (z:=(-177282)) (w:=62677) p3929x9_10 p3929x10_12
private theorem p3929x6_12 : Sum (page 3929) 192 182 (-3281) := join (a:=192) (n:=96) (m:=86) (z:=111324) (w:=(-114605)) p3929x6_9 p3929x9_12
private theorem p3929x0_12 : Sum (page 3929) 0 374 5676 := join (a:=0) (n:=192) (m:=182) (z:=8957) (w:=(-3281)) p3929x0_6 p3929x6_12
private theorem r3929 : Mixed 3929 3930 := rect_one (certify (K:=664) (blocks:=374) (s:=4285) (t:=5676) (by decide +kernel) s3929x0_4 p3929x0_12 (by decide +kernel))
private theorem g3929 : Mixed 3930 3931 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s3931x0_1 : Sum (candidate 3931) 1 192 (-612) := checked (by decide +kernel)
private theorem s3931x1_2 : Sum (candidate 3931) 193 192 3602 := checked (by decide +kernel)
private theorem s3931x0_2 : Sum (candidate 3931) 1 384 2990 := join (a:=1) (n:=192) (m:=192) (z:=(-612)) (w:=3602) s3931x0_1 s3931x1_2
private theorem s3931x2_3 : Sum (candidate 3931) 385 192 (-4160) := checked (by decide +kernel)
private theorem s3931x3_4 : Sum (candidate 3931) 577 88 5166 := checked (by decide +kernel)
private theorem s3931x2_4 : Sum (candidate 3931) 385 280 1006 := join (a:=385) (n:=192) (m:=88) (z:=(-4160)) (w:=5166) s3931x2_3 s3931x3_4
private theorem s3931x0_4 : Sum (candidate 3931) 1 664 3996 := join (a:=1) (n:=384) (m:=280) (z:=2990) (w:=1006) s3931x0_2 s3931x2_4
private theorem p3931x0_1 : Sum (page 3931) 0 32 234290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3931x1_2 : Sum (page 3931) 32 32 (-188875) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3931x2_3 : Sum (page 3931) 64 32 (-241229) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3931x1_3 : Sum (page 3931) 32 64 (-430104) := join (a:=32) (n:=32) (m:=32) (z:=(-188875)) (w:=(-241229)) p3931x1_2 p3931x2_3
private theorem p3931x0_3 : Sum (page 3931) 0 96 (-195814) := join (a:=0) (n:=32) (m:=64) (z:=234290) (w:=(-430104)) p3931x0_1 p3931x1_3
private theorem p3931x3_4 : Sum (page 3931) 96 32 171188 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3931x4_5 : Sum (page 3931) 128 32 25407 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3931x5_6 : Sum (page 3931) 160 32 8256 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3931x4_6 : Sum (page 3931) 128 64 33663 := join (a:=128) (n:=32) (m:=32) (z:=25407) (w:=8256) p3931x4_5 p3931x5_6
private theorem p3931x3_6 : Sum (page 3931) 96 96 204851 := join (a:=96) (n:=32) (m:=64) (z:=171188) (w:=33663) p3931x3_4 p3931x4_6
private theorem p3931x0_6 : Sum (page 3931) 0 192 9037 := join (a:=0) (n:=96) (m:=96) (z:=(-195814)) (w:=204851) p3931x0_3 p3931x3_6
private theorem p3931x6_7 : Sum (page 3931) 192 32 (-111486) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3931x7_8 : Sum (page 3931) 224 32 122974 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3931x8_9 : Sum (page 3931) 256 32 99870 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3931x7_9 : Sum (page 3931) 224 64 222844 := join (a:=224) (n:=32) (m:=32) (z:=122974) (w:=99870) p3931x7_8 p3931x8_9
private theorem p3931x6_9 : Sum (page 3931) 192 96 111358 := join (a:=192) (n:=32) (m:=64) (z:=(-111486)) (w:=222844) p3931x6_7 p3931x7_9
private theorem p3931x9_10 : Sum (page 3931) 288 32 (-177115) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3931x10_11 : Sum (page 3931) 320 32 (-57181) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3931x11_12 : Sum (page 3931) 352 22 119866 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3931x10_12 : Sum (page 3931) 320 54 62685 := join (a:=320) (n:=32) (m:=22) (z:=(-57181)) (w:=119866) p3931x10_11 p3931x11_12
private theorem p3931x9_12 : Sum (page 3931) 288 86 (-114430) := join (a:=288) (n:=32) (m:=54) (z:=(-177115)) (w:=62685) p3931x9_10 p3931x10_12
private theorem p3931x6_12 : Sum (page 3931) 192 182 (-3072) := join (a:=192) (n:=96) (m:=86) (z:=111358) (w:=(-114430)) p3931x6_9 p3931x9_12
private theorem p3931x0_12 : Sum (page 3931) 0 374 5965 := join (a:=0) (n:=192) (m:=182) (z:=9037) (w:=(-3072)) p3931x0_6 p3931x6_12
private theorem r3931 : Mixed 3931 3932 := rect_one (certify (K:=664) (blocks:=374) (s:=3996) (t:=5965) (by decide +kernel) s3931x0_4 p3931x0_12 (by decide +kernel))
private theorem g3931 : Mixed 3932 3943 := from_sparse (skip_interval (n:=11) (w:=0x80e04018083e20028081204) (by decide +kernel))
private theorem s3943x0_1 : Sum (candidate 3943) 1 192 (-1192) := checked (by decide +kernel)
private theorem s3943x1_2 : Sum (candidate 3943) 193 192 4453 := checked (by decide +kernel)
private theorem s3943x0_2 : Sum (candidate 3943) 1 384 3261 := join (a:=1) (n:=192) (m:=192) (z:=(-1192)) (w:=4453) s3943x0_1 s3943x1_2
private theorem s3943x2_3 : Sum (candidate 3943) 385 192 (-4512) := checked (by decide +kernel)
private theorem s3943x3_4 : Sum (candidate 3943) 577 86 5128 := checked (by decide +kernel)
private theorem s3943x2_4 : Sum (candidate 3943) 385 278 616 := join (a:=385) (n:=192) (m:=86) (z:=(-4512)) (w:=5128) s3943x2_3 s3943x3_4
private theorem s3943x0_4 : Sum (candidate 3943) 1 662 3877 := join (a:=1) (n:=384) (m:=278) (z:=3261) (w:=616) s3943x0_2 s3943x2_4
private theorem p3943x0_1 : Sum (page 3943) 0 32 233622 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3943x1_2 : Sum (page 3943) 32 32 (-188254) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3943x2_3 : Sum (page 3943) 64 32 (-240547) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3943x1_3 : Sum (page 3943) 32 64 (-428801) := join (a:=32) (n:=32) (m:=32) (z:=(-188254)) (w:=(-240547)) p3943x1_2 p3943x2_3
private theorem p3943x0_3 : Sum (page 3943) 0 96 (-195179) := join (a:=0) (n:=32) (m:=64) (z:=233622) (w:=(-428801)) p3943x0_1 p3943x1_3
private theorem p3943x3_4 : Sum (page 3943) 96 32 170574 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3943x4_5 : Sum (page 3943) 128 32 25407 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3943x5_6 : Sum (page 3943) 160 32 8188 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3943x4_6 : Sum (page 3943) 128 64 33595 := join (a:=128) (n:=32) (m:=32) (z:=25407) (w:=8188) p3943x4_5 p3943x5_6
private theorem p3943x3_6 : Sum (page 3943) 96 96 204169 := join (a:=96) (n:=32) (m:=64) (z:=170574) (w:=33595) p3943x3_4 p3943x4_6
private theorem p3943x0_6 : Sum (page 3943) 0 192 8990 := join (a:=0) (n:=96) (m:=96) (z:=(-195179)) (w:=204169) p3943x0_3 p3943x3_6
private theorem p3943x6_7 : Sum (page 3943) 192 32 (-111115) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3943x7_8 : Sum (page 3943) 224 32 122707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3943x8_9 : Sum (page 3943) 256 32 99525 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3943x7_9 : Sum (page 3943) 224 64 222232 := join (a:=224) (n:=32) (m:=32) (z:=122707) (w:=99525) p3943x7_8 p3943x8_9
private theorem p3943x6_9 : Sum (page 3943) 192 96 111117 := join (a:=192) (n:=32) (m:=64) (z:=(-111115)) (w:=222232) p3943x6_7 p3943x7_9
private theorem p3943x9_10 : Sum (page 3943) 288 32 (-176678) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3943x10_11 : Sum (page 3943) 320 32 (-56943) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3943x11_12 : Sum (page 3943) 352 22 119568 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3943x10_12 : Sum (page 3943) 320 54 62625 := join (a:=320) (n:=32) (m:=22) (z:=(-56943)) (w:=119568) p3943x10_11 p3943x11_12
private theorem p3943x9_12 : Sum (page 3943) 288 86 (-114053) := join (a:=288) (n:=32) (m:=54) (z:=(-176678)) (w:=62625) p3943x9_10 p3943x10_12
private theorem p3943x6_12 : Sum (page 3943) 192 182 (-2936) := join (a:=192) (n:=96) (m:=86) (z:=111117) (w:=(-114053)) p3943x6_9 p3943x9_12
private theorem p3943x0_12 : Sum (page 3943) 0 374 6054 := join (a:=0) (n:=192) (m:=182) (z:=8990) (w:=(-2936)) p3943x0_6 p3943x6_12
private theorem r3943 : Mixed 3943 3944 := rect_one (certify (K:=662) (blocks:=374) (s:=3877) (t:=6054) (by decide +kernel) s3943x0_4 p3943x0_12 (by decide +kernel))
private theorem g3943 : Mixed 3944 3947 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s3947x0_1 : Sum (candidate 3947) 1 192 (-799) := checked (by decide +kernel)
private theorem s3947x1_2 : Sum (candidate 3947) 193 192 4205 := checked (by decide +kernel)
private theorem s3947x0_2 : Sum (candidate 3947) 1 384 3406 := join (a:=1) (n:=192) (m:=192) (z:=(-799)) (w:=4205) s3947x0_1 s3947x1_2
private theorem s3947x2_3 : Sum (candidate 3947) 385 192 (-4462) := checked (by decide +kernel)
private theorem s3947x3_4 : Sum (candidate 3947) 577 85 5195 := checked (by decide +kernel)
private theorem s3947x2_4 : Sum (candidate 3947) 385 277 733 := join (a:=385) (n:=192) (m:=85) (z:=(-4462)) (w:=5195) s3947x2_3 s3947x3_4
private theorem s3947x0_4 : Sum (candidate 3947) 1 661 4139 := join (a:=1) (n:=384) (m:=277) (z:=3406) (w:=733) s3947x0_2 s3947x2_4
private theorem p3947x0_1 : Sum (page 3947) 0 32 233342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3947x1_2 : Sum (page 3947) 32 32 (-187984) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3947x2_3 : Sum (page 3947) 64 32 (-240323) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3947x1_3 : Sum (page 3947) 32 64 (-428307) := join (a:=32) (n:=32) (m:=32) (z:=(-187984)) (w:=(-240323)) p3947x1_2 p3947x2_3
private theorem p3947x0_3 : Sum (page 3947) 0 96 (-194965) := join (a:=0) (n:=32) (m:=64) (z:=233342) (w:=(-428307)) p3947x0_1 p3947x1_3
private theorem p3947x3_4 : Sum (page 3947) 96 32 170410 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3947x4_5 : Sum (page 3947) 128 32 25402 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3947x5_6 : Sum (page 3947) 160 32 8216 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3947x4_6 : Sum (page 3947) 128 64 33618 := join (a:=128) (n:=32) (m:=32) (z:=25402) (w:=8216) p3947x4_5 p3947x5_6
private theorem p3947x3_6 : Sum (page 3947) 96 96 204028 := join (a:=96) (n:=32) (m:=64) (z:=170410) (w:=33618) p3947x3_4 p3947x4_6
private theorem p3947x0_6 : Sum (page 3947) 0 192 9063 := join (a:=0) (n:=96) (m:=96) (z:=(-194965)) (w:=204028) p3947x0_3 p3947x3_6
private theorem p3947x6_7 : Sum (page 3947) 192 32 (-110972) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3947x7_8 : Sum (page 3947) 224 32 122558 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3947x8_9 : Sum (page 3947) 256 32 99376 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3947x7_9 : Sum (page 3947) 224 64 221934 := join (a:=224) (n:=32) (m:=32) (z:=122558) (w:=99376) p3947x7_8 p3947x8_9
private theorem p3947x6_9 : Sum (page 3947) 192 96 110962 := join (a:=192) (n:=32) (m:=64) (z:=(-110972)) (w:=221934) p3947x6_7 p3947x7_9
private theorem p3947x9_10 : Sum (page 3947) 288 32 (-176560) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3947x10_11 : Sum (page 3947) 320 32 (-56990) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3947x11_12 : Sum (page 3947) 352 22 119302 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3947x10_12 : Sum (page 3947) 320 54 62312 := join (a:=320) (n:=32) (m:=22) (z:=(-56990)) (w:=119302) p3947x10_11 p3947x11_12
private theorem p3947x9_12 : Sum (page 3947) 288 86 (-114248) := join (a:=288) (n:=32) (m:=54) (z:=(-176560)) (w:=62312) p3947x9_10 p3947x10_12
private theorem p3947x6_12 : Sum (page 3947) 192 182 (-3286) := join (a:=192) (n:=96) (m:=86) (z:=110962) (w:=(-114248)) p3947x6_9 p3947x9_12
private theorem p3947x0_12 : Sum (page 3947) 0 374 5777 := join (a:=0) (n:=192) (m:=182) (z:=9063) (w:=(-3286)) p3947x0_6 p3947x6_12
private theorem r3947 : Mixed 3947 3948 := rect_one (certify (K:=661) (blocks:=374) (s:=4139) (t:=5777) (by decide +kernel) s3947x0_4 p3947x0_12 (by decide +kernel))
private theorem g3947 : Mixed 3948 3967 := from_sparse (skip_interval (n:=19) (w:=0x80a04018082208128080604028087610048081604) (by decide +kernel))
private theorem s3967x0_1 : Sum (candidate 3967) 1 192 (-823) := checked (by decide +kernel)
private theorem s3967x1_2 : Sum (candidate 3967) 193 192 4439 := checked (by decide +kernel)
private theorem s3967x0_2 : Sum (candidate 3967) 1 384 3616 := join (a:=1) (n:=192) (m:=192) (z:=(-823)) (w:=4439) s3967x0_1 s3967x1_2
private theorem s3967x2_3 : Sum (candidate 3967) 385 192 (-4815) := checked (by decide +kernel)
private theorem s3967x3_4 : Sum (candidate 3967) 577 83 5228 := checked (by decide +kernel)
private theorem s3967x2_4 : Sum (candidate 3967) 385 275 413 := join (a:=385) (n:=192) (m:=83) (z:=(-4815)) (w:=5228) s3967x2_3 s3967x3_4
private theorem s3967x0_4 : Sum (candidate 3967) 1 659 4029 := join (a:=1) (n:=384) (m:=275) (z:=3616) (w:=413) s3967x0_2 s3967x2_4
private theorem p3967x0_1 : Sum (page 3967) 0 32 232186 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3967x1_2 : Sum (page 3967) 32 32 (-187060) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3967x2_3 : Sum (page 3967) 64 32 (-239098) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3967x1_3 : Sum (page 3967) 32 64 (-426158) := join (a:=32) (n:=32) (m:=32) (z:=(-187060)) (w:=(-239098)) p3967x1_2 p3967x2_3
private theorem p3967x0_3 : Sum (page 3967) 0 96 (-193972) := join (a:=0) (n:=32) (m:=64) (z:=232186) (w:=(-426158)) p3967x0_1 p3967x1_3
private theorem p3967x3_4 : Sum (page 3967) 96 32 169622 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3967x4_5 : Sum (page 3967) 128 32 25191 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3967x5_6 : Sum (page 3967) 160 32 8247 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3967x4_6 : Sum (page 3967) 128 64 33438 := join (a:=128) (n:=32) (m:=32) (z:=25191) (w:=8247) p3967x4_5 p3967x5_6
private theorem p3967x3_6 : Sum (page 3967) 96 96 203060 := join (a:=96) (n:=32) (m:=64) (z:=169622) (w:=33438) p3967x3_4 p3967x4_6
private theorem p3967x0_6 : Sum (page 3967) 0 192 9088 := join (a:=0) (n:=96) (m:=96) (z:=(-193972)) (w:=203060) p3967x0_3 p3967x3_6
private theorem p3967x6_7 : Sum (page 3967) 192 32 (-110407) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3967x7_8 : Sum (page 3967) 224 32 121852 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3967x8_9 : Sum (page 3967) 256 32 98831 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3967x7_9 : Sum (page 3967) 224 64 220683 := join (a:=224) (n:=32) (m:=32) (z:=121852) (w:=98831) p3967x7_8 p3967x8_9
private theorem p3967x6_9 : Sum (page 3967) 192 96 110276 := join (a:=192) (n:=32) (m:=64) (z:=(-110407)) (w:=220683) p3967x6_7 p3967x7_9
private theorem p3967x9_10 : Sum (page 3967) 288 32 (-175521) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3967x10_11 : Sum (page 3967) 320 32 (-56661) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3967x11_12 : Sum (page 3967) 352 21 121311 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3967x10_12 : Sum (page 3967) 320 53 64650 := join (a:=320) (n:=32) (m:=21) (z:=(-56661)) (w:=121311) p3967x10_11 p3967x11_12
private theorem p3967x9_12 : Sum (page 3967) 288 85 (-110871) := join (a:=288) (n:=32) (m:=53) (z:=(-175521)) (w:=64650) p3967x9_10 p3967x10_12
private theorem p3967x6_12 : Sum (page 3967) 192 181 (-595) := join (a:=192) (n:=96) (m:=85) (z:=110276) (w:=(-110871)) p3967x6_9 p3967x9_12
private theorem p3967x0_12 : Sum (page 3967) 0 373 8493 := join (a:=0) (n:=192) (m:=181) (z:=9088) (w:=(-595)) p3967x0_6 p3967x6_12
private theorem r3967 : Mixed 3967 3968 := rect_one (certify (K:=659) (blocks:=373) (s:=4029) (t:=8493) (by decide +kernel) s3967x0_4 p3967x0_12 (by decide +kernel))
private theorem g3967 : Mixed 3968 3989 := from_sparse (skip_interval (n:=21) (w:=0x4048080a100380806040b8085208018083a0405808621f) (by decide +kernel))
private theorem s3989x0_1 : Sum (candidate 3989) 1 192 (-1149) := checked (by decide +kernel)
private theorem s3989x1_2 : Sum (candidate 3989) 193 192 5293 := checked (by decide +kernel)
private theorem s3989x0_2 : Sum (candidate 3989) 1 384 4144 := join (a:=1) (n:=192) (m:=192) (z:=(-1149)) (w:=5293) s3989x0_1 s3989x1_2
private theorem s3989x2_3 : Sum (candidate 3989) 385 192 (-5360) := checked (by decide +kernel)
private theorem s3989x3_4 : Sum (candidate 3989) 577 82 5471 := checked (by decide +kernel)
private theorem s3989x2_4 : Sum (candidate 3989) 385 274 111 := join (a:=385) (n:=192) (m:=82) (z:=(-5360)) (w:=5471) s3989x2_3 s3989x3_4
private theorem s3989x0_4 : Sum (candidate 3989) 1 658 4255 := join (a:=1) (n:=384) (m:=274) (z:=4144) (w:=111) s3989x0_2 s3989x2_4
private theorem p3989x0_1 : Sum (page 3989) 0 32 230901 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3989x1_2 : Sum (page 3989) 32 32 (-186042) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3989x2_3 : Sum (page 3989) 64 32 (-237793) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3989x1_3 : Sum (page 3989) 32 64 (-423835) := join (a:=32) (n:=32) (m:=32) (z:=(-186042)) (w:=(-237793)) p3989x1_2 p3989x2_3
private theorem p3989x0_3 : Sum (page 3989) 0 96 (-192934) := join (a:=0) (n:=32) (m:=64) (z:=230901) (w:=(-423835)) p3989x0_1 p3989x1_3
private theorem p3989x3_4 : Sum (page 3989) 96 32 168649 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3989x4_5 : Sum (page 3989) 128 32 25039 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3989x5_6 : Sum (page 3989) 160 32 8140 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3989x4_6 : Sum (page 3989) 128 64 33179 := join (a:=128) (n:=32) (m:=32) (z:=25039) (w:=8140) p3989x4_5 p3989x5_6
private theorem p3989x3_6 : Sum (page 3989) 96 96 201828 := join (a:=96) (n:=32) (m:=64) (z:=168649) (w:=33179) p3989x3_4 p3989x4_6
private theorem p3989x0_6 : Sum (page 3989) 0 192 8894 := join (a:=0) (n:=96) (m:=96) (z:=(-192934)) (w:=201828) p3989x0_3 p3989x3_6
private theorem p3989x6_7 : Sum (page 3989) 192 32 (-109907) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3989x7_8 : Sum (page 3989) 224 32 121195 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3989x8_9 : Sum (page 3989) 256 32 98325 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3989x7_9 : Sum (page 3989) 224 64 219520 := join (a:=224) (n:=32) (m:=32) (z:=121195) (w:=98325) p3989x7_8 p3989x8_9
private theorem p3989x6_9 : Sum (page 3989) 192 96 109613 := join (a:=192) (n:=32) (m:=64) (z:=(-109907)) (w:=219520) p3989x6_7 p3989x7_9
private theorem p3989x9_10 : Sum (page 3989) 288 32 (-174636) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3989x10_11 : Sum (page 3989) 320 32 (-56344) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3989x11_12 : Sum (page 3989) 352 20 128617 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3989x10_12 : Sum (page 3989) 320 52 72273 := join (a:=320) (n:=32) (m:=20) (z:=(-56344)) (w:=128617) p3989x10_11 p3989x11_12
private theorem p3989x9_12 : Sum (page 3989) 288 84 (-102363) := join (a:=288) (n:=32) (m:=52) (z:=(-174636)) (w:=72273) p3989x9_10 p3989x10_12
private theorem p3989x6_12 : Sum (page 3989) 192 180 7250 := join (a:=192) (n:=96) (m:=84) (z:=109613) (w:=(-102363)) p3989x6_9 p3989x9_12
private theorem p3989x0_12 : Sum (page 3989) 0 372 16144 := join (a:=0) (n:=192) (m:=180) (z:=8894) (w:=7250) p3989x0_6 p3989x6_12
private theorem r3989 : Mixed 3989 3990 := rect_one (certify (K:=658) (blocks:=372) (s:=4255) (t:=16144) (by decide +kernel) s3989x0_4 p3989x0_12 (by decide +kernel))
private theorem g3989 : Mixed 3990 4001 := from_sparse (skip_interval (n:=11) (w:=0x800602038100a02018201a02) (by decide +kernel))
private theorem s4001x0_1 : Sum (candidate 4001) 1 192 (-1217) := checked (by decide +kernel)
private theorem s4001x1_2 : Sum (candidate 4001) 193 192 5390 := checked (by decide +kernel)
private theorem s4001x0_2 : Sum (candidate 4001) 1 384 4173 := join (a:=1) (n:=192) (m:=192) (z:=(-1217)) (w:=5390) s4001x0_1 s4001x1_2
private theorem s4001x2_3 : Sum (candidate 4001) 385 192 (-5515) := checked (by decide +kernel)
private theorem s4001x3_4 : Sum (candidate 4001) 577 81 5390 := checked (by decide +kernel)
private theorem s4001x2_4 : Sum (candidate 4001) 385 273 (-125) := join (a:=385) (n:=192) (m:=81) (z:=(-5515)) (w:=5390) s4001x2_3 s4001x3_4
private theorem s4001x0_4 : Sum (candidate 4001) 1 657 4048 := join (a:=1) (n:=384) (m:=273) (z:=4173) (w:=(-125)) s4001x0_2 s4001x2_4
private theorem p4001x0_1 : Sum (page 4001) 0 32 230251 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4001x1_2 : Sum (page 4001) 32 32 (-185584) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4001x2_3 : Sum (page 4001) 64 32 (-237017) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4001x1_3 : Sum (page 4001) 32 64 (-422601) := join (a:=32) (n:=32) (m:=32) (z:=(-185584)) (w:=(-237017)) p4001x1_2 p4001x2_3
private theorem p4001x0_3 : Sum (page 4001) 0 96 (-192350) := join (a:=0) (n:=32) (m:=64) (z:=230251) (w:=(-422601)) p4001x0_1 p4001x1_3
private theorem p4001x3_4 : Sum (page 4001) 96 32 168095 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4001x4_5 : Sum (page 4001) 128 32 24992 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4001x5_6 : Sum (page 4001) 160 32 8086 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4001x4_6 : Sum (page 4001) 128 64 33078 := join (a:=128) (n:=32) (m:=32) (z:=24992) (w:=8086) p4001x4_5 p4001x5_6
private theorem p4001x3_6 : Sum (page 4001) 96 96 201173 := join (a:=96) (n:=32) (m:=64) (z:=168095) (w:=33078) p4001x3_4 p4001x4_6
private theorem p4001x0_6 : Sum (page 4001) 0 192 8823 := join (a:=0) (n:=96) (m:=96) (z:=(-192350)) (w:=201173) p4001x0_3 p4001x3_6
private theorem p4001x6_7 : Sum (page 4001) 192 32 (-109456) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4001x7_8 : Sum (page 4001) 224 32 120885 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4001x8_9 : Sum (page 4001) 256 32 98057 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4001x7_9 : Sum (page 4001) 224 64 218942 := join (a:=224) (n:=32) (m:=32) (z:=120885) (w:=98057) p4001x7_8 p4001x8_9
private theorem p4001x6_9 : Sum (page 4001) 192 96 109486 := join (a:=192) (n:=32) (m:=64) (z:=(-109456)) (w:=218942) p4001x6_7 p4001x7_9
private theorem p4001x9_10 : Sum (page 4001) 288 32 (-174100) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4001x10_11 : Sum (page 4001) 320 32 (-56122) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4001x11_12 : Sum (page 4001) 352 19 121663 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4001x10_12 : Sum (page 4001) 320 51 65541 := join (a:=320) (n:=32) (m:=19) (z:=(-56122)) (w:=121663) p4001x10_11 p4001x11_12
private theorem p4001x9_12 : Sum (page 4001) 288 83 (-108559) := join (a:=288) (n:=32) (m:=51) (z:=(-174100)) (w:=65541) p4001x9_10 p4001x10_12
private theorem p4001x6_12 : Sum (page 4001) 192 179 927 := join (a:=192) (n:=96) (m:=83) (z:=109486) (w:=(-108559)) p4001x6_9 p4001x9_12
private theorem p4001x0_12 : Sum (page 4001) 0 371 9750 := join (a:=0) (n:=192) (m:=179) (z:=8823) (w:=927) p4001x0_6 p4001x6_12
private theorem r4001 : Mixed 4001 4002 := rect_one (certify (K:=657) (blocks:=371) (s:=4048) (t:=9750) (by decide +kernel) s4001x0_4 p4001x0_12 (by decide +kernel))
private theorem g4001 : Mixed 4002 4003 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s4003x0_1 : Sum (candidate 4003) 1 192 (-1009) := checked (by decide +kernel)
private theorem s4003x1_2 : Sum (candidate 4003) 193 192 5348 := checked (by decide +kernel)
private theorem s4003x0_2 : Sum (candidate 4003) 1 384 4339 := join (a:=1) (n:=192) (m:=192) (z:=(-1009)) (w:=5348) s4003x0_1 s4003x1_2
private theorem s4003x2_3 : Sum (candidate 4003) 385 192 (-5502) := checked (by decide +kernel)
private theorem s4003x3_4 : Sum (candidate 4003) 577 81 5494 := checked (by decide +kernel)
private theorem s4003x2_4 : Sum (candidate 4003) 385 273 (-8) := join (a:=385) (n:=192) (m:=81) (z:=(-5502)) (w:=5494) s4003x2_3 s4003x3_4
private theorem s4003x0_4 : Sum (candidate 4003) 1 657 4331 := join (a:=1) (n:=384) (m:=273) (z:=4339) (w:=(-8)) s4003x0_2 s4003x2_4
private theorem p4003x0_1 : Sum (page 4003) 0 32 230103 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4003x1_2 : Sum (page 4003) 32 32 (-185410) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4003x2_3 : Sum (page 4003) 64 32 (-236965) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4003x1_3 : Sum (page 4003) 32 64 (-422375) := join (a:=32) (n:=32) (m:=32) (z:=(-185410)) (w:=(-236965)) p4003x1_2 p4003x2_3
private theorem p4003x0_3 : Sum (page 4003) 0 96 (-192272) := join (a:=0) (n:=32) (m:=64) (z:=230103) (w:=(-422375)) p4003x0_1 p4003x1_3
private theorem p4003x3_4 : Sum (page 4003) 96 32 167967 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4003x4_5 : Sum (page 4003) 128 32 24958 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4003x5_6 : Sum (page 4003) 160 32 8100 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4003x4_6 : Sum (page 4003) 128 64 33058 := join (a:=128) (n:=32) (m:=32) (z:=24958) (w:=8100) p4003x4_5 p4003x5_6
private theorem p4003x3_6 : Sum (page 4003) 96 96 201025 := join (a:=96) (n:=32) (m:=64) (z:=167967) (w:=33058) p4003x3_4 p4003x4_6
private theorem p4003x0_6 : Sum (page 4003) 0 192 8753 := join (a:=0) (n:=96) (m:=96) (z:=(-192272)) (w:=201025) p4003x0_3 p4003x3_6
private theorem p4003x6_7 : Sum (page 4003) 192 32 (-109431) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4003x7_8 : Sum (page 4003) 224 32 120789 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4003x8_9 : Sum (page 4003) 256 32 98056 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4003x7_9 : Sum (page 4003) 224 64 218845 := join (a:=224) (n:=32) (m:=32) (z:=120789) (w:=98056) p4003x7_8 p4003x8_9
private theorem p4003x6_9 : Sum (page 4003) 192 96 109414 := join (a:=192) (n:=32) (m:=64) (z:=(-109431)) (w:=218845) p4003x6_7 p4003x7_9
private theorem p4003x9_10 : Sum (page 4003) 288 32 (-174043) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4003x10_11 : Sum (page 4003) 320 32 (-56151) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4003x11_12 : Sum (page 4003) 352 19 121494 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4003x10_12 : Sum (page 4003) 320 51 65343 := join (a:=320) (n:=32) (m:=19) (z:=(-56151)) (w:=121494) p4003x10_11 p4003x11_12
private theorem p4003x9_12 : Sum (page 4003) 288 83 (-108700) := join (a:=288) (n:=32) (m:=51) (z:=(-174043)) (w:=65343) p4003x9_10 p4003x10_12
private theorem p4003x6_12 : Sum (page 4003) 192 179 714 := join (a:=192) (n:=96) (m:=83) (z:=109414) (w:=(-108700)) p4003x6_9 p4003x9_12
private theorem p4003x0_12 : Sum (page 4003) 0 371 9467 := join (a:=0) (n:=192) (m:=179) (z:=8753) (w:=714) p4003x0_6 p4003x6_12
private theorem r4003 : Mixed 4003 4004 := rect_one (certify (K:=657) (blocks:=371) (s:=4331) (t:=9467) (by decide +kernel) s4003x0_4 p4003x0_12 (by decide +kernel))
private theorem g4003 : Mixed 4004 4007 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s4007x0_1 : Sum (candidate 4007) 1 192 (-1020) := checked (by decide +kernel)
private theorem s4007x1_2 : Sum (candidate 4007) 193 192 5131 := checked (by decide +kernel)
private theorem s4007x0_2 : Sum (candidate 4007) 1 384 4111 := join (a:=1) (n:=192) (m:=192) (z:=(-1020)) (w:=5131) s4007x0_1 s4007x1_2
private theorem s4007x2_3 : Sum (candidate 4007) 385 192 (-5471) := checked (by decide +kernel)
private theorem s4007x3_4 : Sum (candidate 4007) 577 80 5466 := checked (by decide +kernel)
private theorem s4007x2_4 : Sum (candidate 4007) 385 272 (-5) := join (a:=385) (n:=192) (m:=80) (z:=(-5471)) (w:=5466) s4007x2_3 s4007x3_4
private theorem s4007x0_4 : Sum (candidate 4007) 1 656 4106 := join (a:=1) (n:=384) (m:=272) (z:=4111) (w:=(-5)) s4007x0_2 s4007x2_4
private theorem p4007x0_1 : Sum (page 4007) 0 32 229962 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4007x1_2 : Sum (page 4007) 32 32 (-185324) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4007x2_3 : Sum (page 4007) 64 32 (-236674) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4007x1_3 : Sum (page 4007) 32 64 (-421998) := join (a:=32) (n:=32) (m:=32) (z:=(-185324)) (w:=(-236674)) p4007x1_2 p4007x2_3
private theorem p4007x0_3 : Sum (page 4007) 0 96 (-192036) := join (a:=0) (n:=32) (m:=64) (z:=229962) (w:=(-421998)) p4007x0_1 p4007x1_3
private theorem p4007x3_4 : Sum (page 4007) 96 32 167891 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4007x4_5 : Sum (page 4007) 128 32 24928 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4007x5_6 : Sum (page 4007) 160 32 8150 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4007x4_6 : Sum (page 4007) 128 64 33078 := join (a:=128) (n:=32) (m:=32) (z:=24928) (w:=8150) p4007x4_5 p4007x5_6
private theorem p4007x3_6 : Sum (page 4007) 96 96 200969 := join (a:=96) (n:=32) (m:=64) (z:=167891) (w:=33078) p4007x3_4 p4007x4_6
private theorem p4007x0_6 : Sum (page 4007) 0 192 8933 := join (a:=0) (n:=96) (m:=96) (z:=(-192036)) (w:=200969) p4007x0_3 p4007x3_6
private theorem p4007x6_7 : Sum (page 4007) 192 32 (-109357) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4007x7_8 : Sum (page 4007) 224 32 120671 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4007x8_9 : Sum (page 4007) 256 32 97890 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4007x7_9 : Sum (page 4007) 224 64 218561 := join (a:=224) (n:=32) (m:=32) (z:=120671) (w:=97890) p4007x7_8 p4007x8_9
private theorem p4007x6_9 : Sum (page 4007) 192 96 109204 := join (a:=192) (n:=32) (m:=64) (z:=(-109357)) (w:=218561) p4007x6_7 p4007x7_9
private theorem p4007x9_10 : Sum (page 4007) 288 32 (-173815) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4007x10_11 : Sum (page 4007) 320 32 (-56127) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4007x11_12 : Sum (page 4007) 352 19 121476 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4007x10_12 : Sum (page 4007) 320 51 65349 := join (a:=320) (n:=32) (m:=19) (z:=(-56127)) (w:=121476) p4007x10_11 p4007x11_12
private theorem p4007x9_12 : Sum (page 4007) 288 83 (-108466) := join (a:=288) (n:=32) (m:=51) (z:=(-173815)) (w:=65349) p4007x9_10 p4007x10_12
private theorem p4007x6_12 : Sum (page 4007) 192 179 738 := join (a:=192) (n:=96) (m:=83) (z:=109204) (w:=(-108466)) p4007x6_9 p4007x9_12
private theorem p4007x0_12 : Sum (page 4007) 0 371 9671 := join (a:=0) (n:=192) (m:=179) (z:=8933) (w:=738) p4007x0_6 p4007x6_12
private theorem r4007 : Mixed 4007 4008 := rect_one (certify (K:=656) (blocks:=371) (s:=4106) (t:=9671) (by decide +kernel) s4007x0_4 p4007x0_12 (by decide +kernel))
private theorem g4007 : Mixed 4008 4013 := from_sparse (skip_interval (n:=5) (w:=0x4018082608) (by decide +kernel))
private theorem s4013x0_1 : Sum (candidate 4013) 1 192 (-1042) := checked (by decide +kernel)
private theorem s4013x1_2 : Sum (candidate 4013) 193 192 5302 := checked (by decide +kernel)
private theorem s4013x0_2 : Sum (candidate 4013) 1 384 4260 := join (a:=1) (n:=192) (m:=192) (z:=(-1042)) (w:=5302) s4013x0_1 s4013x1_2
private theorem s4013x2_3 : Sum (candidate 4013) 385 192 (-5604) := checked (by decide +kernel)
private theorem s4013x3_4 : Sum (candidate 4013) 577 81 5521 := checked (by decide +kernel)
private theorem s4013x2_4 : Sum (candidate 4013) 385 273 (-83) := join (a:=385) (n:=192) (m:=81) (z:=(-5604)) (w:=5521) s4013x2_3 s4013x3_4
private theorem s4013x0_4 : Sum (candidate 4013) 1 657 4177 := join (a:=1) (n:=384) (m:=273) (z:=4260) (w:=(-83)) s4013x0_2 s4013x2_4
private theorem p4013x0_1 : Sum (page 4013) 0 32 229545 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4013x1_2 : Sum (page 4013) 32 32 (-184985) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4013x2_3 : Sum (page 4013) 64 32 (-236303) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4013x1_3 : Sum (page 4013) 32 64 (-421288) := join (a:=32) (n:=32) (m:=32) (z:=(-184985)) (w:=(-236303)) p4013x1_2 p4013x2_3
private theorem p4013x0_3 : Sum (page 4013) 0 96 (-191743) := join (a:=0) (n:=32) (m:=64) (z:=229545) (w:=(-421288)) p4013x0_1 p4013x1_3
private theorem p4013x3_4 : Sum (page 4013) 96 32 167592 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4013x4_5 : Sum (page 4013) 128 32 24828 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4013x5_6 : Sum (page 4013) 160 32 8099 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4013x4_6 : Sum (page 4013) 128 64 32927 := join (a:=128) (n:=32) (m:=32) (z:=24828) (w:=8099) p4013x4_5 p4013x5_6
private theorem p4013x3_6 : Sum (page 4013) 96 96 200519 := join (a:=96) (n:=32) (m:=64) (z:=167592) (w:=32927) p4013x3_4 p4013x4_6
private theorem p4013x0_6 : Sum (page 4013) 0 192 8776 := join (a:=0) (n:=96) (m:=96) (z:=(-191743)) (w:=200519) p4013x0_3 p4013x3_6
private theorem p4013x6_7 : Sum (page 4013) 192 32 (-109095) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4013x7_8 : Sum (page 4013) 224 32 120508 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4013x8_9 : Sum (page 4013) 256 32 97784 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4013x7_9 : Sum (page 4013) 224 64 218292 := join (a:=224) (n:=32) (m:=32) (z:=120508) (w:=97784) p4013x7_8 p4013x8_9
private theorem p4013x6_9 : Sum (page 4013) 192 96 109197 := join (a:=192) (n:=32) (m:=64) (z:=(-109095)) (w:=218292) p4013x6_7 p4013x7_9
private theorem p4013x9_10 : Sum (page 4013) 288 32 (-173590) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4013x10_11 : Sum (page 4013) 320 32 (-56052) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4013x11_12 : Sum (page 4013) 352 18 119319 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4013x10_12 : Sum (page 4013) 320 50 63267 := join (a:=320) (n:=32) (m:=18) (z:=(-56052)) (w:=119319) p4013x10_11 p4013x11_12
private theorem p4013x9_12 : Sum (page 4013) 288 82 (-110323) := join (a:=288) (n:=32) (m:=50) (z:=(-173590)) (w:=63267) p4013x9_10 p4013x10_12
private theorem p4013x6_12 : Sum (page 4013) 192 178 (-1126) := join (a:=192) (n:=96) (m:=82) (z:=109197) (w:=(-110323)) p4013x6_9 p4013x9_12
private theorem p4013x0_12 : Sum (page 4013) 0 370 7650 := join (a:=0) (n:=192) (m:=178) (z:=8776) (w:=(-1126)) p4013x0_6 p4013x6_12
private theorem r4013 : Mixed 4013 4014 := rect_one (certify (K:=657) (blocks:=370) (s:=4177) (t:=7650) (by decide +kernel) s4013x0_4 p4013x0_12 (by decide +kernel))
private theorem g4013 : Mixed 4014 4019 := from_sparse (skip_interval (n:=5) (w:=0x2018400a02) (by decide +kernel))
private theorem s4019x0_1 : Sum (candidate 4019) 1 192 (-1280) := checked (by decide +kernel)
private theorem s4019x1_2 : Sum (candidate 4019) 193 192 5626 := checked (by decide +kernel)
private theorem s4019x0_2 : Sum (candidate 4019) 1 384 4346 := join (a:=1) (n:=192) (m:=192) (z:=(-1280)) (w:=5626) s4019x0_1 s4019x1_2
private theorem s4019x2_3 : Sum (candidate 4019) 385 192 (-5660) := checked (by decide +kernel)
private theorem s4019x3_4 : Sum (candidate 4019) 577 80 5447 := checked (by decide +kernel)
private theorem s4019x2_4 : Sum (candidate 4019) 385 272 (-213) := join (a:=385) (n:=192) (m:=80) (z:=(-5660)) (w:=5447) s4019x2_3 s4019x3_4
private theorem s4019x0_4 : Sum (candidate 4019) 1 656 4133 := join (a:=1) (n:=384) (m:=272) (z:=4346) (w:=(-213)) s4019x0_2 s4019x2_4
private theorem p4019x0_1 : Sum (page 4019) 0 32 229228 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4019x1_2 : Sum (page 4019) 32 32 (-184640) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4019x2_3 : Sum (page 4019) 64 32 (-235994) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4019x1_3 : Sum (page 4019) 32 64 (-420634) := join (a:=32) (n:=32) (m:=32) (z:=(-184640)) (w:=(-235994)) p4019x1_2 p4019x2_3
private theorem p4019x0_3 : Sum (page 4019) 0 96 (-191406) := join (a:=0) (n:=32) (m:=64) (z:=229228) (w:=(-420634)) p4019x0_1 p4019x1_3
private theorem p4019x3_4 : Sum (page 4019) 96 32 167368 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4019x4_5 : Sum (page 4019) 128 32 24898 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4019x5_6 : Sum (page 4019) 160 32 7993 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4019x4_6 : Sum (page 4019) 128 64 32891 := join (a:=128) (n:=32) (m:=32) (z:=24898) (w:=7993) p4019x4_5 p4019x5_6
private theorem p4019x3_6 : Sum (page 4019) 96 96 200259 := join (a:=96) (n:=32) (m:=64) (z:=167368) (w:=32891) p4019x3_4 p4019x4_6
private theorem p4019x0_6 : Sum (page 4019) 0 192 8853 := join (a:=0) (n:=96) (m:=96) (z:=(-191406)) (w:=200259) p4019x0_3 p4019x3_6
private theorem p4019x6_7 : Sum (page 4019) 192 32 (-109037) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4019x7_8 : Sum (page 4019) 224 32 120301 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4019x8_9 : Sum (page 4019) 256 32 97672 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4019x7_9 : Sum (page 4019) 224 64 217973 := join (a:=224) (n:=32) (m:=32) (z:=120301) (w:=97672) p4019x7_8 p4019x8_9
private theorem p4019x6_9 : Sum (page 4019) 192 96 108936 := join (a:=192) (n:=32) (m:=64) (z:=(-109037)) (w:=217973) p4019x6_7 p4019x7_9
private theorem p4019x9_10 : Sum (page 4019) 288 32 (-173290) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4019x10_11 : Sum (page 4019) 320 32 (-55931) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4019x11_12 : Sum (page 4019) 352 18 119108 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4019x10_12 : Sum (page 4019) 320 50 63177 := join (a:=320) (n:=32) (m:=18) (z:=(-55931)) (w:=119108) p4019x10_11 p4019x11_12
private theorem p4019x9_12 : Sum (page 4019) 288 82 (-110113) := join (a:=288) (n:=32) (m:=50) (z:=(-173290)) (w:=63177) p4019x9_10 p4019x10_12
private theorem p4019x6_12 : Sum (page 4019) 192 178 (-1177) := join (a:=192) (n:=96) (m:=82) (z:=108936) (w:=(-110113)) p4019x6_9 p4019x9_12
private theorem p4019x0_12 : Sum (page 4019) 0 370 7676 := join (a:=0) (n:=192) (m:=178) (z:=8853) (w:=(-1177)) p4019x0_6 p4019x6_12
private theorem r4019 : Mixed 4019 4020 := rect_one (certify (K:=656) (blocks:=370) (s:=4133) (t:=7676) (by decide +kernel) s4019x0_4 p4019x0_12 (by decide +kernel))
private theorem g4019 : Mixed 4020 4021 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s4021x0_1 : Sum (candidate 4021) 1 192 (-1459) := checked (by decide +kernel)
private theorem s4021x1_2 : Sum (candidate 4021) 193 192 5791 := checked (by decide +kernel)
private theorem s4021x0_2 : Sum (candidate 4021) 1 384 4332 := join (a:=1) (n:=192) (m:=192) (z:=(-1459)) (w:=5791) s4021x0_1 s4021x1_2
private theorem s4021x2_3 : Sum (candidate 4021) 385 192 (-5543) := checked (by decide +kernel)
private theorem s4021x3_4 : Sum (candidate 4021) 577 80 5471 := checked (by decide +kernel)
private theorem s4021x2_4 : Sum (candidate 4021) 385 272 (-72) := join (a:=385) (n:=192) (m:=80) (z:=(-5543)) (w:=5471) s4021x2_3 s4021x3_4
private theorem s4021x0_4 : Sum (candidate 4021) 1 656 4260 := join (a:=1) (n:=384) (m:=272) (z:=4332) (w:=(-72)) s4021x0_2 s4021x2_4
private theorem p4021x0_1 : Sum (page 4021) 0 32 229091 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4021x1_2 : Sum (page 4021) 32 32 (-184642) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4021x2_3 : Sum (page 4021) 64 32 (-235848) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4021x1_3 : Sum (page 4021) 32 64 (-420490) := join (a:=32) (n:=32) (m:=32) (z:=(-184642)) (w:=(-235848)) p4021x1_2 p4021x2_3
private theorem p4021x0_3 : Sum (page 4021) 0 96 (-191399) := join (a:=0) (n:=32) (m:=64) (z:=229091) (w:=(-420490)) p4021x0_1 p4021x1_3
private theorem p4021x3_4 : Sum (page 4021) 96 32 167306 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4021x4_5 : Sum (page 4021) 128 32 24888 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4021x5_6 : Sum (page 4021) 160 32 8099 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4021x4_6 : Sum (page 4021) 128 64 32987 := join (a:=128) (n:=32) (m:=32) (z:=24888) (w:=8099) p4021x4_5 p4021x5_6
private theorem p4021x3_6 : Sum (page 4021) 96 96 200293 := join (a:=96) (n:=32) (m:=64) (z:=167306) (w:=32987) p4021x3_4 p4021x4_6
private theorem p4021x0_6 : Sum (page 4021) 0 192 8894 := join (a:=0) (n:=96) (m:=96) (z:=(-191399)) (w:=200293) p4021x0_3 p4021x3_6
private theorem p4021x6_7 : Sum (page 4021) 192 32 (-109000) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4021x7_8 : Sum (page 4021) 224 32 120259 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4021x8_9 : Sum (page 4021) 256 32 97531 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4021x7_9 : Sum (page 4021) 224 64 217790 := join (a:=224) (n:=32) (m:=32) (z:=120259) (w:=97531) p4021x7_8 p4021x8_9
private theorem p4021x6_9 : Sum (page 4021) 192 96 108790 := join (a:=192) (n:=32) (m:=64) (z:=(-109000)) (w:=217790) p4021x6_7 p4021x7_9
private theorem p4021x9_10 : Sum (page 4021) 288 32 (-173282) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4021x10_11 : Sum (page 4021) 320 32 (-55844) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4021x11_12 : Sum (page 4021) 352 18 118991 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4021x10_12 : Sum (page 4021) 320 50 63147 := join (a:=320) (n:=32) (m:=18) (z:=(-55844)) (w:=118991) p4021x10_11 p4021x11_12
private theorem p4021x9_12 : Sum (page 4021) 288 82 (-110135) := join (a:=288) (n:=32) (m:=50) (z:=(-173282)) (w:=63147) p4021x9_10 p4021x10_12
private theorem p4021x6_12 : Sum (page 4021) 192 178 (-1345) := join (a:=192) (n:=96) (m:=82) (z:=108790) (w:=(-110135)) p4021x6_9 p4021x9_12
private theorem p4021x0_12 : Sum (page 4021) 0 370 7549 := join (a:=0) (n:=192) (m:=178) (z:=8894) (w:=(-1345)) p4021x0_6 p4021x6_12
private theorem r4021 : Mixed 4021 4022 := rect_one (certify (K:=656) (blocks:=370) (s:=4260) (t:=7549) (by decide +kernel) s4021x0_4 p4021x0_12 (by decide +kernel))
private theorem g4021 : Mixed 4022 4027 := from_sparse (skip_interval (n:=5) (w:=0x20c8203602) (by decide +kernel))
private theorem s4027x0_1 : Sum (candidate 4027) 1 192 (-1225) := checked (by decide +kernel)
private theorem s4027x1_2 : Sum (candidate 4027) 193 192 5602 := checked (by decide +kernel)
private theorem s4027x0_2 : Sum (candidate 4027) 1 384 4377 := join (a:=1) (n:=192) (m:=192) (z:=(-1225)) (w:=5602) s4027x0_1 s4027x1_2
private theorem s4027x2_3 : Sum (candidate 4027) 385 192 (-5696) := checked (by decide +kernel)
private theorem s4027x3_4 : Sum (candidate 4027) 577 79 5421 := checked (by decide +kernel)
private theorem s4027x2_4 : Sum (candidate 4027) 385 271 (-275) := join (a:=385) (n:=192) (m:=79) (z:=(-5696)) (w:=5421) s4027x2_3 s4027x3_4
private theorem s4027x0_4 : Sum (candidate 4027) 1 655 4102 := join (a:=1) (n:=384) (m:=271) (z:=4377) (w:=(-275)) s4027x0_2 s4027x2_4
private theorem p4027x0_1 : Sum (page 4027) 0 32 228695 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4027x1_2 : Sum (page 4027) 32 32 (-184226) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4027x2_3 : Sum (page 4027) 64 32 (-235473) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4027x1_3 : Sum (page 4027) 32 64 (-419699) := join (a:=32) (n:=32) (m:=32) (z:=(-184226)) (w:=(-235473)) p4027x1_2 p4027x2_3
private theorem p4027x0_3 : Sum (page 4027) 0 96 (-191004) := join (a:=0) (n:=32) (m:=64) (z:=228695) (w:=(-419699)) p4027x0_1 p4027x1_3
private theorem p4027x3_4 : Sum (page 4027) 96 32 167039 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4027x4_5 : Sum (page 4027) 128 32 24777 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4027x5_6 : Sum (page 4027) 160 32 8034 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4027x4_6 : Sum (page 4027) 128 64 32811 := join (a:=128) (n:=32) (m:=32) (z:=24777) (w:=8034) p4027x4_5 p4027x5_6
private theorem p4027x3_6 : Sum (page 4027) 96 96 199850 := join (a:=96) (n:=32) (m:=64) (z:=167039) (w:=32811) p4027x3_4 p4027x4_6
private theorem p4027x0_6 : Sum (page 4027) 0 192 8846 := join (a:=0) (n:=96) (m:=96) (z:=(-191004)) (w:=199850) p4027x0_3 p4027x3_6
private theorem p4027x6_7 : Sum (page 4027) 192 32 (-108763) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4027x7_8 : Sum (page 4027) 224 32 120082 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4027x8_9 : Sum (page 4027) 256 32 97437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4027x7_9 : Sum (page 4027) 224 64 217519 := join (a:=224) (n:=32) (m:=32) (z:=120082) (w:=97437) p4027x7_8 p4027x8_9
private theorem p4027x6_9 : Sum (page 4027) 192 96 108756 := join (a:=192) (n:=32) (m:=64) (z:=(-108763)) (w:=217519) p4027x6_7 p4027x7_9
private theorem p4027x9_10 : Sum (page 4027) 288 32 (-172992) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4027x10_11 : Sum (page 4027) 320 32 (-55733) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4027x11_12 : Sum (page 4027) 352 18 118812 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4027x10_12 : Sum (page 4027) 320 50 63079 := join (a:=320) (n:=32) (m:=18) (z:=(-55733)) (w:=118812) p4027x10_11 p4027x11_12
private theorem p4027x9_12 : Sum (page 4027) 288 82 (-109913) := join (a:=288) (n:=32) (m:=50) (z:=(-172992)) (w:=63079) p4027x9_10 p4027x10_12
private theorem p4027x6_12 : Sum (page 4027) 192 178 (-1157) := join (a:=192) (n:=96) (m:=82) (z:=108756) (w:=(-109913)) p4027x6_9 p4027x9_12
private theorem p4027x0_12 : Sum (page 4027) 0 370 7689 := join (a:=0) (n:=192) (m:=178) (z:=8846) (w:=(-1157)) p4027x0_6 p4027x6_12
private theorem r4027 : Mixed 4027 4028 := rect_one (certify (K:=655) (blocks:=370) (s:=4102) (t:=7689) (by decide +kernel) s4027x0_4 p4027x0_12 (by decide +kernel))
private theorem g4027 : Mixed 4028 4049 := from_sparse (skip_interval (n:=21) (w:=0x10018080a04068081208038081604018084a3f0e8080604) (by decide +kernel))
private theorem s4049x0_1 : Sum (candidate 4049) 1 192 (-1666) := checked (by decide +kernel)
private theorem s4049x1_2 : Sum (candidate 4049) 193 192 6233 := checked (by decide +kernel)
private theorem s4049x0_2 : Sum (candidate 4049) 1 384 4567 := join (a:=1) (n:=192) (m:=192) (z:=(-1666)) (w:=6233) s4049x0_1 s4049x1_2
private theorem s4049x2_3 : Sum (candidate 4049) 385 192 (-5485) := checked (by decide +kernel)
private theorem s4049x3_4 : Sum (candidate 4049) 577 77 5131 := checked (by decide +kernel)
private theorem s4049x2_4 : Sum (candidate 4049) 385 269 (-354) := join (a:=385) (n:=192) (m:=77) (z:=(-5485)) (w:=5131) s4049x2_3 s4049x3_4
private theorem s4049x0_4 : Sum (candidate 4049) 1 653 4213 := join (a:=1) (n:=384) (m:=269) (z:=4567) (w:=(-354)) s4049x0_2 s4049x2_4
private theorem p4049x0_1 : Sum (page 4049) 0 32 227485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4049x1_2 : Sum (page 4049) 32 32 (-183325) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4049x2_3 : Sum (page 4049) 64 32 (-234256) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4049x1_3 : Sum (page 4049) 32 64 (-417581) := join (a:=32) (n:=32) (m:=32) (z:=(-183325)) (w:=(-234256)) p4049x1_2 p4049x2_3
private theorem p4049x0_3 : Sum (page 4049) 0 96 (-190096) := join (a:=0) (n:=32) (m:=64) (z:=227485) (w:=(-417581)) p4049x0_1 p4049x1_3
private theorem p4049x3_4 : Sum (page 4049) 96 32 166177 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4049x4_5 : Sum (page 4049) 128 32 24637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4049x5_6 : Sum (page 4049) 160 32 8009 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4049x4_6 : Sum (page 4049) 128 64 32646 := join (a:=128) (n:=32) (m:=32) (z:=24637) (w:=8009) p4049x4_5 p4049x5_6
private theorem p4049x3_6 : Sum (page 4049) 96 96 198823 := join (a:=96) (n:=32) (m:=64) (z:=166177) (w:=32646) p4049x3_4 p4049x4_6
private theorem p4049x0_6 : Sum (page 4049) 0 192 8727 := join (a:=0) (n:=96) (m:=96) (z:=(-190096)) (w:=198823) p4049x0_3 p4049x3_6
private theorem p4049x6_7 : Sum (page 4049) 192 32 (-108181) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4049x7_8 : Sum (page 4049) 224 32 119402 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4049x8_9 : Sum (page 4049) 256 32 96824 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4049x7_9 : Sum (page 4049) 224 64 216226 := join (a:=224) (n:=32) (m:=32) (z:=119402) (w:=96824) p4049x7_8 p4049x8_9
private theorem p4049x6_9 : Sum (page 4049) 192 96 108045 := join (a:=192) (n:=32) (m:=64) (z:=(-108181)) (w:=216226) p4049x6_7 p4049x7_9
private theorem p4049x9_10 : Sum (page 4049) 288 32 (-172051) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4049x10_11 : Sum (page 4049) 320 32 (-55382) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4049x11_12 : Sum (page 4049) 352 17 114938 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4049x10_12 : Sum (page 4049) 320 49 59556 := join (a:=320) (n:=32) (m:=17) (z:=(-55382)) (w:=114938) p4049x10_11 p4049x11_12
private theorem p4049x9_12 : Sum (page 4049) 288 81 (-112495) := join (a:=288) (n:=32) (m:=49) (z:=(-172051)) (w:=59556) p4049x9_10 p4049x10_12
private theorem p4049x6_12 : Sum (page 4049) 192 177 (-4450) := join (a:=192) (n:=96) (m:=81) (z:=108045) (w:=(-112495)) p4049x6_9 p4049x9_12
private theorem p4049x0_12 : Sum (page 4049) 0 369 4277 := join (a:=0) (n:=192) (m:=177) (z:=8727) (w:=(-4450)) p4049x0_6 p4049x6_12
private theorem r4049 : Mixed 4049 4050 := rect_one (certify (K:=653) (blocks:=369) (s:=4213) (t:=4277) (by decide +kernel) s4049x0_4 p4049x0_12 (by decide +kernel))
private theorem g4049 : Mixed 4050 4051 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s4051x0_1 : Sum (candidate 4051) 1 192 (-1511) := checked (by decide +kernel)
private theorem s4051x1_2 : Sum (candidate 4051) 193 192 6115 := checked (by decide +kernel)
private theorem s4051x0_2 : Sum (candidate 4051) 1 384 4604 := join (a:=1) (n:=192) (m:=192) (z:=(-1511)) (w:=6115) s4051x0_1 s4051x1_2
private theorem s4051x2_3 : Sum (candidate 4051) 385 192 (-5465) := checked (by decide +kernel)
private theorem s4051x3_4 : Sum (candidate 4051) 577 77 4970 := checked (by decide +kernel)
private theorem s4051x2_4 : Sum (candidate 4051) 385 269 (-495) := join (a:=385) (n:=192) (m:=77) (z:=(-5465)) (w:=4970) s4051x2_3 s4051x3_4
private theorem s4051x0_4 : Sum (candidate 4051) 1 653 4109 := join (a:=1) (n:=384) (m:=269) (z:=4604) (w:=(-495)) s4051x0_2 s4051x2_4
private theorem p4051x0_1 : Sum (page 4051) 0 32 227369 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4051x1_2 : Sum (page 4051) 32 32 (-183229) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4051x2_3 : Sum (page 4051) 64 32 (-234088) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4051x1_3 : Sum (page 4051) 32 64 (-417317) := join (a:=32) (n:=32) (m:=32) (z:=(-183229)) (w:=(-234088)) p4051x1_2 p4051x2_3
private theorem p4051x0_3 : Sum (page 4051) 0 96 (-189948) := join (a:=0) (n:=32) (m:=64) (z:=227369) (w:=(-417317)) p4051x0_1 p4051x1_3
private theorem p4051x3_4 : Sum (page 4051) 96 32 166071 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4051x4_5 : Sum (page 4051) 128 32 24622 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4051x5_6 : Sum (page 4051) 160 32 7960 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4051x4_6 : Sum (page 4051) 128 64 32582 := join (a:=128) (n:=32) (m:=32) (z:=24622) (w:=7960) p4051x4_5 p4051x5_6
private theorem p4051x3_6 : Sum (page 4051) 96 96 198653 := join (a:=96) (n:=32) (m:=64) (z:=166071) (w:=32582) p4051x3_4 p4051x4_6
private theorem p4051x0_6 : Sum (page 4051) 0 192 8705 := join (a:=0) (n:=96) (m:=96) (z:=(-189948)) (w:=198653) p4051x0_3 p4051x3_6
private theorem p4051x6_7 : Sum (page 4051) 192 32 (-108099) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4051x7_8 : Sum (page 4051) 224 32 119397 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4051x8_9 : Sum (page 4051) 256 32 96905 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4051x7_9 : Sum (page 4051) 224 64 216302 := join (a:=224) (n:=32) (m:=32) (z:=119397) (w:=96905) p4051x7_8 p4051x8_9
private theorem p4051x6_9 : Sum (page 4051) 192 96 108203 := join (a:=192) (n:=32) (m:=64) (z:=(-108099)) (w:=216302) p4051x6_7 p4051x7_9
private theorem p4051x9_10 : Sum (page 4051) 288 32 (-171904) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4051x10_11 : Sum (page 4051) 320 32 (-55492) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4051x11_12 : Sum (page 4051) 352 17 114869 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4051x10_12 : Sum (page 4051) 320 49 59377 := join (a:=320) (n:=32) (m:=17) (z:=(-55492)) (w:=114869) p4051x10_11 p4051x11_12
private theorem p4051x9_12 : Sum (page 4051) 288 81 (-112527) := join (a:=288) (n:=32) (m:=49) (z:=(-171904)) (w:=59377) p4051x9_10 p4051x10_12
private theorem p4051x6_12 : Sum (page 4051) 192 177 (-4324) := join (a:=192) (n:=96) (m:=81) (z:=108203) (w:=(-112527)) p4051x6_9 p4051x9_12
private theorem p4051x0_12 : Sum (page 4051) 0 369 4381 := join (a:=0) (n:=192) (m:=177) (z:=8705) (w:=(-4324)) p4051x0_6 p4051x6_12
private theorem r4051 : Mixed 4051 4052 := rect_one (certify (K:=653) (blocks:=369) (s:=4109) (t:=4381) (by decide +kernel) s4051x0_4 p4051x0_12 (by decide +kernel))
private theorem g4051 : Mixed 4052 4057 := from_sparse (skip_interval (n:=5) (w:=0x8028080604) (by decide +kernel))
private theorem s4057x0_1 : Sum (candidate 4057) 1 192 (-1431) := checked (by decide +kernel)
private theorem s4057x1_2 : Sum (candidate 4057) 193 192 6352 := checked (by decide +kernel)
private theorem s4057x0_2 : Sum (candidate 4057) 1 384 4921 := join (a:=1) (n:=192) (m:=192) (z:=(-1431)) (w:=6352) s4057x0_1 s4057x1_2
private theorem s4057x2_3 : Sum (candidate 4057) 385 192 (-5374) := checked (by decide +kernel)
private theorem s4057x3_4 : Sum (candidate 4057) 577 78 4883 := checked (by decide +kernel)
private theorem s4057x2_4 : Sum (candidate 4057) 385 270 (-491) := join (a:=385) (n:=192) (m:=78) (z:=(-5374)) (w:=4883) s4057x2_3 s4057x3_4
private theorem s4057x0_4 : Sum (candidate 4057) 1 654 4430 := join (a:=1) (n:=384) (m:=270) (z:=4921) (w:=(-491)) s4057x0_2 s4057x2_4
private theorem p4057x0_1 : Sum (page 4057) 0 32 227045 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4057x1_2 : Sum (page 4057) 32 32 (-182959) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4057x2_3 : Sum (page 4057) 64 32 (-233836) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4057x1_3 : Sum (page 4057) 32 64 (-416795) := join (a:=32) (n:=32) (m:=32) (z:=(-182959)) (w:=(-233836)) p4057x1_2 p4057x2_3
private theorem p4057x0_3 : Sum (page 4057) 0 96 (-189750) := join (a:=0) (n:=32) (m:=64) (z:=227045) (w:=(-416795)) p4057x0_1 p4057x1_3
private theorem p4057x3_4 : Sum (page 4057) 96 32 165818 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4057x4_5 : Sum (page 4057) 128 32 24675 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4057x5_6 : Sum (page 4057) 160 32 7897 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4057x4_6 : Sum (page 4057) 128 64 32572 := join (a:=128) (n:=32) (m:=32) (z:=24675) (w:=7897) p4057x4_5 p4057x5_6
private theorem p4057x3_6 : Sum (page 4057) 96 96 198390 := join (a:=96) (n:=32) (m:=64) (z:=165818) (w:=32572) p4057x3_4 p4057x4_6
private theorem p4057x0_6 : Sum (page 4057) 0 192 8640 := join (a:=0) (n:=96) (m:=96) (z:=(-189750)) (w:=198390) p4057x0_3 p4057x3_6
private theorem p4057x6_7 : Sum (page 4057) 192 32 (-108018) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4057x7_8 : Sum (page 4057) 224 32 119202 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4057x8_9 : Sum (page 4057) 256 32 96678 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4057x7_9 : Sum (page 4057) 224 64 215880 := join (a:=224) (n:=32) (m:=32) (z:=119202) (w:=96678) p4057x7_8 p4057x8_9
private theorem p4057x6_9 : Sum (page 4057) 192 96 107862 := join (a:=192) (n:=32) (m:=64) (z:=(-108018)) (w:=215880) p4057x6_7 p4057x7_9
private theorem p4057x9_10 : Sum (page 4057) 288 32 (-171727) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4057x10_11 : Sum (page 4057) 320 32 (-55423) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4057x11_12 : Sum (page 4057) 352 16 101641 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4057x10_12 : Sum (page 4057) 320 48 46218 := join (a:=320) (n:=32) (m:=16) (z:=(-55423)) (w:=101641) p4057x10_11 p4057x11_12
private theorem p4057x9_12 : Sum (page 4057) 288 80 (-125509) := join (a:=288) (n:=32) (m:=48) (z:=(-171727)) (w:=46218) p4057x9_10 p4057x10_12
private theorem p4057x6_12 : Sum (page 4057) 192 176 (-17647) := join (a:=192) (n:=96) (m:=80) (z:=107862) (w:=(-125509)) p4057x6_9 p4057x9_12
private theorem p4057x0_12 : Sum (page 4057) 0 368 (-9007) := join (a:=0) (n:=192) (m:=176) (z:=8640) (w:=(-17647)) p4057x0_6 p4057x6_12
private theorem r4057 : Mixed 4057 4058 := rect_one (certify (K:=654) (blocks:=368) (s:=4430) (t:=(-9007)) (by decide +kernel) s4057x0_4 p4057x0_12 (by decide +kernel))
private theorem g4057 : Mixed 4058 4073 := from_sparse (skip_interval (n:=15) (w:=0x2006020681062020188022020f8101202) (by decide +kernel))
private theorem s4073x0_1 : Sum (candidate 4073) 1 192 (-1827) := checked (by decide +kernel)
private theorem s4073x1_2 : Sum (candidate 4073) 193 192 6112 := checked (by decide +kernel)
private theorem s4073x0_2 : Sum (candidate 4073) 1 384 4285 := join (a:=1) (n:=192) (m:=192) (z:=(-1827)) (w:=6112) s4073x0_1 s4073x1_2
private theorem s4073x2_3 : Sum (candidate 4073) 385 192 (-5026) := checked (by decide +kernel)
private theorem s4073x3_4 : Sum (candidate 4073) 577 75 4724 := checked (by decide +kernel)
private theorem s4073x2_4 : Sum (candidate 4073) 385 267 (-302) := join (a:=385) (n:=192) (m:=75) (z:=(-5026)) (w:=4724) s4073x2_3 s4073x3_4
private theorem s4073x0_4 : Sum (candidate 4073) 1 651 3983 := join (a:=1) (n:=384) (m:=267) (z:=4285) (w:=(-302)) s4073x0_2 s4073x2_4
private theorem p4073x0_1 : Sum (page 4073) 0 32 226178 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4073x1_2 : Sum (page 4073) 32 32 (-182263) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4073x2_3 : Sum (page 4073) 64 32 (-232871) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4073x1_3 : Sum (page 4073) 32 64 (-415134) := join (a:=32) (n:=32) (m:=32) (z:=(-182263)) (w:=(-232871)) p4073x1_2 p4073x2_3
private theorem p4073x0_3 : Sum (page 4073) 0 96 (-188956) := join (a:=0) (n:=32) (m:=64) (z:=226178) (w:=(-415134)) p4073x0_1 p4073x1_3
private theorem p4073x3_4 : Sum (page 4073) 96 32 165186 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4073x4_5 : Sum (page 4073) 128 32 24606 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4073x5_6 : Sum (page 4073) 160 32 8030 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4073x4_6 : Sum (page 4073) 128 64 32636 := join (a:=128) (n:=32) (m:=32) (z:=24606) (w:=8030) p4073x4_5 p4073x5_6
private theorem p4073x3_6 : Sum (page 4073) 96 96 197822 := join (a:=96) (n:=32) (m:=64) (z:=165186) (w:=32636) p4073x3_4 p4073x4_6
private theorem p4073x0_6 : Sum (page 4073) 0 192 8866 := join (a:=0) (n:=96) (m:=96) (z:=(-188956)) (w:=197822) p4073x0_3 p4073x3_6
private theorem p4073x6_7 : Sum (page 4073) 192 32 (-107562) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4073x7_8 : Sum (page 4073) 224 32 118716 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4073x8_9 : Sum (page 4073) 256 32 96363 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4073x7_9 : Sum (page 4073) 224 64 215079 := join (a:=224) (n:=32) (m:=32) (z:=118716) (w:=96363) p4073x7_8 p4073x8_9
private theorem p4073x6_9 : Sum (page 4073) 192 96 107517 := join (a:=192) (n:=32) (m:=64) (z:=(-107562)) (w:=215079) p4073x6_7 p4073x7_9
private theorem p4073x9_10 : Sum (page 4073) 288 32 (-171003) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4073x10_11 : Sum (page 4073) 320 32 (-55206) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4073x11_12 : Sum (page 4073) 352 16 101287 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4073x10_12 : Sum (page 4073) 320 48 46081 := join (a:=320) (n:=32) (m:=16) (z:=(-55206)) (w:=101287) p4073x10_11 p4073x11_12
private theorem p4073x9_12 : Sum (page 4073) 288 80 (-124922) := join (a:=288) (n:=32) (m:=48) (z:=(-171003)) (w:=46081) p4073x9_10 p4073x10_12
private theorem p4073x6_12 : Sum (page 4073) 192 176 (-17405) := join (a:=192) (n:=96) (m:=80) (z:=107517) (w:=(-124922)) p4073x6_9 p4073x9_12
private theorem p4073x0_12 : Sum (page 4073) 0 368 (-8539) := join (a:=0) (n:=192) (m:=176) (z:=8866) (w:=(-17405)) p4073x0_6 p4073x6_12
private theorem r4073 : Mixed 4073 4074 := rect_one (certify (K:=651) (blocks:=368) (s:=3983) (t:=(-8539)) (by decide +kernel) s4073x0_4 p4073x0_12 (by decide +kernel))
private theorem g4073 : Mixed 4074 4079 := from_sparse (skip_interval (n:=5) (w:=0x20d8103202) (by decide +kernel))
private theorem s4079x0_1 : Sum (candidate 4079) 1 192 (-1489) := checked (by decide +kernel)
private theorem s4079x1_2 : Sum (candidate 4079) 193 192 6154 := checked (by decide +kernel)
private theorem s4079x0_2 : Sum (candidate 4079) 1 384 4665 := join (a:=1) (n:=192) (m:=192) (z:=(-1489)) (w:=6154) s4079x0_1 s4079x1_2
private theorem s4079x2_3 : Sum (candidate 4079) 385 192 (-5205) := checked (by decide +kernel)
private theorem s4079x3_4 : Sum (candidate 4079) 577 76 4544 := checked (by decide +kernel)
private theorem s4079x2_4 : Sum (candidate 4079) 385 268 (-661) := join (a:=385) (n:=192) (m:=76) (z:=(-5205)) (w:=4544) s4079x2_3 s4079x3_4
private theorem s4079x0_4 : Sum (candidate 4079) 1 652 4004 := join (a:=1) (n:=384) (m:=268) (z:=4665) (w:=(-661)) s4079x0_2 s4079x2_4
private theorem p4079x0_1 : Sum (page 4079) 0 32 225851 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4079x1_2 : Sum (page 4079) 32 32 (-181987) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4079x2_3 : Sum (page 4079) 64 32 (-232571) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4079x1_3 : Sum (page 4079) 32 64 (-414558) := join (a:=32) (n:=32) (m:=32) (z:=(-181987)) (w:=(-232571)) p4079x1_2 p4079x2_3
private theorem p4079x0_3 : Sum (page 4079) 0 96 (-188707) := join (a:=0) (n:=32) (m:=64) (z:=225851) (w:=(-414558)) p4079x0_1 p4079x1_3
private theorem p4079x3_4 : Sum (page 4079) 96 32 164938 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4079x4_5 : Sum (page 4079) 128 32 24504 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4079x5_6 : Sum (page 4079) 160 32 8000 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4079x4_6 : Sum (page 4079) 128 64 32504 := join (a:=128) (n:=32) (m:=32) (z:=24504) (w:=8000) p4079x4_5 p4079x5_6
private theorem p4079x3_6 : Sum (page 4079) 96 96 197442 := join (a:=96) (n:=32) (m:=64) (z:=164938) (w:=32504) p4079x3_4 p4079x4_6
private theorem p4079x0_6 : Sum (page 4079) 0 192 8735 := join (a:=0) (n:=96) (m:=96) (z:=(-188707)) (w:=197442) p4079x0_3 p4079x3_6
private theorem p4079x6_7 : Sum (page 4079) 192 32 (-107356) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4079x7_8 : Sum (page 4079) 224 32 118515 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4079x8_9 : Sum (page 4079) 256 32 96235 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4079x7_9 : Sum (page 4079) 224 64 214750 := join (a:=224) (n:=32) (m:=32) (z:=118515) (w:=96235) p4079x7_8 p4079x8_9
private theorem p4079x6_9 : Sum (page 4079) 192 96 107394 := join (a:=192) (n:=32) (m:=64) (z:=(-107356)) (w:=214750) p4079x6_7 p4079x7_9
private theorem p4079x9_10 : Sum (page 4079) 288 32 (-170697) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4079x10_11 : Sum (page 4079) 320 32 (-55129) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4079x11_12 : Sum (page 4079) 352 15 106346 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4079x10_12 : Sum (page 4079) 320 47 51217 := join (a:=320) (n:=32) (m:=15) (z:=(-55129)) (w:=106346) p4079x10_11 p4079x11_12
private theorem p4079x9_12 : Sum (page 4079) 288 79 (-119480) := join (a:=288) (n:=32) (m:=47) (z:=(-170697)) (w:=51217) p4079x9_10 p4079x10_12
private theorem p4079x6_12 : Sum (page 4079) 192 175 (-12086) := join (a:=192) (n:=96) (m:=79) (z:=107394) (w:=(-119480)) p4079x6_9 p4079x9_12
private theorem p4079x0_12 : Sum (page 4079) 0 367 (-3351) := join (a:=0) (n:=192) (m:=175) (z:=8735) (w:=(-12086)) p4079x0_6 p4079x6_12
private theorem r4079 : Mixed 4079 4080 := rect_one (certify (K:=652) (blocks:=367) (s:=4004) (t:=(-3351)) (by decide +kernel) s4079x0_4 p4079x0_12 (by decide +kernel))
private theorem g4079 : Mixed 4080 4091 := from_sparse (skip_interval (n:=11) (w:=0x806081e8080a04018080e10) (by decide +kernel))
private theorem s4091x0_1 : Sum (candidate 4091) 1 192 (-1564) := checked (by decide +kernel)
private theorem s4091x1_2 : Sum (candidate 4091) 193 192 6070 := checked (by decide +kernel)
private theorem s4091x0_2 : Sum (candidate 4091) 1 384 4506 := join (a:=1) (n:=192) (m:=192) (z:=(-1564)) (w:=6070) s4091x0_1 s4091x1_2
private theorem s4091x2_3 : Sum (candidate 4091) 385 192 (-4711) := checked (by decide +kernel)
private theorem s4091x3_4 : Sum (candidate 4091) 577 74 4241 := checked (by decide +kernel)
private theorem s4091x2_4 : Sum (candidate 4091) 385 266 (-470) := join (a:=385) (n:=192) (m:=74) (z:=(-4711)) (w:=4241) s4091x2_3 s4091x3_4
private theorem s4091x0_4 : Sum (candidate 4091) 1 650 4036 := join (a:=1) (n:=384) (m:=266) (z:=4506) (w:=(-470)) s4091x0_2 s4091x2_4
private theorem p4091x0_1 : Sum (page 4091) 0 32 225235 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4091x1_2 : Sum (page 4091) 32 32 (-181512) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4091x2_3 : Sum (page 4091) 64 32 (-231776) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4091x1_3 : Sum (page 4091) 32 64 (-413288) := join (a:=32) (n:=32) (m:=32) (z:=(-181512)) (w:=(-231776)) p4091x1_2 p4091x2_3
private theorem p4091x0_3 : Sum (page 4091) 0 96 (-188053) := join (a:=0) (n:=32) (m:=64) (z:=225235) (w:=(-413288)) p4091x0_1 p4091x1_3
private theorem p4091x3_4 : Sum (page 4091) 96 32 164432 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4091x4_5 : Sum (page 4091) 128 32 24462 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4091x5_6 : Sum (page 4091) 160 32 7916 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4091x4_6 : Sum (page 4091) 128 64 32378 := join (a:=128) (n:=32) (m:=32) (z:=24462) (w:=7916) p4091x4_5 p4091x5_6
private theorem p4091x3_6 : Sum (page 4091) 96 96 196810 := join (a:=96) (n:=32) (m:=64) (z:=164432) (w:=32378) p4091x3_4 p4091x4_6
private theorem p4091x0_6 : Sum (page 4091) 0 192 8757 := join (a:=0) (n:=96) (m:=96) (z:=(-188053)) (w:=196810) p4091x0_3 p4091x3_6
private theorem p4091x6_7 : Sum (page 4091) 192 32 (-107079) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4091x7_8 : Sum (page 4091) 224 32 118180 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4091x8_9 : Sum (page 4091) 256 32 95923 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4091x7_9 : Sum (page 4091) 224 64 214103 := join (a:=224) (n:=32) (m:=32) (z:=118180) (w:=95923) p4091x7_8 p4091x8_9
private theorem p4091x6_9 : Sum (page 4091) 192 96 107024 := join (a:=192) (n:=32) (m:=64) (z:=(-107079)) (w:=214103) p4091x6_7 p4091x7_9
private theorem p4091x9_10 : Sum (page 4091) 288 32 (-170252) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4091x10_11 : Sum (page 4091) 320 32 (-54965) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4091x11_12 : Sum (page 4091) 352 15 106051 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4091x10_12 : Sum (page 4091) 320 47 51086 := join (a:=320) (n:=32) (m:=15) (z:=(-54965)) (w:=106051) p4091x10_11 p4091x11_12
private theorem p4091x9_12 : Sum (page 4091) 288 79 (-119166) := join (a:=288) (n:=32) (m:=47) (z:=(-170252)) (w:=51086) p4091x9_10 p4091x10_12
private theorem p4091x6_12 : Sum (page 4091) 192 175 (-12142) := join (a:=192) (n:=96) (m:=79) (z:=107024) (w:=(-119166)) p4091x6_9 p4091x9_12
private theorem p4091x0_12 : Sum (page 4091) 0 367 (-3385) := join (a:=0) (n:=192) (m:=175) (z:=8757) (w:=(-12142)) p4091x0_6 p4091x6_12
private theorem r4091 : Mixed 4091 4092 := rect_one (certify (K:=650) (blocks:=367) (s:=4036) (t:=(-3385)) (by decide +kernel) s4091x0_4 p4091x0_12 (by decide +kernel))
private theorem g4091 : Mixed 4092 4093 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s4093x0_1 : Sum (candidate 4093) 1 192 (-1569) := checked (by decide +kernel)
private theorem s4093x1_2 : Sum (candidate 4093) 193 192 6155 := checked (by decide +kernel)
private theorem s4093x0_2 : Sum (candidate 4093) 1 384 4586 := join (a:=1) (n:=192) (m:=192) (z:=(-1569)) (w:=6155) s4093x0_1 s4093x1_2
private theorem s4093x2_3 : Sum (candidate 4093) 385 192 (-4723) := checked (by decide +kernel)
private theorem s4093x3_4 : Sum (candidate 4093) 577 74 4278 := checked (by decide +kernel)
private theorem s4093x2_4 : Sum (candidate 4093) 385 266 (-445) := join (a:=385) (n:=192) (m:=74) (z:=(-4723)) (w:=4278) s4093x2_3 s4093x3_4
private theorem s4093x0_4 : Sum (candidate 4093) 1 650 4141 := join (a:=1) (n:=384) (m:=266) (z:=4586) (w:=(-445)) s4093x0_2 s4093x2_4
private theorem p4093x0_1 : Sum (page 4093) 0 32 225052 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4093x1_2 : Sum (page 4093) 32 32 (-181431) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4093x2_3 : Sum (page 4093) 64 32 (-231741) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4093x1_3 : Sum (page 4093) 32 64 (-413172) := join (a:=32) (n:=32) (m:=32) (z:=(-181431)) (w:=(-231741)) p4093x1_2 p4093x2_3
private theorem p4093x0_3 : Sum (page 4093) 0 96 (-188120) := join (a:=0) (n:=32) (m:=64) (z:=225052) (w:=(-413172)) p4093x0_1 p4093x1_3
private theorem p4093x3_4 : Sum (page 4093) 96 32 164371 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4093x4_5 : Sum (page 4093) 128 32 24427 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4093x5_6 : Sum (page 4093) 160 32 7941 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4093x4_6 : Sum (page 4093) 128 64 32368 := join (a:=128) (n:=32) (m:=32) (z:=24427) (w:=7941) p4093x4_5 p4093x5_6
private theorem p4093x3_6 : Sum (page 4093) 96 96 196739 := join (a:=96) (n:=32) (m:=64) (z:=164371) (w:=32368) p4093x3_4 p4093x4_6
private theorem p4093x0_6 : Sum (page 4093) 0 192 8619 := join (a:=0) (n:=96) (m:=96) (z:=(-188120)) (w:=196739) p4093x0_3 p4093x3_6
private theorem p4093x6_7 : Sum (page 4093) 192 32 (-107044) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4093x7_8 : Sum (page 4093) 224 32 118113 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4093x8_9 : Sum (page 4093) 256 32 95920 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4093x7_9 : Sum (page 4093) 224 64 214033 := join (a:=224) (n:=32) (m:=32) (z:=118113) (w:=95920) p4093x7_8 p4093x8_9
private theorem p4093x6_9 : Sum (page 4093) 192 96 106989 := join (a:=192) (n:=32) (m:=64) (z:=(-107044)) (w:=214033) p4093x6_7 p4093x7_9
private theorem p4093x9_10 : Sum (page 4093) 288 32 (-170179) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4093x10_11 : Sum (page 4093) 320 32 (-54871) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4093x11_12 : Sum (page 4093) 352 15 105952 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4093x10_12 : Sum (page 4093) 320 47 51081 := join (a:=320) (n:=32) (m:=15) (z:=(-54871)) (w:=105952) p4093x10_11 p4093x11_12
private theorem p4093x9_12 : Sum (page 4093) 288 79 (-119098) := join (a:=288) (n:=32) (m:=47) (z:=(-170179)) (w:=51081) p4093x9_10 p4093x10_12
private theorem p4093x6_12 : Sum (page 4093) 192 175 (-12109) := join (a:=192) (n:=96) (m:=79) (z:=106989) (w:=(-119098)) p4093x6_9 p4093x9_12
private theorem p4093x0_12 : Sum (page 4093) 0 367 (-3490) := join (a:=0) (n:=192) (m:=175) (z:=8619) (w:=(-12109)) p4093x0_6 p4093x6_12
private theorem r4093 : Mixed 4093 4094 := rect_one (certify (K:=650) (blocks:=367) (s:=4141) (t:=(-3490)) (by decide +kernel) s4093x0_4 p4093x0_12 (by decide +kernel))
private theorem g4093 : Mixed 4094 4096 := from_sparse (skip_interval (n:=2) (w:=0x1202) (by decide +kernel))
private theorem s4096x0_1 : Sum (candidate 4096) 1 192 (-1993) := checked (by decide +kernel)
private theorem s4096x1_2 : Sum (candidate 4096) 193 192 6440 := checked (by decide +kernel)
private theorem s4096x0_2 : Sum (candidate 4096) 1 384 4447 := join (a:=1) (n:=192) (m:=192) (z:=(-1993)) (w:=6440) s4096x0_1 s4096x1_2
private theorem s4096x2_3 : Sum (candidate 4096) 385 192 (-4515) := checked (by decide +kernel)
private theorem s4096x3_4 : Sum (candidate 4096) 577 73 4166 := checked (by decide +kernel)
private theorem s4096x2_4 : Sum (candidate 4096) 385 265 (-349) := join (a:=385) (n:=192) (m:=73) (z:=(-4515)) (w:=4166) s4096x2_3 s4096x3_4
private theorem s4096x0_4 : Sum (candidate 4096) 1 649 4098 := join (a:=1) (n:=384) (m:=265) (z:=4447) (w:=(-349)) s4096x0_2 s4096x2_4
private theorem p4096x0_1 : Sum (page 4096) 0 32 224884 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4096x1_2 : Sum (page 4096) 32 32 (-181199) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4096x2_3 : Sum (page 4096) 64 32 (-231575) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4096x1_3 : Sum (page 4096) 32 64 (-412774) := join (a:=32) (n:=32) (m:=32) (z:=(-181199)) (w:=(-231575)) p4096x1_2 p4096x2_3
private theorem p4096x0_3 : Sum (page 4096) 0 96 (-187890) := join (a:=0) (n:=32) (m:=64) (z:=224884) (w:=(-412774)) p4096x0_1 p4096x1_3
private theorem p4096x3_4 : Sum (page 4096) 96 32 164246 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4096x4_5 : Sum (page 4096) 128 32 24399 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4096x5_6 : Sum (page 4096) 160 32 7918 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4096x4_6 : Sum (page 4096) 128 64 32317 := join (a:=128) (n:=32) (m:=32) (z:=24399) (w:=7918) p4096x4_5 p4096x5_6
private theorem p4096x3_6 : Sum (page 4096) 96 96 196563 := join (a:=96) (n:=32) (m:=64) (z:=164246) (w:=32317) p4096x3_4 p4096x4_6
private theorem p4096x0_6 : Sum (page 4096) 0 192 8673 := join (a:=0) (n:=96) (m:=96) (z:=(-187890)) (w:=196563) p4096x0_3 p4096x3_6
private theorem p4096x6_7 : Sum (page 4096) 192 32 (-106888) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4096x7_8 : Sum (page 4096) 224 32 118051 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4096x8_9 : Sum (page 4096) 256 32 95758 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4096x7_9 : Sum (page 4096) 224 64 213809 := join (a:=224) (n:=32) (m:=32) (z:=118051) (w:=95758) p4096x7_8 p4096x8_9
private theorem p4096x6_9 : Sum (page 4096) 192 96 106921 := join (a:=192) (n:=32) (m:=64) (z:=(-106888)) (w:=213809) p4096x6_7 p4096x7_9
private theorem p4096x9_10 : Sum (page 4096) 288 32 (-170061) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4096x10_11 : Sum (page 4096) 320 32 (-54908) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4096x11_12 : Sum (page 4096) 352 15 105927 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4096x10_12 : Sum (page 4096) 320 47 51019 := join (a:=320) (n:=32) (m:=15) (z:=(-54908)) (w:=105927) p4096x10_11 p4096x11_12
private theorem p4096x9_12 : Sum (page 4096) 288 79 (-119042) := join (a:=288) (n:=32) (m:=47) (z:=(-170061)) (w:=51019) p4096x9_10 p4096x10_12
private theorem p4096x6_12 : Sum (page 4096) 192 175 (-12121) := join (a:=192) (n:=96) (m:=79) (z:=106921) (w:=(-119042)) p4096x6_9 p4096x9_12
private theorem p4096x0_12 : Sum (page 4096) 0 367 (-3448) := join (a:=0) (n:=192) (m:=175) (z:=8673) (w:=(-12121)) p4096x0_6 p4096x6_12
private theorem r4096 : Mixed 4096 4097 := rect_one (certify (K:=649) (blocks:=367) (s:=4098) (t:=(-3448)) (by decide +kernel) s4096x0_4 p4096x0_12 (by decide +kernel))
private theorem g4096 : Mixed 4097 4099 := from_sparse (skip_interval (n:=2) (w:=0x411) (by decide +kernel))
private theorem s4099x0_1 : Sum (candidate 4099) 1 192 (-2053) := checked (by decide +kernel)
private theorem s4099x1_2 : Sum (candidate 4099) 193 192 6545 := checked (by decide +kernel)
private theorem s4099x0_2 : Sum (candidate 4099) 1 384 4492 := join (a:=1) (n:=192) (m:=192) (z:=(-2053)) (w:=6545) s4099x0_1 s4099x1_2
private theorem s4099x2_3 : Sum (candidate 4099) 385 192 (-4588) := checked (by decide +kernel)
private theorem s4099x3_4 : Sum (candidate 4099) 577 73 4136 := checked (by decide +kernel)
private theorem s4099x2_4 : Sum (candidate 4099) 385 265 (-452) := join (a:=385) (n:=192) (m:=73) (z:=(-4588)) (w:=4136) s4099x2_3 s4099x3_4
private theorem s4099x0_4 : Sum (candidate 4099) 1 649 4040 := join (a:=1) (n:=384) (m:=265) (z:=4492) (w:=(-452)) s4099x0_2 s4099x2_4
private theorem p4099x0_1 : Sum (page 4099) 0 32 224733 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4099x1_2 : Sum (page 4099) 32 32 (-181016) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4099x2_3 : Sum (page 4099) 64 32 (-231378) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4099x1_3 : Sum (page 4099) 32 64 (-412394) := join (a:=32) (n:=32) (m:=32) (z:=(-181016)) (w:=(-231378)) p4099x1_2 p4099x2_3
private theorem p4099x0_3 : Sum (page 4099) 0 96 (-187661) := join (a:=0) (n:=32) (m:=64) (z:=224733) (w:=(-412394)) p4099x0_1 p4099x1_3
private theorem p4099x3_4 : Sum (page 4099) 96 32 164051 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4099x4_5 : Sum (page 4099) 128 32 24318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4099x5_6 : Sum (page 4099) 160 32 7938 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4099x4_6 : Sum (page 4099) 128 64 32256 := join (a:=128) (n:=32) (m:=32) (z:=24318) (w:=7938) p4099x4_5 p4099x5_6
private theorem p4099x3_6 : Sum (page 4099) 96 96 196307 := join (a:=96) (n:=32) (m:=64) (z:=164051) (w:=32256) p4099x3_4 p4099x4_6
private theorem p4099x0_6 : Sum (page 4099) 0 192 8646 := join (a:=0) (n:=96) (m:=96) (z:=(-187661)) (w:=196307) p4099x0_3 p4099x3_6
private theorem p4099x6_7 : Sum (page 4099) 192 32 (-106879) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4099x7_8 : Sum (page 4099) 224 32 117958 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4099x8_9 : Sum (page 4099) 256 32 95784 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4099x7_9 : Sum (page 4099) 224 64 213742 := join (a:=224) (n:=32) (m:=32) (z:=117958) (w:=95784) p4099x7_8 p4099x8_9
private theorem p4099x6_9 : Sum (page 4099) 192 96 106863 := join (a:=192) (n:=32) (m:=64) (z:=(-106879)) (w:=213742) p4099x6_7 p4099x7_9
private theorem p4099x9_10 : Sum (page 4099) 288 32 (-169926) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4099x10_11 : Sum (page 4099) 320 32 (-54780) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4099x11_12 : Sum (page 4099) 352 15 105807 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4099x10_12 : Sum (page 4099) 320 47 51027 := join (a:=320) (n:=32) (m:=15) (z:=(-54780)) (w:=105807) p4099x10_11 p4099x11_12
private theorem p4099x9_12 : Sum (page 4099) 288 79 (-118899) := join (a:=288) (n:=32) (m:=47) (z:=(-169926)) (w:=51027) p4099x9_10 p4099x10_12
private theorem p4099x6_12 : Sum (page 4099) 192 175 (-12036) := join (a:=192) (n:=96) (m:=79) (z:=106863) (w:=(-118899)) p4099x6_9 p4099x9_12
private theorem p4099x0_12 : Sum (page 4099) 0 367 (-3390) := join (a:=0) (n:=192) (m:=175) (z:=8646) (w:=(-12036)) p4099x0_6 p4099x6_12
private theorem r4099 : Mixed 4099 4100 := rect_one (certify (K:=649) (blocks:=367) (s:=4040) (t:=(-3390)) (by decide +kernel) s4099x0_4 p4099x0_12 (by decide +kernel))
private theorem g4099 : Mixed 4100 4111 := from_sparse (skip_interval (n:=11) (w:=0x80e04018080a08058080604) (by decide +kernel))
private theorem s4111x0_1 : Sum (candidate 4111) 1 192 (-2035) := checked (by decide +kernel)
private theorem s4111x1_2 : Sum (candidate 4111) 193 192 6490 := checked (by decide +kernel)
private theorem s4111x0_2 : Sum (candidate 4111) 1 384 4455 := join (a:=1) (n:=192) (m:=192) (z:=(-2035)) (w:=6490) s4111x0_1 s4111x1_2
private theorem s4111x2_3 : Sum (candidate 4111) 385 192 (-4199) := checked (by decide +kernel)
private theorem s4111x3_4 : Sum (candidate 4111) 577 73 3870 := checked (by decide +kernel)
private theorem s4111x2_4 : Sum (candidate 4111) 385 265 (-329) := join (a:=385) (n:=192) (m:=73) (z:=(-4199)) (w:=3870) s4111x2_3 s4111x3_4
private theorem s4111x0_4 : Sum (candidate 4111) 1 649 4126 := join (a:=1) (n:=384) (m:=265) (z:=4455) (w:=(-329)) s4111x0_2 s4111x2_4
private theorem p4111x0_1 : Sum (page 4111) 0 32 224117 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4111x1_2 : Sum (page 4111) 32 32 (-180540) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4111x2_3 : Sum (page 4111) 64 32 (-230724) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4111x1_3 : Sum (page 4111) 32 64 (-411264) := join (a:=32) (n:=32) (m:=32) (z:=(-180540)) (w:=(-230724)) p4111x1_2 p4111x2_3
private theorem p4111x0_3 : Sum (page 4111) 0 96 (-187147) := join (a:=0) (n:=32) (m:=64) (z:=224117) (w:=(-411264)) p4111x0_1 p4111x1_3
private theorem p4111x3_4 : Sum (page 4111) 96 32 163615 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4111x4_5 : Sum (page 4111) 128 32 24339 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4111x5_6 : Sum (page 4111) 160 32 7867 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4111x4_6 : Sum (page 4111) 128 64 32206 := join (a:=128) (n:=32) (m:=32) (z:=24339) (w:=7867) p4111x4_5 p4111x5_6
private theorem p4111x3_6 : Sum (page 4111) 96 96 195821 := join (a:=96) (n:=32) (m:=64) (z:=163615) (w:=32206) p4111x3_4 p4111x4_6
private theorem p4111x0_6 : Sum (page 4111) 0 192 8674 := join (a:=0) (n:=96) (m:=96) (z:=(-187147)) (w:=195821) p4111x0_3 p4111x3_6
private theorem p4111x6_7 : Sum (page 4111) 192 32 (-106558) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4111x7_8 : Sum (page 4111) 224 32 117634 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4111x8_9 : Sum (page 4111) 256 32 95373 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4111x7_9 : Sum (page 4111) 224 64 213007 := join (a:=224) (n:=32) (m:=32) (z:=117634) (w:=95373) p4111x7_8 p4111x8_9
private theorem p4111x6_9 : Sum (page 4111) 192 96 106449 := join (a:=192) (n:=32) (m:=64) (z:=(-106558)) (w:=213007) p4111x6_7 p4111x7_9
private theorem p4111x9_10 : Sum (page 4111) 288 32 (-169432) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4111x10_11 : Sum (page 4111) 320 32 (-54644) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4111x11_12 : Sum (page 4111) 352 14 123649 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4111x10_12 : Sum (page 4111) 320 46 69005 := join (a:=320) (n:=32) (m:=14) (z:=(-54644)) (w:=123649) p4111x10_11 p4111x11_12
private theorem p4111x9_12 : Sum (page 4111) 288 78 (-100427) := join (a:=288) (n:=32) (m:=46) (z:=(-169432)) (w:=69005) p4111x9_10 p4111x10_12
private theorem p4111x6_12 : Sum (page 4111) 192 174 6022 := join (a:=192) (n:=96) (m:=78) (z:=106449) (w:=(-100427)) p4111x6_9 p4111x9_12
private theorem p4111x0_12 : Sum (page 4111) 0 366 14696 := join (a:=0) (n:=192) (m:=174) (z:=8674) (w:=6022) p4111x0_6 p4111x6_12
private theorem r4111 : Mixed 4111 4112 := rect_one (certify (K:=649) (blocks:=366) (s:=4126) (t:=14696) (by decide +kernel) s4111x0_4 p4111x0_12 (by decide +kernel))
private theorem g4111 : Mixed 4112 4127 := from_sparse (skip_interval (n:=15) (w:=0x80604038081a08018082e04028081210) (by decide +kernel))
private theorem s4127x0_1 : Sum (candidate 4127) 1 192 (-2155) := checked (by decide +kernel)
private theorem s4127x1_2 : Sum (candidate 4127) 193 192 6394 := checked (by decide +kernel)
private theorem s4127x0_2 : Sum (candidate 4127) 1 384 4239 := join (a:=1) (n:=192) (m:=192) (z:=(-2155)) (w:=6394) s4127x0_1 s4127x1_2
private theorem s4127x2_3 : Sum (candidate 4127) 385 192 (-3802) := checked (by decide +kernel)
private theorem s4127x3_4 : Sum (candidate 4127) 577 72 3486 := checked (by decide +kernel)
private theorem s4127x2_4 : Sum (candidate 4127) 385 264 (-316) := join (a:=385) (n:=192) (m:=72) (z:=(-3802)) (w:=3486) s4127x2_3 s4127x3_4
private theorem s4127x0_4 : Sum (candidate 4127) 1 648 3923 := join (a:=1) (n:=384) (m:=264) (z:=4239) (w:=(-316)) s4127x0_2 s4127x2_4
private theorem p4127x0_1 : Sum (page 4127) 0 32 223242 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4127x1_2 : Sum (page 4127) 32 32 (-179898) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4127x2_3 : Sum (page 4127) 64 32 (-229813) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4127x1_3 : Sum (page 4127) 32 64 (-409711) := join (a:=32) (n:=32) (m:=32) (z:=(-179898)) (w:=(-229813)) p4127x1_2 p4127x2_3
private theorem p4127x0_3 : Sum (page 4127) 0 96 (-186469) := join (a:=0) (n:=32) (m:=64) (z:=223242) (w:=(-409711)) p4127x0_1 p4127x1_3
private theorem p4127x3_4 : Sum (page 4127) 96 32 162982 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4127x4_5 : Sum (page 4127) 128 32 24150 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4127x5_6 : Sum (page 4127) 160 32 7845 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4127x4_6 : Sum (page 4127) 128 64 31995 := join (a:=128) (n:=32) (m:=32) (z:=24150) (w:=7845) p4127x4_5 p4127x5_6
private theorem p4127x3_6 : Sum (page 4127) 96 96 194977 := join (a:=96) (n:=32) (m:=64) (z:=162982) (w:=31995) p4127x3_4 p4127x4_6
private theorem p4127x0_6 : Sum (page 4127) 0 192 8508 := join (a:=0) (n:=96) (m:=96) (z:=(-186469)) (w:=194977) p4127x0_3 p4127x3_6
private theorem p4127x6_7 : Sum (page 4127) 192 32 (-106119) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4127x7_8 : Sum (page 4127) 224 32 117203 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4127x8_9 : Sum (page 4127) 256 32 95184 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4127x7_9 : Sum (page 4127) 224 64 212387 := join (a:=224) (n:=32) (m:=32) (z:=117203) (w:=95184) p4127x7_8 p4127x8_9
private theorem p4127x6_9 : Sum (page 4127) 192 96 106268 := join (a:=192) (n:=32) (m:=64) (z:=(-106119)) (w:=212387) p4127x6_7 p4127x7_9
private theorem p4127x9_10 : Sum (page 4127) 288 32 (-168710) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4127x10_11 : Sum (page 4127) 320 32 (-54394) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4127x11_12 : Sum (page 4127) 352 13 110238 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4127x10_12 : Sum (page 4127) 320 45 55844 := join (a:=320) (n:=32) (m:=13) (z:=(-54394)) (w:=110238) p4127x10_11 p4127x11_12
private theorem p4127x9_12 : Sum (page 4127) 288 77 (-112866) := join (a:=288) (n:=32) (m:=45) (z:=(-168710)) (w:=55844) p4127x9_10 p4127x10_12
private theorem p4127x6_12 : Sum (page 4127) 192 173 (-6598) := join (a:=192) (n:=96) (m:=77) (z:=106268) (w:=(-112866)) p4127x6_9 p4127x9_12
private theorem p4127x0_12 : Sum (page 4127) 0 365 1910 := join (a:=0) (n:=192) (m:=173) (z:=8508) (w:=(-6598)) p4127x0_6 p4127x6_12
private theorem r4127 : Mixed 4127 4128 := rect_one (certify (K:=648) (blocks:=365) (s:=3923) (t:=1910) (by decide +kernel) s4127x0_4 p4127x0_12 (by decide +kernel))
private theorem g4127 : Mixed 4128 4129 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s4129x0_1 : Sum (candidate 4129) 1 192 (-2132) := checked (by decide +kernel)
private theorem s4129x1_2 : Sum (candidate 4129) 193 192 6520 := checked (by decide +kernel)
private theorem s4129x0_2 : Sum (candidate 4129) 1 384 4388 := join (a:=1) (n:=192) (m:=192) (z:=(-2132)) (w:=6520) s4129x0_1 s4129x1_2
private theorem s4129x2_3 : Sum (candidate 4129) 385 192 (-3686) := checked (by decide +kernel)
private theorem s4129x3_4 : Sum (candidate 4129) 577 71 3455 := checked (by decide +kernel)
private theorem s4129x2_4 : Sum (candidate 4129) 385 263 (-231) := join (a:=385) (n:=192) (m:=71) (z:=(-3686)) (w:=3455) s4129x2_3 s4129x3_4
private theorem s4129x0_4 : Sum (candidate 4129) 1 647 4157 := join (a:=1) (n:=384) (m:=263) (z:=4388) (w:=(-231)) s4129x0_2 s4129x2_4
private theorem p4129x0_1 : Sum (page 4129) 0 32 223112 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4129x1_2 : Sum (page 4129) 32 32 (-179873) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4129x2_3 : Sum (page 4129) 64 32 (-229703) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4129x1_3 : Sum (page 4129) 32 64 (-409576) := join (a:=32) (n:=32) (m:=32) (z:=(-179873)) (w:=(-229703)) p4129x1_2 p4129x2_3
private theorem p4129x0_3 : Sum (page 4129) 0 96 (-186464) := join (a:=0) (n:=32) (m:=64) (z:=223112) (w:=(-409576)) p4129x0_1 p4129x1_3
private theorem p4129x3_4 : Sum (page 4129) 96 32 162939 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4129x4_5 : Sum (page 4129) 128 32 24194 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4129x5_6 : Sum (page 4129) 160 32 7955 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4129x4_6 : Sum (page 4129) 128 64 32149 := join (a:=128) (n:=32) (m:=32) (z:=24194) (w:=7955) p4129x4_5 p4129x5_6
private theorem p4129x3_6 : Sum (page 4129) 96 96 195088 := join (a:=96) (n:=32) (m:=64) (z:=162939) (w:=32149) p4129x3_4 p4129x4_6
private theorem p4129x0_6 : Sum (page 4129) 0 192 8624 := join (a:=0) (n:=96) (m:=96) (z:=(-186464)) (w:=195088) p4129x0_3 p4129x3_6
private theorem p4129x6_7 : Sum (page 4129) 192 32 (-106075) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4129x7_8 : Sum (page 4129) 224 32 117070 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4129x8_9 : Sum (page 4129) 256 32 94967 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4129x7_9 : Sum (page 4129) 224 64 212037 := join (a:=224) (n:=32) (m:=32) (z:=117070) (w:=94967) p4129x7_8 p4129x8_9
private theorem p4129x6_9 : Sum (page 4129) 192 96 105962 := join (a:=192) (n:=32) (m:=64) (z:=(-106075)) (w:=212037) p4129x6_7 p4129x7_9
private theorem p4129x9_10 : Sum (page 4129) 288 32 (-168648) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4129x10_11 : Sum (page 4129) 320 32 (-54440) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4129x11_12 : Sum (page 4129) 352 13 110169 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4129x10_12 : Sum (page 4129) 320 45 55729 := join (a:=320) (n:=32) (m:=13) (z:=(-54440)) (w:=110169) p4129x10_11 p4129x11_12
private theorem p4129x9_12 : Sum (page 4129) 288 77 (-112919) := join (a:=288) (n:=32) (m:=45) (z:=(-168648)) (w:=55729) p4129x9_10 p4129x10_12
private theorem p4129x6_12 : Sum (page 4129) 192 173 (-6957) := join (a:=192) (n:=96) (m:=77) (z:=105962) (w:=(-112919)) p4129x6_9 p4129x9_12
private theorem p4129x0_12 : Sum (page 4129) 0 365 1667 := join (a:=0) (n:=192) (m:=173) (z:=8624) (w:=(-6957)) p4129x0_6 p4129x6_12
private theorem r4129 : Mixed 4129 4130 := rect_one (certify (K:=647) (blocks:=365) (s:=4157) (t:=1667) (by decide +kernel) s4129x0_4 p4129x0_12 (by decide +kernel))
private theorem g4129 : Mixed 4130 4133 := from_sparse (skip_interval (n:=3) (w:=0x102202) (by decide +kernel))
private theorem s4133x0_1 : Sum (candidate 4133) 1 192 (-1873) := checked (by decide +kernel)
private theorem s4133x1_2 : Sum (candidate 4133) 193 192 6297 := checked (by decide +kernel)
private theorem s4133x0_2 : Sum (candidate 4133) 1 384 4424 := join (a:=1) (n:=192) (m:=192) (z:=(-1873)) (w:=6297) s4133x0_1 s4133x1_2
private theorem s4133x2_3 : Sum (candidate 4133) 385 192 (-3713) := checked (by decide +kernel)
private theorem s4133x3_4 : Sum (candidate 4133) 577 71 3352 := checked (by decide +kernel)
private theorem s4133x2_4 : Sum (candidate 4133) 385 263 (-361) := join (a:=385) (n:=192) (m:=71) (z:=(-3713)) (w:=3352) s4133x2_3 s4133x3_4
private theorem s4133x0_4 : Sum (candidate 4133) 1 647 4063 := join (a:=1) (n:=384) (m:=263) (z:=4424) (w:=(-361)) s4133x0_2 s4133x2_4
private theorem p4133x0_1 : Sum (page 4133) 0 32 222889 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4133x1_2 : Sum (page 4133) 32 32 (-179610) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4133x2_3 : Sum (page 4133) 64 32 (-229481) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4133x1_3 : Sum (page 4133) 32 64 (-409091) := join (a:=32) (n:=32) (m:=32) (z:=(-179610)) (w:=(-229481)) p4133x1_2 p4133x2_3
private theorem p4133x0_3 : Sum (page 4133) 0 96 (-186202) := join (a:=0) (n:=32) (m:=64) (z:=222889) (w:=(-409091)) p4133x0_1 p4133x1_3
private theorem p4133x3_4 : Sum (page 4133) 96 32 162792 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4133x4_5 : Sum (page 4133) 128 32 24184 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4133x5_6 : Sum (page 4133) 160 32 7833 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4133x4_6 : Sum (page 4133) 128 64 32017 := join (a:=128) (n:=32) (m:=32) (z:=24184) (w:=7833) p4133x4_5 p4133x5_6
private theorem p4133x3_6 : Sum (page 4133) 96 96 194809 := join (a:=96) (n:=32) (m:=64) (z:=162792) (w:=32017) p4133x3_4 p4133x4_6
private theorem p4133x0_6 : Sum (page 4133) 0 192 8607 := join (a:=0) (n:=96) (m:=96) (z:=(-186202)) (w:=194809) p4133x0_3 p4133x3_6
private theorem p4133x6_7 : Sum (page 4133) 192 32 (-105994) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4133x7_8 : Sum (page 4133) 224 32 116969 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4133x8_9 : Sum (page 4133) 256 32 94931 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4133x7_9 : Sum (page 4133) 224 64 211900 := join (a:=224) (n:=32) (m:=32) (z:=116969) (w:=94931) p4133x7_8 p4133x8_9
private theorem p4133x6_9 : Sum (page 4133) 192 96 105906 := join (a:=192) (n:=32) (m:=64) (z:=(-105994)) (w:=211900) p4133x6_7 p4133x7_9
private theorem p4133x9_10 : Sum (page 4133) 288 32 (-168483) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4133x10_11 : Sum (page 4133) 320 32 (-54349) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4133x11_12 : Sum (page 4133) 352 13 110080 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4133x10_12 : Sum (page 4133) 320 45 55731 := join (a:=320) (n:=32) (m:=13) (z:=(-54349)) (w:=110080) p4133x10_11 p4133x11_12
private theorem p4133x9_12 : Sum (page 4133) 288 77 (-112752) := join (a:=288) (n:=32) (m:=45) (z:=(-168483)) (w:=55731) p4133x9_10 p4133x10_12
private theorem p4133x6_12 : Sum (page 4133) 192 173 (-6846) := join (a:=192) (n:=96) (m:=77) (z:=105906) (w:=(-112752)) p4133x6_9 p4133x9_12
private theorem p4133x0_12 : Sum (page 4133) 0 365 1761 := join (a:=0) (n:=192) (m:=173) (z:=8607) (w:=(-6846)) p4133x0_6 p4133x6_12
private theorem r4133 : Mixed 4133 4134 := rect_one (certify (K:=647) (blocks:=365) (s:=4063) (t:=1761) (by decide +kernel) s4133x0_4 p4133x0_12 (by decide +kernel))
private theorem g4133 : Mixed 4134 4139 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s4139x0_1 : Sum (candidate 4139) 1 192 (-1969) := checked (by decide +kernel)
private theorem s4139x1_2 : Sum (candidate 4139) 193 192 6389 := checked (by decide +kernel)
private theorem s4139x0_2 : Sum (candidate 4139) 1 384 4420 := join (a:=1) (n:=192) (m:=192) (z:=(-1969)) (w:=6389) s4139x0_1 s4139x1_2
private theorem s4139x2_3 : Sum (candidate 4139) 385 192 (-3541) := checked (by decide +kernel)
private theorem s4139x3_4 : Sum (candidate 4139) 577 70 3229 := checked (by decide +kernel)
private theorem s4139x2_4 : Sum (candidate 4139) 385 262 (-312) := join (a:=385) (n:=192) (m:=70) (z:=(-3541)) (w:=3229) s4139x2_3 s4139x3_4
private theorem s4139x0_4 : Sum (candidate 4139) 1 646 4108 := join (a:=1) (n:=384) (m:=262) (z:=4420) (w:=(-312)) s4139x0_2 s4139x2_4
private theorem p4139x0_1 : Sum (page 4139) 0 32 222552 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4139x1_2 : Sum (page 4139) 32 32 (-179419) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4139x2_3 : Sum (page 4139) 64 32 (-229079) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4139x1_3 : Sum (page 4139) 32 64 (-408498) := join (a:=32) (n:=32) (m:=32) (z:=(-179419)) (w:=(-229079)) p4139x1_2 p4139x2_3
private theorem p4139x0_3 : Sum (page 4139) 0 96 (-185946) := join (a:=0) (n:=32) (m:=64) (z:=222552) (w:=(-408498)) p4139x0_1 p4139x1_3
private theorem p4139x3_4 : Sum (page 4139) 96 32 162565 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4139x4_5 : Sum (page 4139) 128 32 24144 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4139x5_6 : Sum (page 4139) 160 32 7802 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4139x4_6 : Sum (page 4139) 128 64 31946 := join (a:=128) (n:=32) (m:=32) (z:=24144) (w:=7802) p4139x4_5 p4139x5_6
private theorem p4139x3_6 : Sum (page 4139) 96 96 194511 := join (a:=96) (n:=32) (m:=64) (z:=162565) (w:=31946) p4139x3_4 p4139x4_6
private theorem p4139x0_6 : Sum (page 4139) 0 192 8565 := join (a:=0) (n:=96) (m:=96) (z:=(-185946)) (w:=194511) p4139x0_3 p4139x3_6
private theorem p4139x6_7 : Sum (page 4139) 192 32 (-105888) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4139x7_8 : Sum (page 4139) 224 32 116803 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4139x8_9 : Sum (page 4139) 256 32 94772 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4139x7_9 : Sum (page 4139) 224 64 211575 := join (a:=224) (n:=32) (m:=32) (z:=116803) (w:=94772) p4139x7_8 p4139x8_9
private theorem p4139x6_9 : Sum (page 4139) 192 96 105687 := join (a:=192) (n:=32) (m:=64) (z:=(-105888)) (w:=211575) p4139x6_7 p4139x7_9
private theorem p4139x9_10 : Sum (page 4139) 288 32 (-168210) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4139x10_11 : Sum (page 4139) 320 32 (-54244) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4139x11_12 : Sum (page 4139) 352 13 109909 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4139x10_12 : Sum (page 4139) 320 45 55665 := join (a:=320) (n:=32) (m:=13) (z:=(-54244)) (w:=109909) p4139x10_11 p4139x11_12
private theorem p4139x9_12 : Sum (page 4139) 288 77 (-112545) := join (a:=288) (n:=32) (m:=45) (z:=(-168210)) (w:=55665) p4139x9_10 p4139x10_12
private theorem p4139x6_12 : Sum (page 4139) 192 173 (-6858) := join (a:=192) (n:=96) (m:=77) (z:=105687) (w:=(-112545)) p4139x6_9 p4139x9_12
private theorem p4139x0_12 : Sum (page 4139) 0 365 1707 := join (a:=0) (n:=192) (m:=173) (z:=8565) (w:=(-6858)) p4139x0_6 p4139x6_12
private theorem r4139 : Mixed 4139 4140 := rect_one (certify (K:=646) (blocks:=365) (s:=4108) (t:=1707) (by decide +kernel) s4139x0_4 p4139x0_12 (by decide +kernel))
private theorem g4139 : Mixed 4140 4153 := from_sparse (skip_interval (n:=13) (w:=0x8038081204058080a10018085204) (by decide +kernel))
private theorem s4153x0_1 : Sum (candidate 4153) 1 192 (-2050) := checked (by decide +kernel)
private theorem s4153x1_2 : Sum (candidate 4153) 193 192 6548 := checked (by decide +kernel)
private theorem s4153x0_2 : Sum (candidate 4153) 1 384 4498 := join (a:=1) (n:=192) (m:=192) (z:=(-2050)) (w:=6548) s4153x0_1 s4153x1_2
private theorem s4153x2_3 : Sum (candidate 4153) 385 192 (-3187) := checked (by decide +kernel)
private theorem s4153x3_4 : Sum (candidate 4153) 577 70 2877 := checked (by decide +kernel)
private theorem s4153x2_4 : Sum (candidate 4153) 385 262 (-310) := join (a:=385) (n:=192) (m:=70) (z:=(-3187)) (w:=2877) s4153x2_3 s4153x3_4
private theorem s4153x0_4 : Sum (candidate 4153) 1 646 4188 := join (a:=1) (n:=384) (m:=262) (z:=4498) (w:=(-310)) s4153x0_2 s4153x2_4
private theorem p4153x0_1 : Sum (page 4153) 0 32 221876 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4153x1_2 : Sum (page 4153) 32 32 (-178784) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4153x2_3 : Sum (page 4153) 64 32 (-228351) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4153x1_3 : Sum (page 4153) 32 64 (-407135) := join (a:=32) (n:=32) (m:=32) (z:=(-178784)) (w:=(-228351)) p4153x1_2 p4153x2_3
private theorem p4153x0_3 : Sum (page 4153) 0 96 (-185259) := join (a:=0) (n:=32) (m:=64) (z:=221876) (w:=(-407135)) p4153x0_1 p4153x1_3
private theorem p4153x3_4 : Sum (page 4153) 96 32 161905 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4153x4_5 : Sum (page 4153) 128 32 23992 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4153x5_6 : Sum (page 4153) 160 32 7801 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4153x4_6 : Sum (page 4153) 128 64 31793 := join (a:=128) (n:=32) (m:=32) (z:=23992) (w:=7801) p4153x4_5 p4153x5_6
private theorem p4153x3_6 : Sum (page 4153) 96 96 193698 := join (a:=96) (n:=32) (m:=64) (z:=161905) (w:=31793) p4153x3_4 p4153x4_6
private theorem p4153x0_6 : Sum (page 4153) 0 192 8439 := join (a:=0) (n:=96) (m:=96) (z:=(-185259)) (w:=193698) p4153x0_3 p4153x3_6
private theorem p4153x6_7 : Sum (page 4153) 192 32 (-105473) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4153x7_8 : Sum (page 4153) 224 32 116501 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4153x8_9 : Sum (page 4153) 256 32 94461 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4153x7_9 : Sum (page 4153) 224 64 210962 := join (a:=224) (n:=32) (m:=32) (z:=116501) (w:=94461) p4153x7_8 p4153x8_9
private theorem p4153x6_9 : Sum (page 4153) 192 96 105489 := join (a:=192) (n:=32) (m:=64) (z:=(-105473)) (w:=210962) p4153x6_7 p4153x7_9
private theorem p4153x9_10 : Sum (page 4153) 288 32 (-167692) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4153x10_11 : Sum (page 4153) 320 32 (-54154) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4153x11_12 : Sum (page 4153) 352 12 110191 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4153x10_12 : Sum (page 4153) 320 44 56037 := join (a:=320) (n:=32) (m:=12) (z:=(-54154)) (w:=110191) p4153x10_11 p4153x11_12
private theorem p4153x9_12 : Sum (page 4153) 288 76 (-111655) := join (a:=288) (n:=32) (m:=44) (z:=(-167692)) (w:=56037) p4153x9_10 p4153x10_12
private theorem p4153x6_12 : Sum (page 4153) 192 172 (-6166) := join (a:=192) (n:=96) (m:=76) (z:=105489) (w:=(-111655)) p4153x6_9 p4153x9_12
private theorem p4153x0_12 : Sum (page 4153) 0 364 2273 := join (a:=0) (n:=192) (m:=172) (z:=8439) (w:=(-6166)) p4153x0_6 p4153x6_12
private theorem r4153 : Mixed 4153 4154 := rect_one (certify (K:=646) (blocks:=364) (s:=4188) (t:=2273) (by decide +kernel) s4153x0_4 p4153x0_12 (by decide +kernel))
private theorem g4153 : Mixed 4154 4157 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s4157x0_1 : Sum (candidate 4157) 1 192 (-2096) := checked (by decide +kernel)
private theorem s4157x1_2 : Sum (candidate 4157) 193 192 6268 := checked (by decide +kernel)
private theorem s4157x0_2 : Sum (candidate 4157) 1 384 4172 := join (a:=1) (n:=192) (m:=192) (z:=(-2096)) (w:=6268) s4157x0_1 s4157x1_2
private theorem s4157x2_3 : Sum (candidate 4157) 385 192 (-2858) := checked (by decide +kernel)
private theorem s4157x3_4 : Sum (candidate 4157) 577 69 2848 := checked (by decide +kernel)
private theorem s4157x2_4 : Sum (candidate 4157) 385 261 (-10) := join (a:=385) (n:=192) (m:=69) (z:=(-2858)) (w:=2848) s4157x2_3 s4157x3_4
private theorem s4157x0_4 : Sum (candidate 4157) 1 645 4162 := join (a:=1) (n:=384) (m:=261) (z:=4172) (w:=(-10)) s4157x0_2 s4157x2_4
private theorem p4157x0_1 : Sum (page 4157) 0 32 221573 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4157x1_2 : Sum (page 4157) 32 32 (-178562) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4157x2_3 : Sum (page 4157) 64 32 (-228183) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4157x1_3 : Sum (page 4157) 32 64 (-406745) := join (a:=32) (n:=32) (m:=32) (z:=(-178562)) (w:=(-228183)) p4157x1_2 p4157x2_3
private theorem p4157x0_3 : Sum (page 4157) 0 96 (-185172) := join (a:=0) (n:=32) (m:=64) (z:=221573) (w:=(-406745)) p4157x0_1 p4157x1_3
private theorem p4157x3_4 : Sum (page 4157) 96 32 161790 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4157x4_5 : Sum (page 4157) 128 32 24048 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4157x5_6 : Sum (page 4157) 160 32 7723 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4157x4_6 : Sum (page 4157) 128 64 31771 := join (a:=128) (n:=32) (m:=32) (z:=24048) (w:=7723) p4157x4_5 p4157x5_6
private theorem p4157x3_6 : Sum (page 4157) 96 96 193561 := join (a:=96) (n:=32) (m:=64) (z:=161790) (w:=31771) p4157x3_4 p4157x4_6
private theorem p4157x0_6 : Sum (page 4157) 0 192 8389 := join (a:=0) (n:=96) (m:=96) (z:=(-185172)) (w:=193561) p4157x0_3 p4157x3_6
private theorem p4157x6_7 : Sum (page 4157) 192 32 (-105354) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4157x7_8 : Sum (page 4157) 224 32 116352 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4157x8_9 : Sum (page 4157) 256 32 94376 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4157x7_9 : Sum (page 4157) 224 64 210728 := join (a:=224) (n:=32) (m:=32) (z:=116352) (w:=94376) p4157x7_8 p4157x8_9
private theorem p4157x6_9 : Sum (page 4157) 192 96 105374 := join (a:=192) (n:=32) (m:=64) (z:=(-105354)) (w:=210728) p4157x6_7 p4157x7_9
private theorem p4157x9_10 : Sum (page 4157) 288 32 (-167565) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4157x10_11 : Sum (page 4157) 320 32 (-54017) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4157x11_12 : Sum (page 4157) 352 12 110108 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4157x10_12 : Sum (page 4157) 320 44 56091 := join (a:=320) (n:=32) (m:=12) (z:=(-54017)) (w:=110108) p4157x10_11 p4157x11_12
private theorem p4157x9_12 : Sum (page 4157) 288 76 (-111474) := join (a:=288) (n:=32) (m:=44) (z:=(-167565)) (w:=56091) p4157x9_10 p4157x10_12
private theorem p4157x6_12 : Sum (page 4157) 192 172 (-6100) := join (a:=192) (n:=96) (m:=76) (z:=105374) (w:=(-111474)) p4157x6_9 p4157x9_12
private theorem p4157x0_12 : Sum (page 4157) 0 364 2289 := join (a:=0) (n:=192) (m:=172) (z:=8389) (w:=(-6100)) p4157x0_6 p4157x6_12
private theorem r4157 : Mixed 4157 4158 := rect_one (certify (K:=645) (blocks:=364) (s:=4162) (t:=2289) (by decide +kernel) s4157x0_4 p4157x0_12 (by decide +kernel))
private theorem g4157 : Mixed 4158 4159 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s4159x0_1 : Sum (candidate 4159) 1 192 (-2147) := checked (by decide +kernel)
private theorem s4159x1_2 : Sum (candidate 4159) 193 192 6533 := checked (by decide +kernel)
private theorem s4159x0_2 : Sum (candidate 4159) 1 384 4386 := join (a:=1) (n:=192) (m:=192) (z:=(-2147)) (w:=6533) s4159x0_1 s4159x1_2
private theorem s4159x2_3 : Sum (candidate 4159) 385 192 (-2999) := checked (by decide +kernel)
private theorem s4159x3_4 : Sum (candidate 4159) 577 69 2836 := checked (by decide +kernel)
private theorem s4159x2_4 : Sum (candidate 4159) 385 261 (-163) := join (a:=385) (n:=192) (m:=69) (z:=(-2999)) (w:=2836) s4159x2_3 s4159x3_4
private theorem s4159x0_4 : Sum (candidate 4159) 1 645 4223 := join (a:=1) (n:=384) (m:=261) (z:=4386) (w:=(-163)) s4159x0_2 s4159x2_4
private theorem p4159x0_1 : Sum (page 4159) 0 32 221450 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4159x1_2 : Sum (page 4159) 32 32 (-178523) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4159x2_3 : Sum (page 4159) 64 32 (-228042) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4159x1_3 : Sum (page 4159) 32 64 (-406565) := join (a:=32) (n:=32) (m:=32) (z:=(-178523)) (w:=(-228042)) p4159x1_2 p4159x2_3
private theorem p4159x0_3 : Sum (page 4159) 0 96 (-185115) := join (a:=0) (n:=32) (m:=64) (z:=221450) (w:=(-406565)) p4159x0_1 p4159x1_3
private theorem p4159x3_4 : Sum (page 4159) 96 32 161734 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4159x4_5 : Sum (page 4159) 128 32 23997 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4159x5_6 : Sum (page 4159) 160 32 7800 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4159x4_6 : Sum (page 4159) 128 64 31797 := join (a:=128) (n:=32) (m:=32) (z:=23997) (w:=7800) p4159x4_5 p4159x5_6
private theorem p4159x3_6 : Sum (page 4159) 96 96 193531 := join (a:=96) (n:=32) (m:=64) (z:=161734) (w:=31797) p4159x3_4 p4159x4_6
private theorem p4159x0_6 : Sum (page 4159) 0 192 8416 := join (a:=0) (n:=96) (m:=96) (z:=(-185115)) (w:=193531) p4159x0_3 p4159x3_6
private theorem p4159x6_7 : Sum (page 4159) 192 32 (-105338) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4159x7_8 : Sum (page 4159) 224 32 116248 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4159x8_9 : Sum (page 4159) 256 32 94324 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4159x7_9 : Sum (page 4159) 224 64 210572 := join (a:=224) (n:=32) (m:=32) (z:=116248) (w:=94324) p4159x7_8 p4159x8_9
private theorem p4159x6_9 : Sum (page 4159) 192 96 105234 := join (a:=192) (n:=32) (m:=64) (z:=(-105338)) (w:=210572) p4159x6_7 p4159x7_9
private theorem p4159x9_10 : Sum (page 4159) 288 32 (-167414) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4159x10_11 : Sum (page 4159) 320 32 (-54028) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4159x11_12 : Sum (page 4159) 352 12 110020 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4159x10_12 : Sum (page 4159) 320 44 55992 := join (a:=320) (n:=32) (m:=12) (z:=(-54028)) (w:=110020) p4159x10_11 p4159x11_12
private theorem p4159x9_12 : Sum (page 4159) 288 76 (-111422) := join (a:=288) (n:=32) (m:=44) (z:=(-167414)) (w:=55992) p4159x9_10 p4159x10_12
private theorem p4159x6_12 : Sum (page 4159) 192 172 (-6188) := join (a:=192) (n:=96) (m:=76) (z:=105234) (w:=(-111422)) p4159x6_9 p4159x9_12
private theorem p4159x0_12 : Sum (page 4159) 0 364 2228 := join (a:=0) (n:=192) (m:=172) (z:=8416) (w:=(-6188)) p4159x0_6 p4159x6_12
private theorem r4159 : Mixed 4159 4160 := rect_one (certify (K:=645) (blocks:=364) (s:=4223) (t:=2228) (by decide +kernel) s4159x0_4 p4159x0_12 (by decide +kernel))
private theorem g4159 : Mixed 4160 4177 := from_sparse (skip_interval (n:=17) (w:=0x100c8080604158081608048080a040b8080640) (by decide +kernel))
private theorem s4177x0_1 : Sum (candidate 4177) 1 192 (-1807) := checked (by decide +kernel)
private theorem s4177x1_2 : Sum (candidate 4177) 193 192 5755 := checked (by decide +kernel)
private theorem s4177x0_2 : Sum (candidate 4177) 1 384 3948 := join (a:=1) (n:=192) (m:=192) (z:=(-1807)) (w:=5755) s4177x0_1 s4177x1_2
private theorem s4177x2_3 : Sum (candidate 4177) 385 192 (-2202) := checked (by decide +kernel)
private theorem s4177x3_4 : Sum (candidate 4177) 577 68 2378 := checked (by decide +kernel)
private theorem s4177x2_4 : Sum (candidate 4177) 385 260 176 := join (a:=385) (n:=192) (m:=68) (z:=(-2202)) (w:=2378) s4177x2_3 s4177x3_4
private theorem s4177x0_4 : Sum (candidate 4177) 1 644 4124 := join (a:=1) (n:=384) (m:=260) (z:=3948) (w:=176) s4177x0_2 s4177x2_4
private theorem p4177x0_1 : Sum (page 4177) 0 32 220528 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4177x1_2 : Sum (page 4177) 32 32 (-177645) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4177x2_3 : Sum (page 4177) 64 32 (-227058) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4177x1_3 : Sum (page 4177) 32 64 (-404703) := join (a:=32) (n:=32) (m:=32) (z:=(-177645)) (w:=(-227058)) p4177x1_2 p4177x2_3
private theorem p4177x0_3 : Sum (page 4177) 0 96 (-184175) := join (a:=0) (n:=32) (m:=64) (z:=220528) (w:=(-404703)) p4177x0_1 p4177x1_3
private theorem p4177x3_4 : Sum (page 4177) 96 32 161055 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4177x4_5 : Sum (page 4177) 128 32 23957 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4177x5_6 : Sum (page 4177) 160 32 7737 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4177x4_6 : Sum (page 4177) 128 64 31694 := join (a:=128) (n:=32) (m:=32) (z:=23957) (w:=7737) p4177x4_5 p4177x5_6
private theorem p4177x3_6 : Sum (page 4177) 96 96 192749 := join (a:=96) (n:=32) (m:=64) (z:=161055) (w:=31694) p4177x3_4 p4177x4_6
private theorem p4177x0_6 : Sum (page 4177) 0 192 8574 := join (a:=0) (n:=96) (m:=96) (z:=(-184175)) (w:=192749) p4177x0_3 p4177x3_6
private theorem p4177x6_7 : Sum (page 4177) 192 32 (-104898) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4177x7_8 : Sum (page 4177) 224 32 115748 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4177x8_9 : Sum (page 4177) 256 32 93918 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4177x7_9 : Sum (page 4177) 224 64 209666 := join (a:=224) (n:=32) (m:=32) (z:=115748) (w:=93918) p4177x7_8 p4177x8_9
private theorem p4177x6_9 : Sum (page 4177) 192 96 104768 := join (a:=192) (n:=32) (m:=64) (z:=(-104898)) (w:=209666) p4177x6_7 p4177x7_9
private theorem p4177x9_10 : Sum (page 4177) 288 32 (-166807) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4177x10_11 : Sum (page 4177) 320 32 (-53787) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4177x11_12 : Sum (page 4177) 352 11 103129 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4177x10_12 : Sum (page 4177) 320 43 49342 := join (a:=320) (n:=32) (m:=11) (z:=(-53787)) (w:=103129) p4177x10_11 p4177x11_12
private theorem p4177x9_12 : Sum (page 4177) 288 75 (-117465) := join (a:=288) (n:=32) (m:=43) (z:=(-166807)) (w:=49342) p4177x9_10 p4177x10_12
private theorem p4177x6_12 : Sum (page 4177) 192 171 (-12697) := join (a:=192) (n:=96) (m:=75) (z:=104768) (w:=(-117465)) p4177x6_9 p4177x9_12
private theorem p4177x0_12 : Sum (page 4177) 0 363 (-4123) := join (a:=0) (n:=192) (m:=171) (z:=8574) (w:=(-12697)) p4177x0_6 p4177x6_12
private theorem r4177 : Mixed 4177 4178 := rect_one (certify (K:=644) (blocks:=363) (s:=4124) (t:=(-4123)) (by decide +kernel) s4177x0_4 p4177x0_12 (by decide +kernel))
private theorem g4177 : Mixed 4178 4201 := from_sparse (skip_interval (n:=23) (w:=0x201a02018100a020388006021d8106a020d8205e02128100602) (by decide +kernel))
private theorem s4201x0_1 : Sum (candidate 4201) 1 192 (-1914) := checked (by decide +kernel)
private theorem s4201x1_2 : Sum (candidate 4201) 193 192 5256 := checked (by decide +kernel)
private theorem s4201x0_2 : Sum (candidate 4201) 1 384 3342 := join (a:=1) (n:=192) (m:=192) (z:=(-1914)) (w:=5256) s4201x0_1 s4201x1_2
private theorem s4201x2_3 : Sum (candidate 4201) 385 192 (-1321) := checked (by decide +kernel)
private theorem s4201x3_4 : Sum (candidate 4201) 577 66 1890 := checked (by decide +kernel)
private theorem s4201x2_4 : Sum (candidate 4201) 385 258 569 := join (a:=385) (n:=192) (m:=66) (z:=(-1321)) (w:=1890) s4201x2_3 s4201x3_4
private theorem s4201x0_4 : Sum (candidate 4201) 1 642 3911 := join (a:=1) (n:=384) (m:=258) (z:=3342) (w:=569) s4201x0_2 s4201x2_4
private theorem p4201x0_1 : Sum (page 4201) 0 32 219250 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4201x1_2 : Sum (page 4201) 32 32 (-176715) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4201x2_3 : Sum (page 4201) 64 32 (-225766) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4201x1_3 : Sum (page 4201) 32 64 (-402481) := join (a:=32) (n:=32) (m:=32) (z:=(-176715)) (w:=(-225766)) p4201x1_2 p4201x2_3
private theorem p4201x0_3 : Sum (page 4201) 0 96 (-183231) := join (a:=0) (n:=32) (m:=64) (z:=219250) (w:=(-402481)) p4201x0_1 p4201x1_3
private theorem p4201x3_4 : Sum (page 4201) 96 32 160087 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4201x4_5 : Sum (page 4201) 128 32 23835 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4201x5_6 : Sum (page 4201) 160 32 7782 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4201x4_6 : Sum (page 4201) 128 64 31617 := join (a:=128) (n:=32) (m:=32) (z:=23835) (w:=7782) p4201x4_5 p4201x5_6
private theorem p4201x3_6 : Sum (page 4201) 96 96 191704 := join (a:=96) (n:=32) (m:=64) (z:=160087) (w:=31617) p4201x3_4 p4201x4_6
private theorem p4201x0_6 : Sum (page 4201) 0 192 8473 := join (a:=0) (n:=96) (m:=96) (z:=(-183231)) (w:=191704) p4201x0_3 p4201x3_6
private theorem p4201x6_7 : Sum (page 4201) 192 32 (-104179) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4201x7_8 : Sum (page 4201) 224 32 115039 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4201x8_9 : Sum (page 4201) 256 32 93356 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4201x7_9 : Sum (page 4201) 224 64 208395 := join (a:=224) (n:=32) (m:=32) (z:=115039) (w:=93356) p4201x7_8 p4201x8_9
private theorem p4201x6_9 : Sum (page 4201) 192 96 104216 := join (a:=192) (n:=32) (m:=64) (z:=(-104179)) (w:=208395) p4201x6_7 p4201x7_9
private theorem p4201x9_10 : Sum (page 4201) 288 32 (-165775) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4201x10_11 : Sum (page 4201) 320 32 (-53456) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4201x11_12 : Sum (page 4201) 352 10 60260 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4201x10_12 : Sum (page 4201) 320 42 6804 := join (a:=320) (n:=32) (m:=10) (z:=(-53456)) (w:=60260) p4201x10_11 p4201x11_12
private theorem p4201x9_12 : Sum (page 4201) 288 74 (-158971) := join (a:=288) (n:=32) (m:=42) (z:=(-165775)) (w:=6804) p4201x9_10 p4201x10_12
private theorem p4201x6_12 : Sum (page 4201) 192 170 (-54755) := join (a:=192) (n:=96) (m:=74) (z:=104216) (w:=(-158971)) p4201x6_9 p4201x9_12
private theorem p4201x0_12 : Sum (page 4201) 0 362 (-46282) := join (a:=0) (n:=192) (m:=170) (z:=8473) (w:=(-54755)) p4201x0_6 p4201x6_12
private theorem r4201 : Mixed 4201 4202 := rect_one (certify (K:=642) (blocks:=362) (s:=3911) (t:=(-46282)) (by decide +kernel) s4201x0_4 p4201x0_12 (by decide +kernel))
private theorem g4201 : Mixed 4202 4211 := from_sparse (skip_interval (n:=9) (w:=0x2018400e02028101202) (by decide +kernel))
private theorem s4211x0_1 : Sum (candidate 4211) 1 192 (-1840) := checked (by decide +kernel)
private theorem s4211x1_2 : Sum (candidate 4211) 193 192 5219 := checked (by decide +kernel)
private theorem s4211x0_2 : Sum (candidate 4211) 1 384 3379 := join (a:=1) (n:=192) (m:=192) (z:=(-1840)) (w:=5219) s4211x0_1 s4211x1_2
private theorem s4211x2_3 : Sum (candidate 4211) 385 192 (-948) := checked (by decide +kernel)
private theorem s4211x3_4 : Sum (candidate 4211) 577 64 1607 := checked (by decide +kernel)
private theorem s4211x2_4 : Sum (candidate 4211) 385 256 659 := join (a:=385) (n:=192) (m:=64) (z:=(-948)) (w:=1607) s4211x2_3 s4211x3_4
private theorem s4211x0_4 : Sum (candidate 4211) 1 640 4038 := join (a:=1) (n:=384) (m:=256) (z:=3379) (w:=659) s4211x0_2 s4211x2_4
private theorem p4211x0_1 : Sum (page 4211) 0 32 218771 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4211x1_2 : Sum (page 4211) 32 32 (-176309) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4211x2_3 : Sum (page 4211) 64 32 (-225201) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4211x1_3 : Sum (page 4211) 32 64 (-401510) := join (a:=32) (n:=32) (m:=32) (z:=(-176309)) (w:=(-225201)) p4211x1_2 p4211x2_3
private theorem p4211x0_3 : Sum (page 4211) 0 96 (-182739) := join (a:=0) (n:=32) (m:=64) (z:=218771) (w:=(-401510)) p4211x0_1 p4211x1_3
private theorem p4211x3_4 : Sum (page 4211) 96 32 159803 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4211x4_5 : Sum (page 4211) 128 32 23724 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4211x5_6 : Sum (page 4211) 160 32 7716 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4211x4_6 : Sum (page 4211) 128 64 31440 := join (a:=128) (n:=32) (m:=32) (z:=23724) (w:=7716) p4211x4_5 p4211x5_6
private theorem p4211x3_6 : Sum (page 4211) 96 96 191243 := join (a:=96) (n:=32) (m:=64) (z:=159803) (w:=31440) p4211x3_4 p4211x4_6
private theorem p4211x0_6 : Sum (page 4211) 0 192 8504 := join (a:=0) (n:=96) (m:=96) (z:=(-182739)) (w:=191243) p4211x0_3 p4211x3_6
private theorem p4211x6_7 : Sum (page 4211) 192 32 (-104024) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4211x7_8 : Sum (page 4211) 224 32 114803 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4211x8_9 : Sum (page 4211) 256 32 93109 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4211x7_9 : Sum (page 4211) 224 64 207912 := join (a:=224) (n:=32) (m:=32) (z:=114803) (w:=93109) p4211x7_8 p4211x8_9
private theorem p4211x6_9 : Sum (page 4211) 192 96 103888 := join (a:=192) (n:=32) (m:=64) (z:=(-104024)) (w:=207912) p4211x6_7 p4211x7_9
private theorem p4211x9_10 : Sum (page 4211) 288 32 (-165372) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4211x10_11 : Sum (page 4211) 320 32 (-53391) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4211x11_12 : Sum (page 4211) 352 10 60094 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4211x10_12 : Sum (page 4211) 320 42 6703 := join (a:=320) (n:=32) (m:=10) (z:=(-53391)) (w:=60094) p4211x10_11 p4211x11_12
private theorem p4211x9_12 : Sum (page 4211) 288 74 (-158669) := join (a:=288) (n:=32) (m:=42) (z:=(-165372)) (w:=6703) p4211x9_10 p4211x10_12
private theorem p4211x6_12 : Sum (page 4211) 192 170 (-54781) := join (a:=192) (n:=96) (m:=74) (z:=103888) (w:=(-158669)) p4211x6_9 p4211x9_12
private theorem p4211x0_12 : Sum (page 4211) 0 362 (-46277) := join (a:=0) (n:=192) (m:=170) (z:=8504) (w:=(-54781)) p4211x0_6 p4211x6_12
private theorem r4211 : Mixed 4211 4212 := rect_one (certify (K:=640) (blocks:=362) (s:=4038) (t:=(-46277)) (by decide +kernel) s4211x0_4 p4211x0_12 (by decide +kernel))
private theorem g4211 : Mixed 4212 4217 := from_sparse (skip_interval (n:=5) (w:=0x8018081604) (by decide +kernel))
private theorem s4217x0_1 : Sum (candidate 4217) 1 192 (-2059) := checked (by decide +kernel)
private theorem s4217x1_2 : Sum (candidate 4217) 193 192 5102 := checked (by decide +kernel)
private theorem s4217x0_2 : Sum (candidate 4217) 1 384 3043 := join (a:=1) (n:=192) (m:=192) (z:=(-2059)) (w:=5102) s4217x0_1 s4217x1_2
private theorem s4217x2_3 : Sum (candidate 4217) 385 192 (-646) := checked (by decide +kernel)
private theorem s4217x3_4 : Sum (candidate 4217) 577 65 1498 := checked (by decide +kernel)
private theorem s4217x2_4 : Sum (candidate 4217) 385 257 852 := join (a:=385) (n:=192) (m:=65) (z:=(-646)) (w:=1498) s4217x2_3 s4217x3_4
private theorem s4217x0_4 : Sum (candidate 4217) 1 641 3895 := join (a:=1) (n:=384) (m:=257) (z:=3043) (w:=852) s4217x0_2 s4217x2_4
private theorem p4217x0_1 : Sum (page 4217) 0 32 218463 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4217x1_2 : Sum (page 4217) 32 32 (-175999) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4217x2_3 : Sum (page 4217) 64 32 (-224902) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4217x1_3 : Sum (page 4217) 32 64 (-400901) := join (a:=32) (n:=32) (m:=32) (z:=(-175999)) (w:=(-224902)) p4217x1_2 p4217x2_3
private theorem p4217x0_3 : Sum (page 4217) 0 96 (-182438) := join (a:=0) (n:=32) (m:=64) (z:=218463) (w:=(-400901)) p4217x0_1 p4217x1_3
private theorem p4217x3_4 : Sum (page 4217) 96 32 159518 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4217x4_5 : Sum (page 4217) 128 32 23723 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4217x5_6 : Sum (page 4217) 160 32 7705 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4217x4_6 : Sum (page 4217) 128 64 31428 := join (a:=128) (n:=32) (m:=32) (z:=23723) (w:=7705) p4217x4_5 p4217x5_6
private theorem p4217x3_6 : Sum (page 4217) 96 96 190946 := join (a:=96) (n:=32) (m:=64) (z:=159518) (w:=31428) p4217x3_4 p4217x4_6
private theorem p4217x0_6 : Sum (page 4217) 0 192 8508 := join (a:=0) (n:=96) (m:=96) (z:=(-182438)) (w:=190946) p4217x0_3 p4217x3_6
private theorem p4217x6_7 : Sum (page 4217) 192 32 (-103910) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4217x7_8 : Sum (page 4217) 224 32 114669 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4217x8_9 : Sum (page 4217) 256 32 93040 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4217x7_9 : Sum (page 4217) 224 64 207709 := join (a:=224) (n:=32) (m:=32) (z:=114669) (w:=93040) p4217x7_8 p4217x8_9
private theorem p4217x6_9 : Sum (page 4217) 192 96 103799 := join (a:=192) (n:=32) (m:=64) (z:=(-103910)) (w:=207709) p4217x6_7 p4217x7_9
private theorem p4217x9_10 : Sum (page 4217) 288 32 (-165209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4217x10_11 : Sum (page 4217) 320 32 (-53333) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4217x11_12 : Sum (page 4217) 352 9 40164 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4217x10_12 : Sum (page 4217) 320 41 (-13169) := join (a:=320) (n:=32) (m:=9) (z:=(-53333)) (w:=40164) p4217x10_11 p4217x11_12
private theorem p4217x9_12 : Sum (page 4217) 288 73 (-178378) := join (a:=288) (n:=32) (m:=41) (z:=(-165209)) (w:=(-13169)) p4217x9_10 p4217x10_12
private theorem p4217x6_12 : Sum (page 4217) 192 169 (-74579) := join (a:=192) (n:=96) (m:=73) (z:=103799) (w:=(-178378)) p4217x6_9 p4217x9_12
private theorem p4217x0_12 : Sum (page 4217) 0 361 (-66071) := join (a:=0) (n:=192) (m:=169) (z:=8508) (w:=(-74579)) p4217x0_6 p4217x6_12
private theorem r4217 : Mixed 4217 4218 := rect_one (certify (K:=641) (blocks:=361) (s:=3895) (t:=(-66071)) (by decide +kernel) s4217x0_4 p4217x0_12 (by decide +kernel))
private theorem g4217 : Mixed 4218 4219 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s4219x0_1 : Sum (candidate 4219) 1 192 (-1805) := checked (by decide +kernel)
private theorem s4219x1_2 : Sum (candidate 4219) 193 192 4810 := checked (by decide +kernel)
private theorem s4219x0_2 : Sum (candidate 4219) 1 384 3005 := join (a:=1) (n:=192) (m:=192) (z:=(-1805)) (w:=4810) s4219x0_1 s4219x1_2
private theorem s4219x2_3 : Sum (candidate 4219) 385 192 (-681) := checked (by decide +kernel)
private theorem s4219x3_4 : Sum (candidate 4219) 577 65 1342 := checked (by decide +kernel)
private theorem s4219x2_4 : Sum (candidate 4219) 385 257 661 := join (a:=385) (n:=192) (m:=65) (z:=(-681)) (w:=1342) s4219x2_3 s4219x3_4
private theorem s4219x0_4 : Sum (candidate 4219) 1 641 3666 := join (a:=1) (n:=384) (m:=257) (z:=3005) (w:=661) s4219x0_2 s4219x2_4
private theorem p4219x0_1 : Sum (page 4219) 0 32 218348 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4219x1_2 : Sum (page 4219) 32 32 (-175901) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4219x2_3 : Sum (page 4219) 64 32 (-224885) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4219x1_3 : Sum (page 4219) 32 64 (-400786) := join (a:=32) (n:=32) (m:=32) (z:=(-175901)) (w:=(-224885)) p4219x1_2 p4219x2_3
private theorem p4219x0_3 : Sum (page 4219) 0 96 (-182438) := join (a:=0) (n:=32) (m:=64) (z:=218348) (w:=(-400786)) p4219x0_1 p4219x1_3
private theorem p4219x3_4 : Sum (page 4219) 96 32 159408 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4219x4_5 : Sum (page 4219) 128 32 23670 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4219x5_6 : Sum (page 4219) 160 32 7642 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4219x4_6 : Sum (page 4219) 128 64 31312 := join (a:=128) (n:=32) (m:=32) (z:=23670) (w:=7642) p4219x4_5 p4219x5_6
private theorem p4219x3_6 : Sum (page 4219) 96 96 190720 := join (a:=96) (n:=32) (m:=64) (z:=159408) (w:=31312) p4219x3_4 p4219x4_6
private theorem p4219x0_6 : Sum (page 4219) 0 192 8282 := join (a:=0) (n:=96) (m:=96) (z:=(-182438)) (w:=190720) p4219x0_3 p4219x3_6
private theorem p4219x6_7 : Sum (page 4219) 192 32 (-103826) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4219x7_8 : Sum (page 4219) 224 32 114647 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4219x8_9 : Sum (page 4219) 256 32 93061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4219x7_9 : Sum (page 4219) 224 64 207708 := join (a:=224) (n:=32) (m:=32) (z:=114647) (w:=93061) p4219x7_8 p4219x8_9
private theorem p4219x6_9 : Sum (page 4219) 192 96 103882 := join (a:=192) (n:=32) (m:=64) (z:=(-103826)) (w:=207708) p4219x6_7 p4219x7_9
private theorem p4219x9_10 : Sum (page 4219) 288 32 (-165033) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4219x10_11 : Sum (page 4219) 320 32 (-53149) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4219x11_12 : Sum (page 4219) 352 9 40176 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4219x10_12 : Sum (page 4219) 320 41 (-12973) := join (a:=320) (n:=32) (m:=9) (z:=(-53149)) (w:=40176) p4219x10_11 p4219x11_12
private theorem p4219x9_12 : Sum (page 4219) 288 73 (-178006) := join (a:=288) (n:=32) (m:=41) (z:=(-165033)) (w:=(-12973)) p4219x9_10 p4219x10_12
private theorem p4219x6_12 : Sum (page 4219) 192 169 (-74124) := join (a:=192) (n:=96) (m:=73) (z:=103882) (w:=(-178006)) p4219x6_9 p4219x9_12
private theorem p4219x0_12 : Sum (page 4219) 0 361 (-65842) := join (a:=0) (n:=192) (m:=169) (z:=8282) (w:=(-74124)) p4219x0_6 p4219x6_12
private theorem r4219 : Mixed 4219 4220 := rect_one (certify (K:=641) (blocks:=361) (s:=3666) (t:=(-65842)) (by decide +kernel) s4219x0_4 p4219x0_12 (by decide +kernel))
private theorem g4219 : Mixed 4220 4229 := from_sparse (skip_interval (n:=9) (w:=0x4018083221148081204) (by decide +kernel))
private theorem s4229x0_1 : Sum (candidate 4229) 1 192 (-1787) := checked (by decide +kernel)
private theorem s4229x1_2 : Sum (candidate 4229) 193 192 4695 := checked (by decide +kernel)
private theorem s4229x0_2 : Sum (candidate 4229) 1 384 2908 := join (a:=1) (n:=192) (m:=192) (z:=(-1787)) (w:=4695) s4229x0_1 s4229x1_2
private theorem s4229x2_3 : Sum (candidate 4229) 385 192 (-229) := checked (by decide +kernel)
private theorem s4229x3_4 : Sum (candidate 4229) 577 63 1362 := checked (by decide +kernel)
private theorem s4229x2_4 : Sum (candidate 4229) 385 255 1133 := join (a:=385) (n:=192) (m:=63) (z:=(-229)) (w:=1362) s4229x2_3 s4229x3_4
private theorem s4229x0_4 : Sum (candidate 4229) 1 639 4041 := join (a:=1) (n:=384) (m:=255) (z:=2908) (w:=1133) s4229x0_2 s4229x2_4
private theorem p4229x0_1 : Sum (page 4229) 0 32 217822 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4229x1_2 : Sum (page 4229) 32 32 (-175501) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4229x2_3 : Sum (page 4229) 64 32 (-224366) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4229x1_3 : Sum (page 4229) 32 64 (-399867) := join (a:=32) (n:=32) (m:=32) (z:=(-175501)) (w:=(-224366)) p4229x1_2 p4229x2_3
private theorem p4229x0_3 : Sum (page 4229) 0 96 (-182045) := join (a:=0) (n:=32) (m:=64) (z:=217822) (w:=(-399867)) p4229x0_1 p4229x1_3
private theorem p4229x3_4 : Sum (page 4229) 96 32 159013 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4229x4_5 : Sum (page 4229) 128 32 23624 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4229x5_6 : Sum (page 4229) 160 32 7634 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4229x4_6 : Sum (page 4229) 128 64 31258 := join (a:=128) (n:=32) (m:=32) (z:=23624) (w:=7634) p4229x4_5 p4229x5_6
private theorem p4229x3_6 : Sum (page 4229) 96 96 190271 := join (a:=96) (n:=32) (m:=64) (z:=159013) (w:=31258) p4229x3_4 p4229x4_6
private theorem p4229x0_6 : Sum (page 4229) 0 192 8226 := join (a:=0) (n:=96) (m:=96) (z:=(-182045)) (w:=190271) p4229x0_3 p4229x3_6
private theorem p4229x6_7 : Sum (page 4229) 192 32 (-103536) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4229x7_8 : Sum (page 4229) 224 32 114279 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4229x8_9 : Sum (page 4229) 256 32 92877 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4229x7_9 : Sum (page 4229) 224 64 207156 := join (a:=224) (n:=32) (m:=32) (z:=114279) (w:=92877) p4229x7_8 p4229x8_9
private theorem p4229x6_9 : Sum (page 4229) 192 96 103620 := join (a:=192) (n:=32) (m:=64) (z:=(-103536)) (w:=207156) p4229x6_7 p4229x7_9
private theorem p4229x9_10 : Sum (page 4229) 288 32 (-164740) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4229x10_11 : Sum (page 4229) 320 32 (-53169) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4229x11_12 : Sum (page 4229) 352 9 40040 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4229x10_12 : Sum (page 4229) 320 41 (-13129) := join (a:=320) (n:=32) (m:=9) (z:=(-53169)) (w:=40040) p4229x10_11 p4229x11_12
private theorem p4229x9_12 : Sum (page 4229) 288 73 (-177869) := join (a:=288) (n:=32) (m:=41) (z:=(-164740)) (w:=(-13129)) p4229x9_10 p4229x10_12
private theorem p4229x6_12 : Sum (page 4229) 192 169 (-74249) := join (a:=192) (n:=96) (m:=73) (z:=103620) (w:=(-177869)) p4229x6_9 p4229x9_12
private theorem p4229x0_12 : Sum (page 4229) 0 361 (-66023) := join (a:=0) (n:=192) (m:=169) (z:=8226) (w:=(-74249)) p4229x0_6 p4229x6_12
private theorem r4229 : Mixed 4229 4230 := rect_one (certify (K:=639) (blocks:=361) (s:=4041) (t:=(-66023)) (by decide +kernel) s4229x0_4 p4229x0_12 (by decide +kernel))
private theorem g4229 : Mixed 4230 4231 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s4231x0_1 : Sum (candidate 4231) 1 192 (-2192) := checked (by decide +kernel)
private theorem s4231x1_2 : Sum (candidate 4231) 193 192 5007 := checked (by decide +kernel)
private theorem s4231x0_2 : Sum (candidate 4231) 1 384 2815 := join (a:=1) (n:=192) (m:=192) (z:=(-2192)) (w:=5007) s4231x0_1 s4231x1_2
private theorem s4231x2_3 : Sum (candidate 4231) 385 192 (-110) := checked (by decide +kernel)
private theorem s4231x3_4 : Sum (candidate 4231) 577 63 1204 := checked (by decide +kernel)
private theorem s4231x2_4 : Sum (candidate 4231) 385 255 1094 := join (a:=385) (n:=192) (m:=63) (z:=(-110)) (w:=1204) s4231x2_3 s4231x3_4
private theorem s4231x0_4 : Sum (candidate 4231) 1 639 3909 := join (a:=1) (n:=384) (m:=255) (z:=2815) (w:=1094) s4231x0_2 s4231x2_4
private theorem p4231x0_1 : Sum (page 4231) 0 32 217693 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4231x1_2 : Sum (page 4231) 32 32 (-175410) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4231x2_3 : Sum (page 4231) 64 32 (-224100) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4231x1_3 : Sum (page 4231) 32 64 (-399510) := join (a:=32) (n:=32) (m:=32) (z:=(-175410)) (w:=(-224100)) p4231x1_2 p4231x2_3
private theorem p4231x0_3 : Sum (page 4231) 0 96 (-181817) := join (a:=0) (n:=32) (m:=64) (z:=217693) (w:=(-399510)) p4231x0_1 p4231x1_3
private theorem p4231x3_4 : Sum (page 4231) 96 32 158956 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4231x4_5 : Sum (page 4231) 128 32 23575 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4231x5_6 : Sum (page 4231) 160 32 7599 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4231x4_6 : Sum (page 4231) 128 64 31174 := join (a:=128) (n:=32) (m:=32) (z:=23575) (w:=7599) p4231x4_5 p4231x5_6
private theorem p4231x3_6 : Sum (page 4231) 96 96 190130 := join (a:=96) (n:=32) (m:=64) (z:=158956) (w:=31174) p4231x3_4 p4231x4_6
private theorem p4231x0_6 : Sum (page 4231) 0 192 8313 := join (a:=0) (n:=96) (m:=96) (z:=(-181817)) (w:=190130) p4231x0_3 p4231x3_6
private theorem p4231x6_7 : Sum (page 4231) 192 32 (-103557) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4231x7_8 : Sum (page 4231) 224 32 114275 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4231x8_9 : Sum (page 4231) 256 32 92720 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4231x7_9 : Sum (page 4231) 224 64 206995 := join (a:=224) (n:=32) (m:=32) (z:=114275) (w:=92720) p4231x7_8 p4231x8_9
private theorem p4231x6_9 : Sum (page 4231) 192 96 103438 := join (a:=192) (n:=32) (m:=64) (z:=(-103557)) (w:=206995) p4231x6_7 p4231x7_9
private theorem p4231x9_10 : Sum (page 4231) 288 32 (-164644) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4231x10_11 : Sum (page 4231) 320 32 (-53040) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4231x11_12 : Sum (page 4231) 352 9 40042 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4231x10_12 : Sum (page 4231) 320 41 (-12998) := join (a:=320) (n:=32) (m:=9) (z:=(-53040)) (w:=40042) p4231x10_11 p4231x11_12
private theorem p4231x9_12 : Sum (page 4231) 288 73 (-177642) := join (a:=288) (n:=32) (m:=41) (z:=(-164644)) (w:=(-12998)) p4231x9_10 p4231x10_12
private theorem p4231x6_12 : Sum (page 4231) 192 169 (-74204) := join (a:=192) (n:=96) (m:=73) (z:=103438) (w:=(-177642)) p4231x6_9 p4231x9_12
private theorem p4231x0_12 : Sum (page 4231) 0 361 (-65891) := join (a:=0) (n:=192) (m:=169) (z:=8313) (w:=(-74204)) p4231x0_6 p4231x6_12
private theorem r4231 : Mixed 4231 4232 := rect_one (certify (K:=639) (blocks:=361) (s:=3909) (t:=(-65891)) (by decide +kernel) s4231x0_4 p4231x0_12 (by decide +kernel))
private theorem g4231 : Mixed 4232 4241 := from_sparse (skip_interval (n:=9) (w:=0x100d8082604028080608) (by decide +kernel))
private theorem s4241x0_1 : Sum (candidate 4241) 1 192 (-1913) := checked (by decide +kernel)
private theorem s4241x1_2 : Sum (candidate 4241) 193 192 4576 := checked (by decide +kernel)
private theorem s4241x0_2 : Sum (candidate 4241) 1 384 2663 := join (a:=1) (n:=192) (m:=192) (z:=(-1913)) (w:=4576) s4241x0_1 s4241x1_2
private theorem s4241x2_3 : Sum (candidate 4241) 385 192 107 := checked (by decide +kernel)
private theorem s4241x3_4 : Sum (candidate 4241) 577 63 906 := checked (by decide +kernel)
private theorem s4241x2_4 : Sum (candidate 4241) 385 255 1013 := join (a:=385) (n:=192) (m:=63) (z:=107) (w:=906) s4241x2_3 s4241x3_4
private theorem s4241x0_4 : Sum (candidate 4241) 1 639 3676 := join (a:=1) (n:=384) (m:=255) (z:=2663) (w:=1013) s4241x0_2 s4241x2_4
private theorem p4241x0_1 : Sum (page 4241) 0 32 217220 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4241x1_2 : Sum (page 4241) 32 32 (-175084) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4241x2_3 : Sum (page 4241) 64 32 (-223665) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4241x1_3 : Sum (page 4241) 32 64 (-398749) := join (a:=32) (n:=32) (m:=32) (z:=(-175084)) (w:=(-223665)) p4241x1_2 p4241x2_3
private theorem p4241x0_3 : Sum (page 4241) 0 96 (-181529) := join (a:=0) (n:=32) (m:=64) (z:=217220) (w:=(-398749)) p4241x0_1 p4241x1_3
private theorem p4241x3_4 : Sum (page 4241) 96 32 158607 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4241x4_5 : Sum (page 4241) 128 32 23620 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4241x5_6 : Sum (page 4241) 160 32 7604 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4241x4_6 : Sum (page 4241) 128 64 31224 := join (a:=128) (n:=32) (m:=32) (z:=23620) (w:=7604) p4241x4_5 p4241x5_6
private theorem p4241x3_6 : Sum (page 4241) 96 96 189831 := join (a:=96) (n:=32) (m:=64) (z:=158607) (w:=31224) p4241x3_4 p4241x4_6
private theorem p4241x0_6 : Sum (page 4241) 0 192 8302 := join (a:=0) (n:=96) (m:=96) (z:=(-181529)) (w:=189831) p4241x0_3 p4241x3_6
private theorem p4241x6_7 : Sum (page 4241) 192 32 (-103253) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4241x7_8 : Sum (page 4241) 224 32 114082 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4241x8_9 : Sum (page 4241) 256 32 92485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4241x7_9 : Sum (page 4241) 224 64 206567 := join (a:=224) (n:=32) (m:=32) (z:=114082) (w:=92485) p4241x7_8 p4241x8_9
private theorem p4241x6_9 : Sum (page 4241) 192 96 103314 := join (a:=192) (n:=32) (m:=64) (z:=(-103253)) (w:=206567) p4241x6_7 p4241x7_9
private theorem p4241x9_10 : Sum (page 4241) 288 32 (-164253) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4241x10_11 : Sum (page 4241) 320 32 (-53019) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4241x11_12 : Sum (page 4241) 352 8 27857 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4241x10_12 : Sum (page 4241) 320 40 (-25162) := join (a:=320) (n:=32) (m:=8) (z:=(-53019)) (w:=27857) p4241x10_11 p4241x11_12
private theorem p4241x9_12 : Sum (page 4241) 288 72 (-189415) := join (a:=288) (n:=32) (m:=40) (z:=(-164253)) (w:=(-25162)) p4241x9_10 p4241x10_12
private theorem p4241x6_12 : Sum (page 4241) 192 168 (-86101) := join (a:=192) (n:=96) (m:=72) (z:=103314) (w:=(-189415)) p4241x6_9 p4241x9_12
private theorem p4241x0_12 : Sum (page 4241) 0 360 (-77799) := join (a:=0) (n:=192) (m:=168) (z:=8302) (w:=(-86101)) p4241x0_6 p4241x6_12
private theorem r4241 : Mixed 4241 4242 := rect_one (certify (K:=639) (blocks:=360) (s:=3676) (t:=(-77799)) (by decide +kernel) s4241x0_4 p4241x0_12 (by decide +kernel))
private theorem g4241 : Mixed 4242 4243 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s4243x0_1 : Sum (candidate 4243) 1 192 (-2076) := checked (by decide +kernel)
private theorem s4243x1_2 : Sum (candidate 4243) 193 192 4617 := checked (by decide +kernel)
private theorem s4243x0_2 : Sum (candidate 4243) 1 384 2541 := join (a:=1) (n:=192) (m:=192) (z:=(-2076)) (w:=4617) s4243x0_1 s4243x1_2
private theorem s4243x2_3 : Sum (candidate 4243) 385 192 165 := checked (by decide +kernel)
private theorem s4243x3_4 : Sum (candidate 4243) 577 63 918 := checked (by decide +kernel)
private theorem s4243x2_4 : Sum (candidate 4243) 385 255 1083 := join (a:=385) (n:=192) (m:=63) (z:=165) (w:=918) s4243x2_3 s4243x3_4
private theorem s4243x0_4 : Sum (candidate 4243) 1 639 3624 := join (a:=1) (n:=384) (m:=255) (z:=2541) (w:=1083) s4243x0_2 s4243x2_4
private theorem p4243x0_1 : Sum (page 4243) 0 32 217121 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4243x1_2 : Sum (page 4243) 32 32 (-174921) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4243x2_3 : Sum (page 4243) 64 32 (-223526) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4243x1_3 : Sum (page 4243) 32 64 (-398447) := join (a:=32) (n:=32) (m:=32) (z:=(-174921)) (w:=(-223526)) p4243x1_2 p4243x2_3
private theorem p4243x0_3 : Sum (page 4243) 0 96 (-181326) := join (a:=0) (n:=32) (m:=64) (z:=217121) (w:=(-398447)) p4243x0_1 p4243x1_3
private theorem p4243x3_4 : Sum (page 4243) 96 32 158532 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4243x4_5 : Sum (page 4243) 128 32 23457 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4243x5_6 : Sum (page 4243) 160 32 7609 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4243x4_6 : Sum (page 4243) 128 64 31066 := join (a:=128) (n:=32) (m:=32) (z:=23457) (w:=7609) p4243x4_5 p4243x5_6
private theorem p4243x3_6 : Sum (page 4243) 96 96 189598 := join (a:=96) (n:=32) (m:=64) (z:=158532) (w:=31066) p4243x3_4 p4243x4_6
private theorem p4243x0_6 : Sum (page 4243) 0 192 8272 := join (a:=0) (n:=96) (m:=96) (z:=(-181326)) (w:=189598) p4243x0_3 p4243x3_6
private theorem p4243x6_7 : Sum (page 4243) 192 32 (-103251) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4243x7_8 : Sum (page 4243) 224 32 113863 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4243x8_9 : Sum (page 4243) 256 32 92542 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4243x7_9 : Sum (page 4243) 224 64 206405 := join (a:=224) (n:=32) (m:=32) (z:=113863) (w:=92542) p4243x7_8 p4243x8_9
private theorem p4243x6_9 : Sum (page 4243) 192 96 103154 := join (a:=192) (n:=32) (m:=64) (z:=(-103251)) (w:=206405) p4243x6_7 p4243x7_9
private theorem p4243x9_10 : Sum (page 4243) 288 32 (-164097) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4243x10_11 : Sum (page 4243) 320 32 (-52901) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4243x11_12 : Sum (page 4243) 352 8 27825 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4243x10_12 : Sum (page 4243) 320 40 (-25076) := join (a:=320) (n:=32) (m:=8) (z:=(-52901)) (w:=27825) p4243x10_11 p4243x11_12
private theorem p4243x9_12 : Sum (page 4243) 288 72 (-189173) := join (a:=288) (n:=32) (m:=40) (z:=(-164097)) (w:=(-25076)) p4243x9_10 p4243x10_12
private theorem p4243x6_12 : Sum (page 4243) 192 168 (-86019) := join (a:=192) (n:=96) (m:=72) (z:=103154) (w:=(-189173)) p4243x6_9 p4243x9_12
private theorem p4243x0_12 : Sum (page 4243) 0 360 (-77747) := join (a:=0) (n:=192) (m:=168) (z:=8272) (w:=(-86019)) p4243x0_6 p4243x6_12
private theorem r4243 : Mixed 4243 4244 := rect_one (certify (K:=639) (blocks:=360) (s:=3624) (t:=(-77747)) (by decide +kernel) s4243x0_4 p4243x0_12 (by decide +kernel))
private theorem g4243 : Mixed 4244 4253 := from_sparse (skip_interval (n:=9) (w:=0x4018080e080f8080604) (by decide +kernel))
private theorem s4253x0_1 : Sum (candidate 4253) 1 192 (-1854) := checked (by decide +kernel)
private theorem s4253x1_2 : Sum (candidate 4253) 193 192 4111 := checked (by decide +kernel)
private theorem s4253x0_2 : Sum (candidate 4253) 1 384 2257 := join (a:=1) (n:=192) (m:=192) (z:=(-1854)) (w:=4111) s4253x0_1 s4253x1_2
private theorem s4253x2_3 : Sum (candidate 4253) 385 192 587 := checked (by decide +kernel)
private theorem s4253x3_4 : Sum (candidate 4253) 577 61 760 := checked (by decide +kernel)
private theorem s4253x2_4 : Sum (candidate 4253) 385 253 1347 := join (a:=385) (n:=192) (m:=61) (z:=587) (w:=760) s4253x2_3 s4253x3_4
private theorem s4253x0_4 : Sum (candidate 4253) 1 637 3604 := join (a:=1) (n:=384) (m:=253) (z:=2257) (w:=1347) s4253x0_2 s4253x2_4
private theorem p4253x0_1 : Sum (page 4253) 0 32 216527 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4253x1_2 : Sum (page 4253) 32 32 (-174461) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4253x2_3 : Sum (page 4253) 64 32 (-222986) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4253x1_3 : Sum (page 4253) 32 64 (-397447) := join (a:=32) (n:=32) (m:=32) (z:=(-174461)) (w:=(-222986)) p4253x1_2 p4253x2_3
private theorem p4253x0_3 : Sum (page 4253) 0 96 (-180920) := join (a:=0) (n:=32) (m:=64) (z:=216527) (w:=(-397447)) p4253x0_1 p4253x1_3
private theorem p4253x3_4 : Sum (page 4253) 96 32 158166 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4253x4_5 : Sum (page 4253) 128 32 23459 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4253x5_6 : Sum (page 4253) 160 32 7692 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4253x4_6 : Sum (page 4253) 128 64 31151 := join (a:=128) (n:=32) (m:=32) (z:=23459) (w:=7692) p4253x4_5 p4253x5_6
private theorem p4253x3_6 : Sum (page 4253) 96 96 189317 := join (a:=96) (n:=32) (m:=64) (z:=158166) (w:=31151) p4253x3_4 p4253x4_6
private theorem p4253x0_6 : Sum (page 4253) 0 192 8397 := join (a:=0) (n:=96) (m:=96) (z:=(-180920)) (w:=189317) p4253x0_3 p4253x3_6
private theorem p4253x6_7 : Sum (page 4253) 192 32 (-103036) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4253x7_8 : Sum (page 4253) 224 32 113696 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4253x8_9 : Sum (page 4253) 256 32 92274 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4253x7_9 : Sum (page 4253) 224 64 205970 := join (a:=224) (n:=32) (m:=32) (z:=113696) (w:=92274) p4253x7_8 p4253x8_9
private theorem p4253x6_9 : Sum (page 4253) 192 96 102934 := join (a:=192) (n:=32) (m:=64) (z:=(-103036)) (w:=205970) p4253x6_7 p4253x7_9
private theorem p4253x9_10 : Sum (page 4253) 288 32 (-163764) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4253x10_11 : Sum (page 4253) 320 32 (-52862) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4253x11_12 : Sum (page 4253) 352 8 27800 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4253x10_12 : Sum (page 4253) 320 40 (-25062) := join (a:=320) (n:=32) (m:=8) (z:=(-52862)) (w:=27800) p4253x10_11 p4253x11_12
private theorem p4253x9_12 : Sum (page 4253) 288 72 (-188826) := join (a:=288) (n:=32) (m:=40) (z:=(-163764)) (w:=(-25062)) p4253x9_10 p4253x10_12
private theorem p4253x6_12 : Sum (page 4253) 192 168 (-85892) := join (a:=192) (n:=96) (m:=72) (z:=102934) (w:=(-188826)) p4253x6_9 p4253x9_12
private theorem p4253x0_12 : Sum (page 4253) 0 360 (-77495) := join (a:=0) (n:=192) (m:=168) (z:=8397) (w:=(-85892)) p4253x0_6 p4253x6_12
private theorem r4253 : Mixed 4253 4254 := rect_one (certify (K:=637) (blocks:=360) (s:=3604) (t:=(-77495)) (by decide +kernel) s4253x0_4 p4253x0_12 (by decide +kernel))
private theorem g4253 : Mixed 4254 4259 := from_sparse (skip_interval (n:=5) (w:=0x2048800a02) (by decide +kernel))
private theorem s4259x0_1 : Sum (candidate 4259) 1 192 (-2154) := checked (by decide +kernel)
private theorem s4259x1_2 : Sum (candidate 4259) 193 192 4326 := checked (by decide +kernel)
private theorem s4259x0_2 : Sum (candidate 4259) 1 384 2172 := join (a:=1) (n:=192) (m:=192) (z:=(-2154)) (w:=4326) s4259x0_1 s4259x1_2
private theorem s4259x2_3 : Sum (candidate 4259) 385 192 676 := checked (by decide +kernel)
private theorem s4259x3_4 : Sum (candidate 4259) 577 60 815 := checked (by decide +kernel)
private theorem s4259x2_4 : Sum (candidate 4259) 385 252 1491 := join (a:=385) (n:=192) (m:=60) (z:=676) (w:=815) s4259x2_3 s4259x3_4
private theorem s4259x0_4 : Sum (candidate 4259) 1 636 3663 := join (a:=1) (n:=384) (m:=252) (z:=2172) (w:=1491) s4259x0_2 s4259x2_4
private theorem p4259x0_1 : Sum (page 4259) 0 32 216292 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4259x1_2 : Sum (page 4259) 32 32 (-174334) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4259x2_3 : Sum (page 4259) 64 32 (-222656) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4259x1_3 : Sum (page 4259) 32 64 (-396990) := join (a:=32) (n:=32) (m:=32) (z:=(-174334)) (w:=(-222656)) p4259x1_2 p4259x2_3
private theorem p4259x0_3 : Sum (page 4259) 0 96 (-180698) := join (a:=0) (n:=32) (m:=64) (z:=216292) (w:=(-396990)) p4259x0_1 p4259x1_3
private theorem p4259x3_4 : Sum (page 4259) 96 32 157953 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4259x4_5 : Sum (page 4259) 128 32 23455 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4259x5_6 : Sum (page 4259) 160 32 7640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4259x4_6 : Sum (page 4259) 128 64 31095 := join (a:=128) (n:=32) (m:=32) (z:=23455) (w:=7640) p4259x4_5 p4259x5_6
private theorem p4259x3_6 : Sum (page 4259) 96 96 189048 := join (a:=96) (n:=32) (m:=64) (z:=157953) (w:=31095) p4259x3_4 p4259x4_6
private theorem p4259x0_6 : Sum (page 4259) 0 192 8350 := join (a:=0) (n:=96) (m:=96) (z:=(-180698)) (w:=189048) p4259x0_3 p4259x3_6
private theorem p4259x6_7 : Sum (page 4259) 192 32 (-102873) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4259x7_8 : Sum (page 4259) 224 32 113518 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4259x8_9 : Sum (page 4259) 256 32 92147 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4259x7_9 : Sum (page 4259) 224 64 205665 := join (a:=224) (n:=32) (m:=32) (z:=113518) (w:=92147) p4259x7_8 p4259x8_9
private theorem p4259x6_9 : Sum (page 4259) 192 96 102792 := join (a:=192) (n:=32) (m:=64) (z:=(-102873)) (w:=205665) p4259x6_7 p4259x7_9
private theorem p4259x9_10 : Sum (page 4259) 288 32 (-163509) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4259x10_11 : Sum (page 4259) 320 32 (-52801) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4259x11_12 : Sum (page 4259) 352 8 27730 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4259x10_12 : Sum (page 4259) 320 40 (-25071) := join (a:=320) (n:=32) (m:=8) (z:=(-52801)) (w:=27730) p4259x10_11 p4259x11_12
private theorem p4259x9_12 : Sum (page 4259) 288 72 (-188580) := join (a:=288) (n:=32) (m:=40) (z:=(-163509)) (w:=(-25071)) p4259x9_10 p4259x10_12
private theorem p4259x6_12 : Sum (page 4259) 192 168 (-85788) := join (a:=192) (n:=96) (m:=72) (z:=102792) (w:=(-188580)) p4259x6_9 p4259x9_12
private theorem p4259x0_12 : Sum (page 4259) 0 360 (-77438) := join (a:=0) (n:=192) (m:=168) (z:=8350) (w:=(-85788)) p4259x0_6 p4259x6_12
private theorem r4259 : Mixed 4259 4260 := rect_one (certify (K:=636) (blocks:=360) (s:=3663) (t:=(-77438)) (by decide +kernel) s4259x0_4 p4259x0_12 (by decide +kernel))
private theorem g4259 : Mixed 4260 4261 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem h0_1 : Mixed 3881 3882 := r3881
private theorem h1_2 : Mixed 3882 3889 := g3881
private theorem h2_3 : Mixed 3889 3890 := r3889
private theorem h1_3 : Mixed 3882 3890 := mixed_join (b:=3889) h1_2 h2_3
private theorem h0_3 : Mixed 3881 3890 := mixed_join (b:=3882) h0_1 h1_3
private theorem h3_4 : Mixed 3890 3907 := g3889
private theorem h4_5 : Mixed 3907 3908 := r3907
private theorem h5_6 : Mixed 3908 3911 := g3907
private theorem h4_6 : Mixed 3907 3911 := mixed_join (b:=3908) h4_5 h5_6
private theorem h3_6 : Mixed 3890 3911 := mixed_join (b:=3907) h3_4 h4_6
private theorem h0_6 : Mixed 3881 3911 := mixed_join (b:=3890) h0_3 h3_6
private theorem h6_7 : Mixed 3911 3912 := r3911
private theorem h7_8 : Mixed 3912 3917 := g3911
private theorem h8_9 : Mixed 3917 3918 := r3917
private theorem h7_9 : Mixed 3912 3918 := mixed_join (b:=3917) h7_8 h8_9
private theorem h6_9 : Mixed 3911 3918 := mixed_join (b:=3912) h6_7 h7_9
private theorem h9_10 : Mixed 3918 3919 := g3917
private theorem h10_11 : Mixed 3919 3920 := r3919
private theorem h11_12 : Mixed 3920 3923 := g3919
private theorem h10_12 : Mixed 3919 3923 := mixed_join (b:=3920) h10_11 h11_12
private theorem h9_12 : Mixed 3918 3923 := mixed_join (b:=3919) h9_10 h10_12
private theorem h6_12 : Mixed 3911 3923 := mixed_join (b:=3918) h6_9 h9_12
private theorem h0_12 : Mixed 3881 3923 := mixed_join (b:=3911) h0_6 h6_12
private theorem h12_13 : Mixed 3923 3924 := r3923
private theorem h13_14 : Mixed 3924 3929 := g3923
private theorem h14_15 : Mixed 3929 3930 := r3929
private theorem h13_15 : Mixed 3924 3930 := mixed_join (b:=3929) h13_14 h14_15
private theorem h12_15 : Mixed 3923 3930 := mixed_join (b:=3924) h12_13 h13_15
private theorem h15_16 : Mixed 3930 3931 := g3929
private theorem h16_17 : Mixed 3931 3932 := r3931
private theorem h17_18 : Mixed 3932 3943 := g3931
private theorem h16_18 : Mixed 3931 3943 := mixed_join (b:=3932) h16_17 h17_18
private theorem h15_18 : Mixed 3930 3943 := mixed_join (b:=3931) h15_16 h16_18
private theorem h12_18 : Mixed 3923 3943 := mixed_join (b:=3930) h12_15 h15_18
private theorem h18_19 : Mixed 3943 3944 := r3943
private theorem h19_20 : Mixed 3944 3947 := g3943
private theorem h20_21 : Mixed 3947 3948 := r3947
private theorem h19_21 : Mixed 3944 3948 := mixed_join (b:=3947) h19_20 h20_21
private theorem h18_21 : Mixed 3943 3948 := mixed_join (b:=3944) h18_19 h19_21
private theorem h21_22 : Mixed 3948 3967 := g3947
private theorem h22_23 : Mixed 3967 3968 := r3967
private theorem h23_24 : Mixed 3968 3989 := g3967
private theorem h22_24 : Mixed 3967 3989 := mixed_join (b:=3968) h22_23 h23_24
private theorem h21_24 : Mixed 3948 3989 := mixed_join (b:=3967) h21_22 h22_24
private theorem h18_24 : Mixed 3943 3989 := mixed_join (b:=3948) h18_21 h21_24
private theorem h12_24 : Mixed 3923 3989 := mixed_join (b:=3943) h12_18 h18_24
private theorem h0_24 : Mixed 3881 3989 := mixed_join (b:=3923) h0_12 h12_24
private theorem h24_25 : Mixed 3989 3990 := r3989
private theorem h25_26 : Mixed 3990 4001 := g3989
private theorem h26_27 : Mixed 4001 4002 := r4001
private theorem h25_27 : Mixed 3990 4002 := mixed_join (b:=4001) h25_26 h26_27
private theorem h24_27 : Mixed 3989 4002 := mixed_join (b:=3990) h24_25 h25_27
private theorem h27_28 : Mixed 4002 4003 := g4001
private theorem h28_29 : Mixed 4003 4004 := r4003
private theorem h29_30 : Mixed 4004 4007 := g4003
private theorem h28_30 : Mixed 4003 4007 := mixed_join (b:=4004) h28_29 h29_30
private theorem h27_30 : Mixed 4002 4007 := mixed_join (b:=4003) h27_28 h28_30
private theorem h24_30 : Mixed 3989 4007 := mixed_join (b:=4002) h24_27 h27_30
private theorem h30_31 : Mixed 4007 4008 := r4007
private theorem h31_32 : Mixed 4008 4013 := g4007
private theorem h32_33 : Mixed 4013 4014 := r4013
private theorem h31_33 : Mixed 4008 4014 := mixed_join (b:=4013) h31_32 h32_33
private theorem h30_33 : Mixed 4007 4014 := mixed_join (b:=4008) h30_31 h31_33
private theorem h33_34 : Mixed 4014 4019 := g4013
private theorem h34_35 : Mixed 4019 4020 := r4019
private theorem h35_36 : Mixed 4020 4021 := g4019
private theorem h34_36 : Mixed 4019 4021 := mixed_join (b:=4020) h34_35 h35_36
private theorem h33_36 : Mixed 4014 4021 := mixed_join (b:=4019) h33_34 h34_36
private theorem h30_36 : Mixed 4007 4021 := mixed_join (b:=4014) h30_33 h33_36
private theorem h24_36 : Mixed 3989 4021 := mixed_join (b:=4007) h24_30 h30_36
private theorem h36_37 : Mixed 4021 4022 := r4021
private theorem h37_38 : Mixed 4022 4027 := g4021
private theorem h38_39 : Mixed 4027 4028 := r4027
private theorem h37_39 : Mixed 4022 4028 := mixed_join (b:=4027) h37_38 h38_39
private theorem h36_39 : Mixed 4021 4028 := mixed_join (b:=4022) h36_37 h37_39
private theorem h39_40 : Mixed 4028 4049 := g4027
private theorem h40_41 : Mixed 4049 4050 := r4049
private theorem h41_42 : Mixed 4050 4051 := g4049
private theorem h40_42 : Mixed 4049 4051 := mixed_join (b:=4050) h40_41 h41_42
private theorem h39_42 : Mixed 4028 4051 := mixed_join (b:=4049) h39_40 h40_42
private theorem h36_42 : Mixed 4021 4051 := mixed_join (b:=4028) h36_39 h39_42
private theorem h42_43 : Mixed 4051 4052 := r4051
private theorem h43_44 : Mixed 4052 4057 := g4051
private theorem h44_45 : Mixed 4057 4058 := r4057
private theorem h43_45 : Mixed 4052 4058 := mixed_join (b:=4057) h43_44 h44_45
private theorem h42_45 : Mixed 4051 4058 := mixed_join (b:=4052) h42_43 h43_45
private theorem h45_46 : Mixed 4058 4073 := g4057
private theorem h46_47 : Mixed 4073 4074 := r4073
private theorem h47_48 : Mixed 4074 4079 := g4073
private theorem h46_48 : Mixed 4073 4079 := mixed_join (b:=4074) h46_47 h47_48
private theorem h45_48 : Mixed 4058 4079 := mixed_join (b:=4073) h45_46 h46_48
private theorem h42_48 : Mixed 4051 4079 := mixed_join (b:=4058) h42_45 h45_48
private theorem h36_48 : Mixed 4021 4079 := mixed_join (b:=4051) h36_42 h42_48
private theorem h24_48 : Mixed 3989 4079 := mixed_join (b:=4021) h24_36 h36_48
private theorem h0_48 : Mixed 3881 4079 := mixed_join (b:=3989) h0_24 h24_48
private theorem h48_49 : Mixed 4079 4080 := r4079
private theorem h49_50 : Mixed 4080 4091 := g4079
private theorem h50_51 : Mixed 4091 4092 := r4091
private theorem h49_51 : Mixed 4080 4092 := mixed_join (b:=4091) h49_50 h50_51
private theorem h48_51 : Mixed 4079 4092 := mixed_join (b:=4080) h48_49 h49_51
private theorem h51_52 : Mixed 4092 4093 := g4091
private theorem h52_53 : Mixed 4093 4094 := r4093
private theorem h53_54 : Mixed 4094 4096 := g4093
private theorem h52_54 : Mixed 4093 4096 := mixed_join (b:=4094) h52_53 h53_54
private theorem h51_54 : Mixed 4092 4096 := mixed_join (b:=4093) h51_52 h52_54
private theorem h48_54 : Mixed 4079 4096 := mixed_join (b:=4092) h48_51 h51_54
private theorem h54_55 : Mixed 4096 4097 := r4096
private theorem h55_56 : Mixed 4097 4099 := g4096
private theorem h56_57 : Mixed 4099 4100 := r4099
private theorem h55_57 : Mixed 4097 4100 := mixed_join (b:=4099) h55_56 h56_57
private theorem h54_57 : Mixed 4096 4100 := mixed_join (b:=4097) h54_55 h55_57
private theorem h57_58 : Mixed 4100 4111 := g4099
private theorem h58_59 : Mixed 4111 4112 := r4111
private theorem h59_60 : Mixed 4112 4127 := g4111
private theorem h58_60 : Mixed 4111 4127 := mixed_join (b:=4112) h58_59 h59_60
private theorem h57_60 : Mixed 4100 4127 := mixed_join (b:=4111) h57_58 h58_60
private theorem h54_60 : Mixed 4096 4127 := mixed_join (b:=4100) h54_57 h57_60
private theorem h48_60 : Mixed 4079 4127 := mixed_join (b:=4096) h48_54 h54_60
private theorem h60_61 : Mixed 4127 4128 := r4127
private theorem h61_62 : Mixed 4128 4129 := g4127
private theorem h62_63 : Mixed 4129 4130 := r4129
private theorem h61_63 : Mixed 4128 4130 := mixed_join (b:=4129) h61_62 h62_63
private theorem h60_63 : Mixed 4127 4130 := mixed_join (b:=4128) h60_61 h61_63
private theorem h63_64 : Mixed 4130 4133 := g4129
private theorem h64_65 : Mixed 4133 4134 := r4133
private theorem h65_66 : Mixed 4134 4139 := g4133
private theorem h64_66 : Mixed 4133 4139 := mixed_join (b:=4134) h64_65 h65_66
private theorem h63_66 : Mixed 4130 4139 := mixed_join (b:=4133) h63_64 h64_66
private theorem h60_66 : Mixed 4127 4139 := mixed_join (b:=4130) h60_63 h63_66
private theorem h66_67 : Mixed 4139 4140 := r4139
private theorem h67_68 : Mixed 4140 4153 := g4139
private theorem h68_69 : Mixed 4153 4154 := r4153
private theorem h67_69 : Mixed 4140 4154 := mixed_join (b:=4153) h67_68 h68_69
private theorem h66_69 : Mixed 4139 4154 := mixed_join (b:=4140) h66_67 h67_69
private theorem h69_70 : Mixed 4154 4157 := g4153
private theorem h70_71 : Mixed 4157 4158 := r4157
private theorem h71_72 : Mixed 4158 4159 := g4157
private theorem h70_72 : Mixed 4157 4159 := mixed_join (b:=4158) h70_71 h71_72
private theorem h69_72 : Mixed 4154 4159 := mixed_join (b:=4157) h69_70 h70_72
private theorem h66_72 : Mixed 4139 4159 := mixed_join (b:=4154) h66_69 h69_72
private theorem h60_72 : Mixed 4127 4159 := mixed_join (b:=4139) h60_66 h66_72
private theorem h48_72 : Mixed 4079 4159 := mixed_join (b:=4127) h48_60 h60_72
private theorem h72_73 : Mixed 4159 4160 := r4159
private theorem h73_74 : Mixed 4160 4177 := g4159
private theorem h74_75 : Mixed 4177 4178 := r4177
private theorem h73_75 : Mixed 4160 4178 := mixed_join (b:=4177) h73_74 h74_75
private theorem h72_75 : Mixed 4159 4178 := mixed_join (b:=4160) h72_73 h73_75
private theorem h75_76 : Mixed 4178 4201 := g4177
private theorem h76_77 : Mixed 4201 4202 := r4201
private theorem h77_78 : Mixed 4202 4211 := g4201
private theorem h76_78 : Mixed 4201 4211 := mixed_join (b:=4202) h76_77 h77_78
private theorem h75_78 : Mixed 4178 4211 := mixed_join (b:=4201) h75_76 h76_78
private theorem h72_78 : Mixed 4159 4211 := mixed_join (b:=4178) h72_75 h75_78
private theorem h78_79 : Mixed 4211 4212 := r4211
private theorem h79_80 : Mixed 4212 4217 := g4211
private theorem h80_81 : Mixed 4217 4218 := r4217
private theorem h79_81 : Mixed 4212 4218 := mixed_join (b:=4217) h79_80 h80_81
private theorem h78_81 : Mixed 4211 4218 := mixed_join (b:=4212) h78_79 h79_81
private theorem h81_82 : Mixed 4218 4219 := g4217
private theorem h82_83 : Mixed 4219 4220 := r4219
private theorem h83_84 : Mixed 4220 4229 := g4219
private theorem h82_84 : Mixed 4219 4229 := mixed_join (b:=4220) h82_83 h83_84
private theorem h81_84 : Mixed 4218 4229 := mixed_join (b:=4219) h81_82 h82_84
private theorem h78_84 : Mixed 4211 4229 := mixed_join (b:=4218) h78_81 h81_84
private theorem h72_84 : Mixed 4159 4229 := mixed_join (b:=4211) h72_78 h78_84
private theorem h84_85 : Mixed 4229 4230 := r4229
private theorem h85_86 : Mixed 4230 4231 := g4229
private theorem h86_87 : Mixed 4231 4232 := r4231
private theorem h85_87 : Mixed 4230 4232 := mixed_join (b:=4231) h85_86 h86_87
private theorem h84_87 : Mixed 4229 4232 := mixed_join (b:=4230) h84_85 h85_87
private theorem h87_88 : Mixed 4232 4241 := g4231
private theorem h88_89 : Mixed 4241 4242 := r4241
private theorem h89_90 : Mixed 4242 4243 := g4241
private theorem h88_90 : Mixed 4241 4243 := mixed_join (b:=4242) h88_89 h89_90
private theorem h87_90 : Mixed 4232 4243 := mixed_join (b:=4241) h87_88 h88_90
private theorem h84_90 : Mixed 4229 4243 := mixed_join (b:=4232) h84_87 h87_90
private theorem h90_91 : Mixed 4243 4244 := r4243
private theorem h91_92 : Mixed 4244 4253 := g4243
private theorem h92_93 : Mixed 4253 4254 := r4253
private theorem h91_93 : Mixed 4244 4254 := mixed_join (b:=4253) h91_92 h92_93
private theorem h90_93 : Mixed 4243 4254 := mixed_join (b:=4244) h90_91 h91_93
private theorem h93_94 : Mixed 4254 4259 := g4253
private theorem h94_95 : Mixed 4259 4260 := r4259
private theorem h95_96 : Mixed 4260 4261 := g4259
private theorem h94_96 : Mixed 4259 4261 := mixed_join (b:=4260) h94_95 h95_96
private theorem h93_96 : Mixed 4254 4261 := mixed_join (b:=4259) h93_94 h94_96
private theorem h90_96 : Mixed 4243 4261 := mixed_join (b:=4254) h90_93 h93_96
private theorem h84_96 : Mixed 4229 4261 := mixed_join (b:=4243) h84_90 h90_96
private theorem h72_96 : Mixed 4159 4261 := mixed_join (b:=4229) h72_84 h84_96
private theorem h48_96 : Mixed 4079 4261 := mixed_join (b:=4159) h48_72 h72_96
private theorem h0_96 : Mixed 3881 4261 := mixed_join (b:=4079) h0_48 h48_96
public theorem rows : Mixed 3881 4261 := h0_96
end ButheNumeric.Rect.RectGroup012
