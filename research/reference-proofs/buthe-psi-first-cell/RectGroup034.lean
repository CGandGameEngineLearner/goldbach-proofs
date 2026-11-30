module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup034
private theorem s13259x0_1 : Sum (candidate 13259) 1 192 1243 := checked (by decide +kernel)
private theorem s13259x1_2 : Sum (candidate 13259) 193 169 (-3600) := checked (by decide +kernel)
private theorem s13259x0_2 : Sum (candidate 13259) 1 361 (-2357) := join (a:=1) (n:=192) (m:=169) (z:=1243) (w:=(-3600)) s13259x0_1 s13259x1_2
private theorem p13259x0_1 : Sum (page 13259) 0 32 69421 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13259x1_2 : Sum (page 13259) 32 32 (-55996) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13259x2_3 : Sum (page 13259) 64 32 (-71485) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13259x1_3 : Sum (page 13259) 32 64 (-127481) := join (a:=32) (n:=32) (m:=32) (z:=(-55996)) (w:=(-71485)) p13259x1_2 p13259x2_3
private theorem p13259x0_3 : Sum (page 13259) 0 96 (-58060) := join (a:=0) (n:=32) (m:=64) (z:=69421) (w:=(-127481)) p13259x0_1 p13259x1_3
private theorem p13259x3_4 : Sum (page 13259) 96 32 50757 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13259x4_5 : Sum (page 13259) 128 32 7555 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13259x3_5 : Sum (page 13259) 96 64 58312 := join (a:=96) (n:=32) (m:=32) (z:=50757) (w:=7555) p13259x3_4 p13259x4_5
private theorem p13259x5_6 : Sum (page 13259) 160 32 2389 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13259x6_7 : Sum (page 13259) 192 12 (-25192) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13259x5_7 : Sum (page 13259) 160 44 (-22803) := join (a:=160) (n:=32) (m:=12) (z:=2389) (w:=(-25192)) p13259x5_6 p13259x6_7
private theorem p13259x3_7 : Sum (page 13259) 96 108 35509 := join (a:=96) (n:=64) (m:=44) (z:=58312) (w:=(-22803)) p13259x3_5 p13259x5_7
private theorem p13259x0_7 : Sum (page 13259) 0 204 (-22551) := join (a:=0) (n:=96) (m:=108) (z:=(-58060)) (w:=35509) p13259x0_3 p13259x3_7
private theorem r13259 : Mixed 13259 13260 := rect_one (certify (K:=361) (blocks:=204) (s:=(-2357)) (t:=(-22551)) (by decide +kernel) s13259x0_2 p13259x0_7 (by decide +kernel))
private theorem g13259 : Mixed 13260 13267 := from_sparse (skip_interval (n:=7) (w:=0x80a1001808b204) (by decide +kernel))
private theorem s13267x0_1 : Sum (candidate 13267) 1 192 1222 := checked (by decide +kernel)
private theorem s13267x1_2 : Sum (candidate 13267) 193 168 (-3552) := checked (by decide +kernel)
private theorem s13267x0_2 : Sum (candidate 13267) 1 360 (-2330) := join (a:=1) (n:=192) (m:=168) (z:=1222) (w:=(-3552)) s13267x0_1 s13267x1_2
private theorem p13267x0_1 : Sum (page 13267) 0 32 69402 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13267x1_2 : Sum (page 13267) 32 32 (-55939) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13267x2_3 : Sum (page 13267) 64 32 (-71445) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13267x1_3 : Sum (page 13267) 32 64 (-127384) := join (a:=32) (n:=32) (m:=32) (z:=(-55939)) (w:=(-71445)) p13267x1_2 p13267x2_3
private theorem p13267x0_3 : Sum (page 13267) 0 96 (-57982) := join (a:=0) (n:=32) (m:=64) (z:=69402) (w:=(-127384)) p13267x0_1 p13267x1_3
private theorem p13267x3_4 : Sum (page 13267) 96 32 50639 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13267x4_5 : Sum (page 13267) 128 32 7529 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13267x3_5 : Sum (page 13267) 96 64 58168 := join (a:=96) (n:=32) (m:=32) (z:=50639) (w:=7529) p13267x3_4 p13267x4_5
private theorem p13267x5_6 : Sum (page 13267) 160 32 2430 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13267x6_7 : Sum (page 13267) 192 12 (-25125) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13267x5_7 : Sum (page 13267) 160 44 (-22695) := join (a:=160) (n:=32) (m:=12) (z:=2430) (w:=(-25125)) p13267x5_6 p13267x6_7
private theorem p13267x3_7 : Sum (page 13267) 96 108 35473 := join (a:=96) (n:=64) (m:=44) (z:=58168) (w:=(-22695)) p13267x3_5 p13267x5_7
private theorem p13267x0_7 : Sum (page 13267) 0 204 (-22509) := join (a:=0) (n:=96) (m:=108) (z:=(-57982)) (w:=35473) p13267x0_3 p13267x3_7
private theorem r13267 : Mixed 13267 13268 := rect_one (certify (K:=360) (blocks:=204) (s:=(-2330)) (t:=(-22509)) (by decide +kernel) s13267x0_2 p13267x0_7 (by decide +kernel))
private theorem g13267 : Mixed 13268 13291 := from_sparse (skip_interval (n:=23) (w:=0x8c208018080a04128080620188081604048081a080b8080604) (by decide +kernel))
private theorem s13291x0_1 : Sum (candidate 13291) 1 192 960 := checked (by decide +kernel)
private theorem s13291x1_2 : Sum (candidate 13291) 193 168 (-3386) := checked (by decide +kernel)
private theorem s13291x0_2 : Sum (candidate 13291) 1 360 (-2426) := join (a:=1) (n:=192) (m:=168) (z:=960) (w:=(-3386)) s13291x0_1 s13291x1_2
private theorem p13291x0_1 : Sum (page 13291) 0 32 69297 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13291x1_2 : Sum (page 13291) 32 32 (-55863) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13291x2_3 : Sum (page 13291) 64 32 (-71325) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13291x1_3 : Sum (page 13291) 32 64 (-127188) := join (a:=32) (n:=32) (m:=32) (z:=(-55863)) (w:=(-71325)) p13291x1_2 p13291x2_3
private theorem p13291x0_3 : Sum (page 13291) 0 96 (-57891) := join (a:=0) (n:=32) (m:=64) (z:=69297) (w:=(-127188)) p13291x0_1 p13291x1_3
private theorem p13291x3_4 : Sum (page 13291) 96 32 50602 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13291x4_5 : Sum (page 13291) 128 32 7582 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13291x3_5 : Sum (page 13291) 96 64 58184 := join (a:=96) (n:=32) (m:=32) (z:=50602) (w:=7582) p13291x3_4 p13291x4_5
private theorem p13291x5_6 : Sum (page 13291) 160 32 2399 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13291x6_7 : Sum (page 13291) 192 12 (-25105) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13291x5_7 : Sum (page 13291) 160 44 (-22706) := join (a:=160) (n:=32) (m:=12) (z:=2399) (w:=(-25105)) p13291x5_6 p13291x6_7
private theorem p13291x3_7 : Sum (page 13291) 96 108 35478 := join (a:=96) (n:=64) (m:=44) (z:=58184) (w:=(-22706)) p13291x3_5 p13291x5_7
private theorem p13291x0_7 : Sum (page 13291) 0 204 (-22413) := join (a:=0) (n:=96) (m:=108) (z:=(-57891)) (w:=35478) p13291x0_3 p13291x3_7
private theorem r13291 : Mixed 13291 13292 := rect_one (certify (K:=360) (blocks:=204) (s:=(-2426)) (t:=(-22413)) (by decide +kernel) s13291x0_2 p13291x0_7 (by decide +kernel))
private theorem g13291 : Mixed 13292 13297 := from_sparse (skip_interval (n:=5) (w:=0x10028081204) (by decide +kernel))
private theorem s13297x0_1 : Sum (candidate 13297) 1 192 1045 := checked (by decide +kernel)
private theorem s13297x1_2 : Sum (candidate 13297) 193 168 (-3370) := checked (by decide +kernel)
private theorem s13297x0_2 : Sum (candidate 13297) 1 360 (-2325) := join (a:=1) (n:=192) (m:=168) (z:=1045) (w:=(-3370)) s13297x0_1 s13297x1_2
private theorem p13297x0_1 : Sum (page 13297) 0 32 69285 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13297x1_2 : Sum (page 13297) 32 32 (-55854) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13297x2_3 : Sum (page 13297) 64 32 (-71319) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13297x1_3 : Sum (page 13297) 32 64 (-127173) := join (a:=32) (n:=32) (m:=32) (z:=(-55854)) (w:=(-71319)) p13297x1_2 p13297x2_3
private theorem p13297x0_3 : Sum (page 13297) 0 96 (-57888) := join (a:=0) (n:=32) (m:=64) (z:=69285) (w:=(-127173)) p13297x0_1 p13297x1_3
private theorem p13297x3_4 : Sum (page 13297) 96 32 50573 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13297x4_5 : Sum (page 13297) 128 32 7507 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13297x3_5 : Sum (page 13297) 96 64 58080 := join (a:=96) (n:=32) (m:=32) (z:=50573) (w:=7507) p13297x3_4 p13297x4_5
private theorem p13297x5_6 : Sum (page 13297) 160 32 2383 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13297x6_7 : Sum (page 13297) 192 12 (-25089) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13297x5_7 : Sum (page 13297) 160 44 (-22706) := join (a:=160) (n:=32) (m:=12) (z:=2383) (w:=(-25089)) p13297x5_6 p13297x6_7
private theorem p13297x3_7 : Sum (page 13297) 96 108 35374 := join (a:=96) (n:=64) (m:=44) (z:=58080) (w:=(-22706)) p13297x3_5 p13297x5_7
private theorem p13297x0_7 : Sum (page 13297) 0 204 (-22514) := join (a:=0) (n:=96) (m:=108) (z:=(-57888)) (w:=35374) p13297x0_3 p13297x3_7
private theorem r13297 : Mixed 13297 13298 := rect_one (certify (K:=360) (blocks:=204) (s:=(-2325)) (t:=(-22514)) (by decide +kernel) s13297x0_2 p13297x0_7 (by decide +kernel))
private theorem g13297 : Mixed 13298 13309 := from_sparse (skip_interval (n:=11) (w:=0x100e02018206a02178100602) (by decide +kernel))
private theorem s13309x0_1 : Sum (candidate 13309) 1 192 1233 := checked (by decide +kernel)
private theorem s13309x1_2 : Sum (candidate 13309) 193 167 (-3566) := checked (by decide +kernel)
private theorem s13309x0_2 : Sum (candidate 13309) 1 359 (-2333) := join (a:=1) (n:=192) (m:=167) (z:=1233) (w:=(-3566)) s13309x0_1 s13309x1_2
private theorem p13309x0_1 : Sum (page 13309) 0 32 69217 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13309x1_2 : Sum (page 13309) 32 32 (-55735) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13309x2_3 : Sum (page 13309) 64 32 (-71280) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13309x1_3 : Sum (page 13309) 32 64 (-127015) := join (a:=32) (n:=32) (m:=32) (z:=(-55735)) (w:=(-71280)) p13309x1_2 p13309x2_3
private theorem p13309x0_3 : Sum (page 13309) 0 96 (-57798) := join (a:=0) (n:=32) (m:=64) (z:=69217) (w:=(-127015)) p13309x0_1 p13309x1_3
private theorem p13309x3_4 : Sum (page 13309) 96 32 50503 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13309x4_5 : Sum (page 13309) 128 32 7480 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13309x3_5 : Sum (page 13309) 96 64 57983 := join (a:=96) (n:=32) (m:=32) (z:=50503) (w:=7480) p13309x3_4 p13309x4_5
private theorem p13309x5_6 : Sum (page 13309) 160 32 2441 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13309x6_7 : Sum (page 13309) 192 12 (-25063) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13309x5_7 : Sum (page 13309) 160 44 (-22622) := join (a:=160) (n:=32) (m:=12) (z:=2441) (w:=(-25063)) p13309x5_6 p13309x6_7
private theorem p13309x3_7 : Sum (page 13309) 96 108 35361 := join (a:=96) (n:=64) (m:=44) (z:=57983) (w:=(-22622)) p13309x3_5 p13309x5_7
private theorem p13309x0_7 : Sum (page 13309) 0 204 (-22437) := join (a:=0) (n:=96) (m:=108) (z:=(-57798)) (w:=35361) p13309x0_3 p13309x3_7
private theorem r13309 : Mixed 13309 13310 := rect_one (certify (K:=359) (blocks:=204) (s:=(-2333)) (t:=(-22437)) (by decide +kernel) s13309x0_2 p13309x0_7 (by decide +kernel))
private theorem g13309 : Mixed 13310 13313 := from_sparse (skip_interval (n:=3) (w:=0x343602) (by decide +kernel))
private theorem s13313x0_1 : Sum (candidate 13313) 1 192 1065 := checked (by decide +kernel)
private theorem s13313x1_2 : Sum (candidate 13313) 193 167 (-3562) := checked (by decide +kernel)
private theorem s13313x0_2 : Sum (candidate 13313) 1 359 (-2497) := join (a:=1) (n:=192) (m:=167) (z:=1065) (w:=(-3562)) s13313x0_1 s13313x1_2
private theorem p13313x0_1 : Sum (page 13313) 0 32 69164 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13313x1_2 : Sum (page 13313) 32 32 (-55807) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13313x2_3 : Sum (page 13313) 64 32 (-71194) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13313x1_3 : Sum (page 13313) 32 64 (-127001) := join (a:=32) (n:=32) (m:=32) (z:=(-55807)) (w:=(-71194)) p13313x1_2 p13313x2_3
private theorem p13313x0_3 : Sum (page 13313) 0 96 (-57837) := join (a:=0) (n:=32) (m:=64) (z:=69164) (w:=(-127001)) p13313x0_1 p13313x1_3
private theorem p13313x3_4 : Sum (page 13313) 96 32 50537 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13313x4_5 : Sum (page 13313) 128 32 7571 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13313x3_5 : Sum (page 13313) 96 64 58108 := join (a:=96) (n:=32) (m:=32) (z:=50537) (w:=7571) p13313x3_4 p13313x4_5
private theorem p13313x5_6 : Sum (page 13313) 160 32 2467 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13313x6_7 : Sum (page 13313) 192 12 (-25011) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13313x5_7 : Sum (page 13313) 160 44 (-22544) := join (a:=160) (n:=32) (m:=12) (z:=2467) (w:=(-25011)) p13313x5_6 p13313x6_7
private theorem p13313x3_7 : Sum (page 13313) 96 108 35564 := join (a:=96) (n:=64) (m:=44) (z:=58108) (w:=(-22544)) p13313x3_5 p13313x5_7
private theorem p13313x0_7 : Sum (page 13313) 0 204 (-22273) := join (a:=0) (n:=96) (m:=108) (z:=(-57837)) (w:=35564) p13313x0_3 p13313x3_7
private theorem r13313 : Mixed 13313 13314 := rect_one (certify (K:=359) (blocks:=204) (s:=(-2497)) (t:=(-22273)) (by decide +kernel) s13313x0_2 p13313x0_7 (by decide +kernel))
private theorem g13313 : Mixed 13314 13327 := from_sparse (skip_interval (n:=13) (w:=0x20c8100602038202602018100a02) (by decide +kernel))
private theorem s13327x0_1 : Sum (candidate 13327) 1 192 1362 := checked (by decide +kernel)
private theorem s13327x1_2 : Sum (candidate 13327) 193 167 (-3638) := checked (by decide +kernel)
private theorem s13327x0_2 : Sum (candidate 13327) 1 359 (-2276) := join (a:=1) (n:=192) (m:=167) (z:=1362) (w:=(-3638)) s13327x0_1 s13327x1_2
private theorem p13327x0_1 : Sum (page 13327) 0 32 69164 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13327x1_2 : Sum (page 13327) 32 32 (-55747) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13327x2_3 : Sum (page 13327) 64 32 (-71163) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13327x1_3 : Sum (page 13327) 32 64 (-126910) := join (a:=32) (n:=32) (m:=32) (z:=(-55747)) (w:=(-71163)) p13327x1_2 p13327x2_3
private theorem p13327x0_3 : Sum (page 13327) 0 96 (-57746) := join (a:=0) (n:=32) (m:=64) (z:=69164) (w:=(-126910)) p13327x0_1 p13327x1_3
private theorem p13327x3_4 : Sum (page 13327) 96 32 50432 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13327x4_5 : Sum (page 13327) 128 32 7453 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13327x3_5 : Sum (page 13327) 96 64 57885 := join (a:=96) (n:=32) (m:=32) (z:=50432) (w:=7453) p13327x3_4 p13327x4_5
private theorem p13327x5_6 : Sum (page 13327) 160 32 2412 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13327x6_7 : Sum (page 13327) 192 12 (-25045) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13327x5_7 : Sum (page 13327) 160 44 (-22633) := join (a:=160) (n:=32) (m:=12) (z:=2412) (w:=(-25045)) p13327x5_6 p13327x6_7
private theorem p13327x3_7 : Sum (page 13327) 96 108 35252 := join (a:=96) (n:=64) (m:=44) (z:=57885) (w:=(-22633)) p13327x3_5 p13327x5_7
private theorem p13327x0_7 : Sum (page 13327) 0 204 (-22494) := join (a:=0) (n:=96) (m:=108) (z:=(-57746)) (w:=35252) p13327x0_3 p13327x3_7
private theorem r13327 : Mixed 13327 13328 := rect_one (certify (K:=359) (blocks:=204) (s:=(-2276)) (t:=(-22494)) (by decide +kernel) s13327x0_2 p13327x0_7 (by decide +kernel))
private theorem g13327 : Mixed 13328 13331 := from_sparse (skip_interval (n:=3) (w:=0x81210) (by decide +kernel))
private theorem s13331x0_1 : Sum (candidate 13331) 1 192 1253 := checked (by decide +kernel)
private theorem s13331x1_2 : Sum (candidate 13331) 193 168 (-3648) := checked (by decide +kernel)
private theorem s13331x0_2 : Sum (candidate 13331) 1 360 (-2395) := join (a:=1) (n:=192) (m:=168) (z:=1253) (w:=(-3648)) s13331x0_1 s13331x1_2
private theorem p13331x0_1 : Sum (page 13331) 0 32 69082 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13331x1_2 : Sum (page 13331) 32 32 (-55665) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13331x2_3 : Sum (page 13331) 64 32 (-71065) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13331x1_3 : Sum (page 13331) 32 64 (-126730) := join (a:=32) (n:=32) (m:=32) (z:=(-55665)) (w:=(-71065)) p13331x1_2 p13331x2_3
private theorem p13331x0_3 : Sum (page 13331) 0 96 (-57648) := join (a:=0) (n:=32) (m:=64) (z:=69082) (w:=(-126730)) p13331x0_1 p13331x1_3
private theorem p13331x3_4 : Sum (page 13331) 96 32 50450 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13331x4_5 : Sum (page 13331) 128 32 7436 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13331x3_5 : Sum (page 13331) 96 64 57886 := join (a:=96) (n:=32) (m:=32) (z:=50450) (w:=7436) p13331x3_4 p13331x4_5
private theorem p13331x5_6 : Sum (page 13331) 160 32 2425 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13331x6_7 : Sum (page 13331) 192 11 (-19707) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13331x5_7 : Sum (page 13331) 160 43 (-17282) := join (a:=160) (n:=32) (m:=11) (z:=2425) (w:=(-19707)) p13331x5_6 p13331x6_7
private theorem p13331x3_7 : Sum (page 13331) 96 107 40604 := join (a:=96) (n:=64) (m:=43) (z:=57886) (w:=(-17282)) p13331x3_5 p13331x5_7
private theorem p13331x0_7 : Sum (page 13331) 0 203 (-17044) := join (a:=0) (n:=96) (m:=107) (z:=(-57648)) (w:=40604) p13331x0_3 p13331x3_7
private theorem r13331 : Mixed 13331 13332 := rect_one (certify (K:=360) (blocks:=203) (s:=(-2395)) (t:=(-17044)) (by decide +kernel) s13331x0_2 p13331x0_7 (by decide +kernel))
private theorem g13331 : Mixed 13332 13337 := from_sparse (skip_interval (n:=5) (w:=0x8018088604) (by decide +kernel))
private theorem s13337x0_1 : Sum (candidate 13337) 1 192 1008 := checked (by decide +kernel)
private theorem s13337x1_2 : Sum (candidate 13337) 193 168 (-3616) := checked (by decide +kernel)
private theorem s13337x0_2 : Sum (candidate 13337) 1 360 (-2608) := join (a:=1) (n:=192) (m:=168) (z:=1008) (w:=(-3616)) s13337x0_1 s13337x1_2
private theorem p13337x0_1 : Sum (page 13337) 0 32 69061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13337x1_2 : Sum (page 13337) 32 32 (-55630) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13337x2_3 : Sum (page 13337) 64 32 (-71096) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13337x1_3 : Sum (page 13337) 32 64 (-126726) := join (a:=32) (n:=32) (m:=32) (z:=(-55630)) (w:=(-71096)) p13337x1_2 p13337x2_3
private theorem p13337x0_3 : Sum (page 13337) 0 96 (-57665) := join (a:=0) (n:=32) (m:=64) (z:=69061) (w:=(-126726)) p13337x0_1 p13337x1_3
private theorem p13337x3_4 : Sum (page 13337) 96 32 50476 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13337x4_5 : Sum (page 13337) 128 32 7495 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13337x3_5 : Sum (page 13337) 96 64 57971 := join (a:=96) (n:=32) (m:=32) (z:=50476) (w:=7495) p13337x3_4 p13337x4_5
private theorem p13337x5_6 : Sum (page 13337) 160 32 2491 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13337x6_7 : Sum (page 13337) 192 11 (-19628) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13337x5_7 : Sum (page 13337) 160 43 (-17137) := join (a:=160) (n:=32) (m:=11) (z:=2491) (w:=(-19628)) p13337x5_6 p13337x6_7
private theorem p13337x3_7 : Sum (page 13337) 96 107 40834 := join (a:=96) (n:=64) (m:=43) (z:=57971) (w:=(-17137)) p13337x3_5 p13337x5_7
private theorem p13337x0_7 : Sum (page 13337) 0 203 (-16831) := join (a:=0) (n:=96) (m:=107) (z:=(-57665)) (w:=40834) p13337x0_3 p13337x3_7
private theorem r13337 : Mixed 13337 13338 := rect_one (certify (K:=360) (blocks:=203) (s:=(-2608)) (t:=(-16831)) (by decide +kernel) s13337x0_2 p13337x0_7 (by decide +kernel))
private theorem g13337 : Mixed 13338 13339 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s13339x0_1 : Sum (candidate 13339) 1 192 1056 := checked (by decide +kernel)
private theorem s13339x1_2 : Sum (candidate 13339) 193 168 (-3586) := checked (by decide +kernel)
private theorem s13339x0_2 : Sum (candidate 13339) 1 360 (-2530) := join (a:=1) (n:=192) (m:=168) (z:=1056) (w:=(-3586)) s13339x0_1 s13339x1_2
private theorem p13339x0_1 : Sum (page 13339) 0 32 68990 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13339x1_2 : Sum (page 13339) 32 32 (-55644) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13339x2_3 : Sum (page 13339) 64 32 (-71095) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13339x1_3 : Sum (page 13339) 32 64 (-126739) := join (a:=32) (n:=32) (m:=32) (z:=(-55644)) (w:=(-71095)) p13339x1_2 p13339x2_3
private theorem p13339x0_3 : Sum (page 13339) 0 96 (-57749) := join (a:=0) (n:=32) (m:=64) (z:=68990) (w:=(-126739)) p13339x0_1 p13339x1_3
private theorem p13339x3_4 : Sum (page 13339) 96 32 50460 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13339x4_5 : Sum (page 13339) 128 32 7530 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13339x3_5 : Sum (page 13339) 96 64 57990 := join (a:=96) (n:=32) (m:=32) (z:=50460) (w:=7530) p13339x3_4 p13339x4_5
private theorem p13339x5_6 : Sum (page 13339) 160 32 2478 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13339x6_7 : Sum (page 13339) 192 11 (-19628) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13339x5_7 : Sum (page 13339) 160 43 (-17150) := join (a:=160) (n:=32) (m:=11) (z:=2478) (w:=(-19628)) p13339x5_6 p13339x6_7
private theorem p13339x3_7 : Sum (page 13339) 96 107 40840 := join (a:=96) (n:=64) (m:=43) (z:=57990) (w:=(-17150)) p13339x3_5 p13339x5_7
private theorem p13339x0_7 : Sum (page 13339) 0 203 (-16909) := join (a:=0) (n:=96) (m:=107) (z:=(-57749)) (w:=40840) p13339x0_3 p13339x3_7
private theorem r13339 : Mixed 13339 13340 := rect_one (certify (K:=360) (blocks:=203) (s:=(-2530)) (t:=(-16909)) (by decide +kernel) s13339x0_2 p13339x0_7 (by decide +kernel))
private theorem g13339 : Mixed 13340 13367 := from_sparse (skip_interval (n:=27) (w:=0x86e04038083e10018084a04028080608278080e04048080a20058080604) (by decide +kernel))
private theorem s13367x0_1 : Sum (candidate 13367) 1 192 1159 := checked (by decide +kernel)
private theorem s13367x1_2 : Sum (candidate 13367) 193 167 (-3652) := checked (by decide +kernel)
private theorem s13367x0_2 : Sum (candidate 13367) 1 359 (-2493) := join (a:=1) (n:=192) (m:=167) (z:=1159) (w:=(-3652)) s13367x0_1 s13367x1_2
private theorem p13367x0_1 : Sum (page 13367) 0 32 68941 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13367x1_2 : Sum (page 13367) 32 32 (-55511) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13367x2_3 : Sum (page 13367) 64 32 (-70910) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13367x1_3 : Sum (page 13367) 32 64 (-126421) := join (a:=32) (n:=32) (m:=32) (z:=(-55511)) (w:=(-70910)) p13367x1_2 p13367x2_3
private theorem p13367x0_3 : Sum (page 13367) 0 96 (-57480) := join (a:=0) (n:=32) (m:=64) (z:=68941) (w:=(-126421)) p13367x0_1 p13367x1_3
private theorem p13367x3_4 : Sum (page 13367) 96 32 50269 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13367x4_5 : Sum (page 13367) 128 32 7504 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13367x3_5 : Sum (page 13367) 96 64 57773 := join (a:=96) (n:=32) (m:=32) (z:=50269) (w:=7504) p13367x3_4 p13367x4_5
private theorem p13367x5_6 : Sum (page 13367) 160 32 2440 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13367x6_7 : Sum (page 13367) 192 11 (-19625) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13367x5_7 : Sum (page 13367) 160 43 (-17185) := join (a:=160) (n:=32) (m:=11) (z:=2440) (w:=(-19625)) p13367x5_6 p13367x6_7
private theorem p13367x3_7 : Sum (page 13367) 96 107 40588 := join (a:=96) (n:=64) (m:=43) (z:=57773) (w:=(-17185)) p13367x3_5 p13367x5_7
private theorem p13367x0_7 : Sum (page 13367) 0 203 (-16892) := join (a:=0) (n:=96) (m:=107) (z:=(-57480)) (w:=40588) p13367x0_3 p13367x3_7
private theorem r13367 : Mixed 13367 13368 := rect_one (certify (K:=359) (blocks:=203) (s:=(-2493)) (t:=(-16892)) (by decide +kernel) s13367x0_2 p13367x0_7 (by decide +kernel))
private theorem g13367 : Mixed 13368 13381 := from_sparse (skip_interval (n:=13) (w:=0x4088080640358085604018083a08) (by decide +kernel))
private theorem s13381x0_1 : Sum (candidate 13381) 1 192 1172 := checked (by decide +kernel)
private theorem s13381x1_2 : Sum (candidate 13381) 193 167 (-3710) := checked (by decide +kernel)
private theorem s13381x0_2 : Sum (candidate 13381) 1 359 (-2538) := join (a:=1) (n:=192) (m:=167) (z:=1172) (w:=(-3710)) s13381x0_1 s13381x1_2
private theorem p13381x0_1 : Sum (page 13381) 0 32 68844 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13381x1_2 : Sum (page 13381) 32 32 (-55401) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13381x2_3 : Sum (page 13381) 64 32 (-70839) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13381x1_3 : Sum (page 13381) 32 64 (-126240) := join (a:=32) (n:=32) (m:=32) (z:=(-55401)) (w:=(-70839)) p13381x1_2 p13381x2_3
private theorem p13381x0_3 : Sum (page 13381) 0 96 (-57396) := join (a:=0) (n:=32) (m:=64) (z:=68844) (w:=(-126240)) p13381x0_1 p13381x1_3
private theorem p13381x3_4 : Sum (page 13381) 96 32 50282 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13381x4_5 : Sum (page 13381) 128 32 7415 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13381x3_5 : Sum (page 13381) 96 64 57697 := join (a:=96) (n:=32) (m:=32) (z:=50282) (w:=7415) p13381x3_4 p13381x4_5
private theorem p13381x5_6 : Sum (page 13381) 160 32 2405 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13381x6_7 : Sum (page 13381) 192 11 (-19553) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13381x5_7 : Sum (page 13381) 160 43 (-17148) := join (a:=160) (n:=32) (m:=11) (z:=2405) (w:=(-19553)) p13381x5_6 p13381x6_7
private theorem p13381x3_7 : Sum (page 13381) 96 107 40549 := join (a:=96) (n:=64) (m:=43) (z:=57697) (w:=(-17148)) p13381x3_5 p13381x5_7
private theorem p13381x0_7 : Sum (page 13381) 0 203 (-16847) := join (a:=0) (n:=96) (m:=107) (z:=(-57396)) (w:=40549) p13381x0_3 p13381x3_7
private theorem r13381 : Mixed 13381 13382 := rect_one (certify (K:=359) (blocks:=203) (s:=(-2538)) (t:=(-16847)) (by decide +kernel) s13381x0_2 p13381x0_7 (by decide +kernel))
private theorem g13381 : Mixed 13382 13397 := from_sparse (skip_interval (n:=15) (w:=0x1006021d8400e02018101602028201202) (by decide +kernel))
private theorem s13397x0_1 : Sum (candidate 13397) 1 192 1077 := checked (by decide +kernel)
private theorem s13397x1_2 : Sum (candidate 13397) 193 167 (-3690) := checked (by decide +kernel)
private theorem s13397x0_2 : Sum (candidate 13397) 1 359 (-2613) := join (a:=1) (n:=192) (m:=167) (z:=1077) (w:=(-3690)) s13397x0_1 s13397x1_2
private theorem p13397x0_1 : Sum (page 13397) 0 32 68723 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13397x1_2 : Sum (page 13397) 32 32 (-55492) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13397x2_3 : Sum (page 13397) 64 32 (-70744) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13397x1_3 : Sum (page 13397) 32 64 (-126236) := join (a:=32) (n:=32) (m:=32) (z:=(-55492)) (w:=(-70744)) p13397x1_2 p13397x2_3
private theorem p13397x0_3 : Sum (page 13397) 0 96 (-57513) := join (a:=0) (n:=32) (m:=64) (z:=68723) (w:=(-126236)) p13397x0_1 p13397x1_3
private theorem p13397x3_4 : Sum (page 13397) 96 32 50284 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13397x4_5 : Sum (page 13397) 128 32 7522 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13397x3_5 : Sum (page 13397) 96 64 57806 := join (a:=96) (n:=32) (m:=32) (z:=50284) (w:=7522) p13397x3_4 p13397x4_5
private theorem p13397x5_6 : Sum (page 13397) 160 32 2485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13397x6_7 : Sum (page 13397) 192 11 (-19550) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13397x5_7 : Sum (page 13397) 160 43 (-17065) := join (a:=160) (n:=32) (m:=11) (z:=2485) (w:=(-19550)) p13397x5_6 p13397x6_7
private theorem p13397x3_7 : Sum (page 13397) 96 107 40741 := join (a:=96) (n:=64) (m:=43) (z:=57806) (w:=(-17065)) p13397x3_5 p13397x5_7
private theorem p13397x0_7 : Sum (page 13397) 0 203 (-16772) := join (a:=0) (n:=96) (m:=107) (z:=(-57513)) (w:=40741) p13397x0_3 p13397x3_7
private theorem r13397 : Mixed 13397 13398 := rect_one (certify (K:=359) (blocks:=203) (s:=(-2613)) (t:=(-16772)) (by decide +kernel) s13397x0_2 p13397x0_7 (by decide +kernel))
private theorem g13397 : Mixed 13398 13399 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s13399x0_1 : Sum (candidate 13399) 1 192 1122 := checked (by decide +kernel)
private theorem s13399x1_2 : Sum (candidate 13399) 193 167 (-3664) := checked (by decide +kernel)
private theorem s13399x0_2 : Sum (candidate 13399) 1 359 (-2542) := join (a:=1) (n:=192) (m:=167) (z:=1122) (w:=(-3664)) s13399x0_1 s13399x1_2
private theorem p13399x0_1 : Sum (page 13399) 0 32 68706 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13399x1_2 : Sum (page 13399) 32 32 (-55394) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13399x2_3 : Sum (page 13399) 64 32 (-70736) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13399x1_3 : Sum (page 13399) 32 64 (-126130) := join (a:=32) (n:=32) (m:=32) (z:=(-55394)) (w:=(-70736)) p13399x1_2 p13399x2_3
private theorem p13399x0_3 : Sum (page 13399) 0 96 (-57424) := join (a:=0) (n:=32) (m:=64) (z:=68706) (w:=(-126130)) p13399x0_1 p13399x1_3
private theorem p13399x3_4 : Sum (page 13399) 96 32 50249 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13399x4_5 : Sum (page 13399) 128 32 7463 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13399x3_5 : Sum (page 13399) 96 64 57712 := join (a:=96) (n:=32) (m:=32) (z:=50249) (w:=7463) p13399x3_4 p13399x4_5
private theorem p13399x5_6 : Sum (page 13399) 160 32 2447 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13399x6_7 : Sum (page 13399) 192 11 (-19578) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13399x5_7 : Sum (page 13399) 160 43 (-17131) := join (a:=160) (n:=32) (m:=11) (z:=2447) (w:=(-19578)) p13399x5_6 p13399x6_7
private theorem p13399x3_7 : Sum (page 13399) 96 107 40581 := join (a:=96) (n:=64) (m:=43) (z:=57712) (w:=(-17131)) p13399x3_5 p13399x5_7
private theorem p13399x0_7 : Sum (page 13399) 0 203 (-16843) := join (a:=0) (n:=96) (m:=107) (z:=(-57424)) (w:=40581) p13399x0_3 p13399x3_7
private theorem r13399 : Mixed 13399 13400 := rect_one (certify (K:=359) (blocks:=203) (s:=(-2542)) (t:=(-16843)) (by decide +kernel) s13399x0_2 p13399x0_7 (by decide +kernel))
private theorem g13399 : Mixed 13400 13411 := from_sparse (skip_interval (n:=11) (w:=0x81620018080a04068081208) (by decide +kernel))
private theorem s13411x0_1 : Sum (candidate 13411) 1 192 1250 := checked (by decide +kernel)
private theorem s13411x1_2 : Sum (candidate 13411) 193 166 (-3657) := checked (by decide +kernel)
private theorem s13411x0_2 : Sum (candidate 13411) 1 358 (-2407) := join (a:=1) (n:=192) (m:=166) (z:=1250) (w:=(-3657)) s13411x0_1 s13411x1_2
private theorem p13411x0_1 : Sum (page 13411) 0 32 68690 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13411x1_2 : Sum (page 13411) 32 32 (-55438) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13411x2_3 : Sum (page 13411) 64 32 (-70693) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13411x1_3 : Sum (page 13411) 32 64 (-126131) := join (a:=32) (n:=32) (m:=32) (z:=(-55438)) (w:=(-70693)) p13411x1_2 p13411x2_3
private theorem p13411x0_3 : Sum (page 13411) 0 96 (-57441) := join (a:=0) (n:=32) (m:=64) (z:=68690) (w:=(-126131)) p13411x0_1 p13411x1_3
private theorem p13411x3_4 : Sum (page 13411) 96 32 50134 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13411x4_5 : Sum (page 13411) 128 32 7453 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13411x3_5 : Sum (page 13411) 96 64 57587 := join (a:=96) (n:=32) (m:=32) (z:=50134) (w:=7453) p13411x3_4 p13411x4_5
private theorem p13411x5_6 : Sum (page 13411) 160 32 2452 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13411x6_7 : Sum (page 13411) 192 11 (-19522) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13411x5_7 : Sum (page 13411) 160 43 (-17070) := join (a:=160) (n:=32) (m:=11) (z:=2452) (w:=(-19522)) p13411x5_6 p13411x6_7
private theorem p13411x3_7 : Sum (page 13411) 96 107 40517 := join (a:=96) (n:=64) (m:=43) (z:=57587) (w:=(-17070)) p13411x3_5 p13411x5_7
private theorem p13411x0_7 : Sum (page 13411) 0 203 (-16924) := join (a:=0) (n:=96) (m:=107) (z:=(-57441)) (w:=40517) p13411x0_3 p13411x3_7
private theorem r13411 : Mixed 13411 13412 := rect_one (certify (K:=358) (blocks:=203) (s:=(-2407)) (t:=(-16924)) (by decide +kernel) s13411x0_2 p13411x0_7 (by decide +kernel))
private theorem g13411 : Mixed 13412 13417 := from_sparse (skip_interval (n:=5) (w:=0x8028080604) (by decide +kernel))
private theorem s13417x0_1 : Sum (candidate 13417) 1 192 1141 := checked (by decide +kernel)
private theorem s13417x1_2 : Sum (candidate 13417) 193 166 (-3574) := checked (by decide +kernel)
private theorem s13417x0_2 : Sum (candidate 13417) 1 358 (-2433) := join (a:=1) (n:=192) (m:=166) (z:=1141) (w:=(-3574)) s13417x0_1 s13417x1_2
private theorem p13417x0_1 : Sum (page 13417) 0 32 68578 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13417x1_2 : Sum (page 13417) 32 32 (-55308) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13417x2_3 : Sum (page 13417) 64 32 (-70552) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13417x1_3 : Sum (page 13417) 32 64 (-125860) := join (a:=32) (n:=32) (m:=32) (z:=(-55308)) (w:=(-70552)) p13417x1_2 p13417x2_3
private theorem p13417x0_3 : Sum (page 13417) 0 96 (-57282) := join (a:=0) (n:=32) (m:=64) (z:=68578) (w:=(-125860)) p13417x0_1 p13417x1_3
private theorem p13417x3_4 : Sum (page 13417) 96 32 50179 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13417x4_5 : Sum (page 13417) 128 32 7403 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13417x3_5 : Sum (page 13417) 96 64 57582 := join (a:=96) (n:=32) (m:=32) (z:=50179) (w:=7403) p13417x3_4 p13417x4_5
private theorem p13417x5_6 : Sum (page 13417) 160 32 2319 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13417x6_7 : Sum (page 13417) 192 11 (-19517) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13417x5_7 : Sum (page 13417) 160 43 (-17198) := join (a:=160) (n:=32) (m:=11) (z:=2319) (w:=(-19517)) p13417x5_6 p13417x6_7
private theorem p13417x3_7 : Sum (page 13417) 96 107 40384 := join (a:=96) (n:=64) (m:=43) (z:=57582) (w:=(-17198)) p13417x3_5 p13417x5_7
private theorem p13417x0_7 : Sum (page 13417) 0 203 (-16898) := join (a:=0) (n:=96) (m:=107) (z:=(-57282)) (w:=40384) p13417x0_3 p13417x3_7
private theorem r13417 : Mixed 13417 13418 := rect_one (certify (K:=358) (blocks:=203) (s:=(-2433)) (t:=(-16898)) (by decide +kernel) s13417x0_2 p13417x0_7 (by decide +kernel))
private theorem g13417 : Mixed 13418 13421 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s13421x0_1 : Sum (candidate 13421) 1 192 1221 := checked (by decide +kernel)
private theorem s13421x1_2 : Sum (candidate 13421) 193 166 (-3688) := checked (by decide +kernel)
private theorem s13421x0_2 : Sum (candidate 13421) 1 358 (-2467) := join (a:=1) (n:=192) (m:=166) (z:=1221) (w:=(-3688)) s13421x0_1 s13421x1_2
private theorem p13421x0_1 : Sum (page 13421) 0 32 68597 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13421x1_2 : Sum (page 13421) 32 32 (-55286) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13421x2_3 : Sum (page 13421) 64 32 (-70693) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13421x1_3 : Sum (page 13421) 32 64 (-125979) := join (a:=32) (n:=32) (m:=32) (z:=(-55286)) (w:=(-70693)) p13421x1_2 p13421x2_3
private theorem p13421x0_3 : Sum (page 13421) 0 96 (-57382) := join (a:=0) (n:=32) (m:=64) (z:=68597) (w:=(-125979)) p13421x0_1 p13421x1_3
private theorem p13421x3_4 : Sum (page 13421) 96 32 50142 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13421x4_5 : Sum (page 13421) 128 32 7458 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13421x3_5 : Sum (page 13421) 96 64 57600 := join (a:=96) (n:=32) (m:=32) (z:=50142) (w:=7458) p13421x3_4 p13421x4_5
private theorem p13421x5_6 : Sum (page 13421) 160 32 2397 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13421x6_7 : Sum (page 13421) 192 11 (-19479) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13421x5_7 : Sum (page 13421) 160 43 (-17082) := join (a:=160) (n:=32) (m:=11) (z:=2397) (w:=(-19479)) p13421x5_6 p13421x6_7
private theorem p13421x3_7 : Sum (page 13421) 96 107 40518 := join (a:=96) (n:=64) (m:=43) (z:=57600) (w:=(-17082)) p13421x3_5 p13421x5_7
private theorem p13421x0_7 : Sum (page 13421) 0 203 (-16864) := join (a:=0) (n:=96) (m:=107) (z:=(-57382)) (w:=40518) p13421x0_3 p13421x3_7
private theorem r13421 : Mixed 13421 13422 := rect_one (certify (K:=358) (blocks:=203) (s:=(-2467)) (t:=(-16864)) (by decide +kernel) s13421x0_2 p13421x0_7 (by decide +kernel))
private theorem g13421 : Mixed 13422 13441 := from_sparse (skip_interval (n:=19) (w:=0x1a4b202048100a02038200602068103a02018403e02) (by decide +kernel))
private theorem s13441x0_1 : Sum (candidate 13441) 1 192 1145 := checked (by decide +kernel)
private theorem s13441x1_2 : Sum (candidate 13441) 193 165 (-3498) := checked (by decide +kernel)
private theorem s13441x0_2 : Sum (candidate 13441) 1 357 (-2353) := join (a:=1) (n:=192) (m:=165) (z:=1145) (w:=(-3498)) s13441x0_1 s13441x1_2
private theorem p13441x0_1 : Sum (page 13441) 0 32 68551 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13441x1_2 : Sum (page 13441) 32 32 (-55250) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13441x2_3 : Sum (page 13441) 64 32 (-70552) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13441x1_3 : Sum (page 13441) 32 64 (-125802) := join (a:=32) (n:=32) (m:=32) (z:=(-55250)) (w:=(-70552)) p13441x1_2 p13441x2_3
private theorem p13441x0_3 : Sum (page 13441) 0 96 (-57251) := join (a:=0) (n:=32) (m:=64) (z:=68551) (w:=(-125802)) p13441x0_1 p13441x1_3
private theorem p13441x3_4 : Sum (page 13441) 96 32 49986 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13441x4_5 : Sum (page 13441) 128 32 7416 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13441x3_5 : Sum (page 13441) 96 64 57402 := join (a:=96) (n:=32) (m:=32) (z:=49986) (w:=7416) p13441x3_4 p13441x4_5
private theorem p13441x5_6 : Sum (page 13441) 160 32 2431 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13441x6_7 : Sum (page 13441) 192 11 (-19506) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13441x5_7 : Sum (page 13441) 160 43 (-17075) := join (a:=160) (n:=32) (m:=11) (z:=2431) (w:=(-19506)) p13441x5_6 p13441x6_7
private theorem p13441x3_7 : Sum (page 13441) 96 107 40327 := join (a:=96) (n:=64) (m:=43) (z:=57402) (w:=(-17075)) p13441x3_5 p13441x5_7
private theorem p13441x0_7 : Sum (page 13441) 0 203 (-16924) := join (a:=0) (n:=96) (m:=107) (z:=(-57251)) (w:=40327) p13441x0_3 p13441x3_7
private theorem r13441 : Mixed 13441 13442 := rect_one (certify (K:=357) (blocks:=203) (s:=(-2353)) (t:=(-16924)) (by decide +kernel) s13441x0_2 p13441x0_7 (by decide +kernel))
private theorem g13441 : Mixed 13442 13451 := from_sparse (skip_interval (n:=9) (w:=0x2018200e02028100602) (by decide +kernel))
private theorem s13451x0_1 : Sum (candidate 13451) 1 192 1142 := checked (by decide +kernel)
private theorem s13451x1_2 : Sum (candidate 13451) 193 165 (-3510) := checked (by decide +kernel)
private theorem s13451x0_2 : Sum (candidate 13451) 1 357 (-2368) := join (a:=1) (n:=192) (m:=165) (z:=1142) (w:=(-3510)) s13451x0_1 s13451x1_2
private theorem p13451x0_1 : Sum (page 13451) 0 32 68442 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13451x1_2 : Sum (page 13451) 32 32 (-55127) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13451x2_3 : Sum (page 13451) 64 32 (-70513) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13451x1_3 : Sum (page 13451) 32 64 (-125640) := join (a:=32) (n:=32) (m:=32) (z:=(-55127)) (w:=(-70513)) p13451x1_2 p13451x2_3
private theorem p13451x0_3 : Sum (page 13451) 0 96 (-57198) := join (a:=0) (n:=32) (m:=64) (z:=68442) (w:=(-125640)) p13451x0_1 p13451x1_3
private theorem p13451x3_4 : Sum (page 13451) 96 32 49998 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13451x4_5 : Sum (page 13451) 128 32 7432 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13451x3_5 : Sum (page 13451) 96 64 57430 := join (a:=96) (n:=32) (m:=32) (z:=49998) (w:=7432) p13451x3_4 p13451x4_5
private theorem p13451x5_6 : Sum (page 13451) 160 32 2321 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13451x6_7 : Sum (page 13451) 192 11 (-19462) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13451x5_7 : Sum (page 13451) 160 43 (-17141) := join (a:=160) (n:=32) (m:=11) (z:=2321) (w:=(-19462)) p13451x5_6 p13451x6_7
private theorem p13451x3_7 : Sum (page 13451) 96 107 40289 := join (a:=96) (n:=64) (m:=43) (z:=57430) (w:=(-17141)) p13451x3_5 p13451x5_7
private theorem p13451x0_7 : Sum (page 13451) 0 203 (-16909) := join (a:=0) (n:=96) (m:=107) (z:=(-57198)) (w:=40289) p13451x0_3 p13451x3_7
private theorem r13451 : Mixed 13451 13452 := rect_one (certify (K:=357) (blocks:=203) (s:=(-2368)) (t:=(-16909)) (by decide +kernel) s13451x0_2 p13451x0_7 (by decide +kernel))
private theorem g13451 : Mixed 13452 13457 := from_sparse (skip_interval (n:=5) (w:=0x10048081604) (by decide +kernel))
private theorem s13457x0_1 : Sum (candidate 13457) 1 192 1125 := checked (by decide +kernel)
private theorem s13457x1_2 : Sum (candidate 13457) 193 165 (-3664) := checked (by decide +kernel)
private theorem s13457x0_2 : Sum (candidate 13457) 1 357 (-2539) := join (a:=1) (n:=192) (m:=165) (z:=1125) (w:=(-3664)) s13457x0_1 s13457x1_2
private theorem p13457x0_1 : Sum (page 13457) 0 32 68457 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13457x1_2 : Sum (page 13457) 32 32 (-55246) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13457x2_3 : Sum (page 13457) 64 32 (-70394) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13457x1_3 : Sum (page 13457) 32 64 (-125640) := join (a:=32) (n:=32) (m:=32) (z:=(-55246)) (w:=(-70394)) p13457x1_2 p13457x2_3
private theorem p13457x0_3 : Sum (page 13457) 0 96 (-57183) := join (a:=0) (n:=32) (m:=64) (z:=68457) (w:=(-125640)) p13457x0_1 p13457x1_3
private theorem p13457x3_4 : Sum (page 13457) 96 32 49970 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13457x4_5 : Sum (page 13457) 128 32 7479 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13457x3_5 : Sum (page 13457) 96 64 57449 := join (a:=96) (n:=32) (m:=32) (z:=49970) (w:=7479) p13457x3_4 p13457x4_5
private theorem p13457x5_6 : Sum (page 13457) 160 32 2445 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13457x6_7 : Sum (page 13457) 192 11 (-19449) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13457x5_7 : Sum (page 13457) 160 43 (-17004) := join (a:=160) (n:=32) (m:=11) (z:=2445) (w:=(-19449)) p13457x5_6 p13457x6_7
private theorem p13457x3_7 : Sum (page 13457) 96 107 40445 := join (a:=96) (n:=64) (m:=43) (z:=57449) (w:=(-17004)) p13457x3_5 p13457x5_7
private theorem p13457x0_7 : Sum (page 13457) 0 203 (-16738) := join (a:=0) (n:=96) (m:=107) (z:=(-57183)) (w:=40445) p13457x0_3 p13457x3_7
private theorem r13457 : Mixed 13457 13458 := rect_one (certify (K:=357) (blocks:=203) (s:=(-2539)) (t:=(-16738)) (by decide +kernel) s13457x0_2 p13457x0_7 (by decide +kernel))
private theorem g13457 : Mixed 13458 13463 := from_sparse (skip_interval (n:=5) (w:=0x2018105602) (by decide +kernel))
private theorem s13463x0_1 : Sum (candidate 13463) 1 192 1312 := checked (by decide +kernel)
private theorem s13463x1_2 : Sum (candidate 13463) 193 167 (-3879) := checked (by decide +kernel)
private theorem s13463x0_2 : Sum (candidate 13463) 1 359 (-2567) := join (a:=1) (n:=192) (m:=167) (z:=1312) (w:=(-3879)) s13463x0_1 s13463x1_2
private theorem p13463x0_1 : Sum (page 13463) 0 32 68416 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13463x1_2 : Sum (page 13463) 32 32 (-55161) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13463x2_3 : Sum (page 13463) 64 32 (-70426) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13463x1_3 : Sum (page 13463) 32 64 (-125587) := join (a:=32) (n:=32) (m:=32) (z:=(-55161)) (w:=(-70426)) p13463x1_2 p13463x2_3
private theorem p13463x0_3 : Sum (page 13463) 0 96 (-57171) := join (a:=0) (n:=32) (m:=64) (z:=68416) (w:=(-125587)) p13463x0_1 p13463x1_3
private theorem p13463x3_4 : Sum (page 13463) 96 32 49947 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13463x4_5 : Sum (page 13463) 128 32 7455 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13463x3_5 : Sum (page 13463) 96 64 57402 := join (a:=96) (n:=32) (m:=32) (z:=49947) (w:=7455) p13463x3_4 p13463x4_5
private theorem p13463x5_6 : Sum (page 13463) 160 32 2482 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13463x6_7 : Sum (page 13463) 192 10 (-3376) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13463x5_7 : Sum (page 13463) 160 42 (-894) := join (a:=160) (n:=32) (m:=10) (z:=2482) (w:=(-3376)) p13463x5_6 p13463x6_7
private theorem p13463x3_7 : Sum (page 13463) 96 106 56508 := join (a:=96) (n:=64) (m:=42) (z:=57402) (w:=(-894)) p13463x3_5 p13463x5_7
private theorem p13463x0_7 : Sum (page 13463) 0 202 (-663) := join (a:=0) (n:=96) (m:=106) (z:=(-57171)) (w:=56508) p13463x0_3 p13463x3_7
private theorem r13463 : Mixed 13463 13464 := rect_one (certify (K:=359) (blocks:=202) (s:=(-2567)) (t:=(-663)) (by decide +kernel) s13463x0_2 p13463x0_7 (by decide +kernel))
private theorem g13463 : Mixed 13464 13469 := from_sparse (skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel))
private theorem s13469x0_1 : Sum (candidate 13469) 1 192 1092 := checked (by decide +kernel)
private theorem s13469x1_2 : Sum (candidate 13469) 193 166 (-3573) := checked (by decide +kernel)
private theorem s13469x0_2 : Sum (candidate 13469) 1 358 (-2481) := join (a:=1) (n:=192) (m:=166) (z:=1092) (w:=(-3573)) s13469x0_1 s13469x1_2
private theorem p13469x0_1 : Sum (page 13469) 0 32 68421 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13469x1_2 : Sum (page 13469) 32 32 (-55028) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13469x2_3 : Sum (page 13469) 64 32 (-70459) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13469x1_3 : Sum (page 13469) 32 64 (-125487) := join (a:=32) (n:=32) (m:=32) (z:=(-55028)) (w:=(-70459)) p13469x1_2 p13469x2_3
private theorem p13469x0_3 : Sum (page 13469) 0 96 (-57066) := join (a:=0) (n:=32) (m:=64) (z:=68421) (w:=(-125487)) p13469x0_1 p13469x1_3
private theorem p13469x3_4 : Sum (page 13469) 96 32 49946 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13469x4_5 : Sum (page 13469) 128 32 7342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13469x3_5 : Sum (page 13469) 96 64 57288 := join (a:=96) (n:=32) (m:=32) (z:=49946) (w:=7342) p13469x3_4 p13469x4_5
private theorem p13469x5_6 : Sum (page 13469) 160 32 2418 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13469x6_7 : Sum (page 13469) 192 10 (-3380) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13469x5_7 : Sum (page 13469) 160 42 (-962) := join (a:=160) (n:=32) (m:=10) (z:=2418) (w:=(-3380)) p13469x5_6 p13469x6_7
private theorem p13469x3_7 : Sum (page 13469) 96 106 56326 := join (a:=96) (n:=64) (m:=42) (z:=57288) (w:=(-962)) p13469x3_5 p13469x5_7
private theorem p13469x0_7 : Sum (page 13469) 0 202 (-740) := join (a:=0) (n:=96) (m:=106) (z:=(-57066)) (w:=56326) p13469x0_3 p13469x3_7
private theorem r13469 : Mixed 13469 13470 := rect_one (certify (K:=358) (blocks:=202) (s:=(-2481)) (t:=(-740)) (by decide +kernel) s13469x0_2 p13469x0_7 (by decide +kernel))
private theorem g13469 : Mixed 13470 13477 := from_sparse (skip_interval (n:=7) (w:=0x1032020d8802602) (by decide +kernel))
private theorem s13477x0_1 : Sum (candidate 13477) 1 192 1267 := checked (by decide +kernel)
private theorem s13477x1_2 : Sum (candidate 13477) 193 166 (-3615) := checked (by decide +kernel)
private theorem s13477x0_2 : Sum (candidate 13477) 1 358 (-2348) := join (a:=1) (n:=192) (m:=166) (z:=1267) (w:=(-3615)) s13477x0_1 s13477x1_2
private theorem p13477x0_1 : Sum (page 13477) 0 32 68285 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13477x1_2 : Sum (page 13477) 32 32 (-55124) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13477x2_3 : Sum (page 13477) 64 32 (-70272) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13477x1_3 : Sum (page 13477) 32 64 (-125396) := join (a:=32) (n:=32) (m:=32) (z:=(-55124)) (w:=(-70272)) p13477x1_2 p13477x2_3
private theorem p13477x0_3 : Sum (page 13477) 0 96 (-57111) := join (a:=0) (n:=32) (m:=64) (z:=68285) (w:=(-125396)) p13477x0_1 p13477x1_3
private theorem p13477x3_4 : Sum (page 13477) 96 32 49876 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13477x4_5 : Sum (page 13477) 128 32 7373 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13477x3_5 : Sum (page 13477) 96 64 57249 := join (a:=96) (n:=32) (m:=32) (z:=49876) (w:=7373) p13477x3_4 p13477x4_5
private theorem p13477x5_6 : Sum (page 13477) 160 32 2347 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13477x6_7 : Sum (page 13477) 192 10 (-3358) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13477x5_7 : Sum (page 13477) 160 42 (-1011) := join (a:=160) (n:=32) (m:=10) (z:=2347) (w:=(-3358)) p13477x5_6 p13477x6_7
private theorem p13477x3_7 : Sum (page 13477) 96 106 56238 := join (a:=96) (n:=64) (m:=42) (z:=57249) (w:=(-1011)) p13477x3_5 p13477x5_7
private theorem p13477x0_7 : Sum (page 13477) 0 202 (-873) := join (a:=0) (n:=96) (m:=106) (z:=(-57111)) (w:=56238) p13477x0_3 p13477x3_7
private theorem r13477 : Mixed 13477 13478 := rect_one (certify (K:=358) (blocks:=202) (s:=(-2348)) (t:=(-873)) (by decide +kernel) s13477x0_2 p13477x0_7 (by decide +kernel))
private theorem g13477 : Mixed 13478 13487 := from_sparse (skip_interval (n:=9) (w:=0x201810c202068200602) (by decide +kernel))
private theorem s13487x0_1 : Sum (candidate 13487) 1 192 1120 := checked (by decide +kernel)
private theorem s13487x1_2 : Sum (candidate 13487) 193 166 (-3742) := checked (by decide +kernel)
private theorem s13487x0_2 : Sum (candidate 13487) 1 358 (-2622) := join (a:=1) (n:=192) (m:=166) (z:=1120) (w:=(-3742)) s13487x0_1 s13487x1_2
private theorem p13487x0_1 : Sum (page 13487) 0 32 68288 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13487x1_2 : Sum (page 13487) 32 32 (-55058) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13487x2_3 : Sum (page 13487) 64 32 (-70324) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13487x1_3 : Sum (page 13487) 32 64 (-125382) := join (a:=32) (n:=32) (m:=32) (z:=(-55058)) (w:=(-70324)) p13487x1_2 p13487x2_3
private theorem p13487x0_3 : Sum (page 13487) 0 96 (-57094) := join (a:=0) (n:=32) (m:=64) (z:=68288) (w:=(-125382)) p13487x0_1 p13487x1_3
private theorem p13487x3_4 : Sum (page 13487) 96 32 49916 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13487x4_5 : Sum (page 13487) 128 32 7449 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13487x3_5 : Sum (page 13487) 96 64 57365 := join (a:=96) (n:=32) (m:=32) (z:=49916) (w:=7449) p13487x3_4 p13487x4_5
private theorem p13487x5_6 : Sum (page 13487) 160 32 2459 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13487x6_7 : Sum (page 13487) 192 10 (-3329) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13487x5_7 : Sum (page 13487) 160 42 (-870) := join (a:=160) (n:=32) (m:=10) (z:=2459) (w:=(-3329)) p13487x5_6 p13487x6_7
private theorem p13487x3_7 : Sum (page 13487) 96 106 56495 := join (a:=96) (n:=64) (m:=42) (z:=57365) (w:=(-870)) p13487x3_5 p13487x5_7
private theorem p13487x0_7 : Sum (page 13487) 0 202 (-599) := join (a:=0) (n:=96) (m:=106) (z:=(-57094)) (w:=56495) p13487x0_3 p13487x3_7
private theorem r13487 : Mixed 13487 13488 := rect_one (certify (K:=358) (blocks:=202) (s:=(-2622)) (t:=(-599)) (by decide +kernel) s13487x0_2 p13487x0_7 (by decide +kernel))
private theorem g13487 : Mixed 13488 13499 := from_sparse (skip_interval (n:=11) (w:=0x8060802808ce04048080e10) (by decide +kernel))
private theorem s13499x0_1 : Sum (candidate 13499) 1 192 1399 := checked (by decide +kernel)
private theorem s13499x1_2 : Sum (candidate 13499) 193 166 (-3777) := checked (by decide +kernel)
private theorem s13499x0_2 : Sum (candidate 13499) 1 358 (-2378) := join (a:=1) (n:=192) (m:=166) (z:=1399) (w:=(-3777)) s13499x0_1 s13499x1_2
private theorem p13499x0_1 : Sum (page 13499) 0 32 68224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13499x1_2 : Sum (page 13499) 32 32 (-54985) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13499x2_3 : Sum (page 13499) 64 32 (-70251) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13499x1_3 : Sum (page 13499) 32 64 (-125236) := join (a:=32) (n:=32) (m:=32) (z:=(-54985)) (w:=(-70251)) p13499x1_2 p13499x2_3
private theorem p13499x0_3 : Sum (page 13499) 0 96 (-57012) := join (a:=0) (n:=32) (m:=64) (z:=68224) (w:=(-125236)) p13499x0_1 p13499x1_3
private theorem p13499x3_4 : Sum (page 13499) 96 32 49773 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13499x4_5 : Sum (page 13499) 128 32 7339 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13499x3_5 : Sum (page 13499) 96 64 57112 := join (a:=96) (n:=32) (m:=32) (z:=49773) (w:=7339) p13499x3_4 p13499x4_5
private theorem p13499x5_6 : Sum (page 13499) 160 32 2417 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13499x6_7 : Sum (page 13499) 192 10 (-3360) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13499x5_7 : Sum (page 13499) 160 42 (-943) := join (a:=160) (n:=32) (m:=10) (z:=2417) (w:=(-3360)) p13499x5_6 p13499x6_7
private theorem p13499x3_7 : Sum (page 13499) 96 106 56169 := join (a:=96) (n:=64) (m:=42) (z:=57112) (w:=(-943)) p13499x3_5 p13499x5_7
private theorem p13499x0_7 : Sum (page 13499) 0 202 (-843) := join (a:=0) (n:=96) (m:=106) (z:=(-57012)) (w:=56169) p13499x0_3 p13499x3_7
private theorem r13499 : Mixed 13499 13500 := rect_one (certify (K:=358) (blocks:=202) (s:=(-2378)) (t:=(-843)) (by decide +kernel) s13499x0_2 p13499x0_7 (by decide +kernel))
private theorem g13499 : Mixed 13500 13513 := from_sparse (skip_interval (n:=13) (w:=0x81d8081204068080a40018082e04) (by decide +kernel))
private theorem s13513x0_1 : Sum (candidate 13513) 1 192 1216 := checked (by decide +kernel)
private theorem s13513x1_2 : Sum (candidate 13513) 193 165 (-3682) := checked (by decide +kernel)
private theorem s13513x0_2 : Sum (candidate 13513) 1 357 (-2466) := join (a:=1) (n:=192) (m:=165) (z:=1216) (w:=(-3682)) s13513x0_1 s13513x1_2
private theorem p13513x0_1 : Sum (page 13513) 0 32 68128 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13513x1_2 : Sum (page 13513) 32 32 (-54915) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13513x2_3 : Sum (page 13513) 64 32 (-70179) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13513x1_3 : Sum (page 13513) 32 64 (-125094) := join (a:=32) (n:=32) (m:=32) (z:=(-54915)) (w:=(-70179)) p13513x1_2 p13513x2_3
private theorem p13513x0_3 : Sum (page 13513) 0 96 (-56966) := join (a:=0) (n:=32) (m:=64) (z:=68128) (w:=(-125094)) p13513x0_1 p13513x1_3
private theorem p13513x3_4 : Sum (page 13513) 96 32 49719 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13513x4_5 : Sum (page 13513) 128 32 7474 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13513x3_5 : Sum (page 13513) 96 64 57193 := join (a:=96) (n:=32) (m:=32) (z:=49719) (w:=7474) p13513x3_4 p13513x4_5
private theorem p13513x5_6 : Sum (page 13513) 160 32 2374 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13513x6_7 : Sum (page 13513) 192 10 (-3347) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13513x5_7 : Sum (page 13513) 160 42 (-973) := join (a:=160) (n:=32) (m:=10) (z:=2374) (w:=(-3347)) p13513x5_6 p13513x6_7
private theorem p13513x3_7 : Sum (page 13513) 96 106 56220 := join (a:=96) (n:=64) (m:=42) (z:=57193) (w:=(-973)) p13513x3_5 p13513x5_7
private theorem p13513x0_7 : Sum (page 13513) 0 202 (-746) := join (a:=0) (n:=96) (m:=106) (z:=(-56966)) (w:=56220) p13513x0_3 p13513x3_7
private theorem r13513 : Mixed 13513 13514 := rect_one (certify (K:=357) (blocks:=202) (s:=(-2466)) (t:=(-746)) (by decide +kernel) s13513x0_2 p13513x0_7 (by decide +kernel))
private theorem g13513 : Mixed 13514 13523 := from_sparse (skip_interval (n:=9) (w:=0x2018401602038100602) (by decide +kernel))
private theorem s13523x0_1 : Sum (candidate 13523) 1 192 1139 := checked (by decide +kernel)
private theorem s13523x1_2 : Sum (candidate 13523) 193 165 (-3591) := checked (by decide +kernel)
private theorem s13523x0_2 : Sum (candidate 13523) 1 357 (-2452) := join (a:=1) (n:=192) (m:=165) (z:=1139) (w:=(-3591)) s13523x0_1 s13523x1_2
private theorem p13523x0_1 : Sum (page 13523) 0 32 68075 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13523x1_2 : Sum (page 13523) 32 32 (-54878) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13523x2_3 : Sum (page 13523) 64 32 (-70143) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13523x1_3 : Sum (page 13523) 32 64 (-125021) := join (a:=32) (n:=32) (m:=32) (z:=(-54878)) (w:=(-70143)) p13523x1_2 p13523x2_3
private theorem p13523x0_3 : Sum (page 13523) 0 96 (-56946) := join (a:=0) (n:=32) (m:=64) (z:=68075) (w:=(-125021)) p13523x0_1 p13523x1_3
private theorem p13523x3_4 : Sum (page 13523) 96 32 49748 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13523x4_5 : Sum (page 13523) 128 32 7286 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13523x3_5 : Sum (page 13523) 96 64 57034 := join (a:=96) (n:=32) (m:=32) (z:=49748) (w:=7286) p13523x3_4 p13523x4_5
private theorem p13523x5_6 : Sum (page 13523) 160 32 2476 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13523x6_7 : Sum (page 13523) 192 10 (-3324) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13523x5_7 : Sum (page 13523) 160 42 (-848) := join (a:=160) (n:=32) (m:=10) (z:=2476) (w:=(-3324)) p13523x5_6 p13523x6_7
private theorem p13523x3_7 : Sum (page 13523) 96 106 56186 := join (a:=96) (n:=64) (m:=42) (z:=57034) (w:=(-848)) p13523x3_5 p13523x5_7
private theorem p13523x0_7 : Sum (page 13523) 0 202 (-760) := join (a:=0) (n:=96) (m:=106) (z:=(-56946)) (w:=56186) p13523x0_3 p13523x3_7
private theorem r13523 : Mixed 13523 13524 := rect_one (certify (K:=357) (blocks:=202) (s:=(-2452)) (t:=(-760)) (by decide +kernel) s13523x0_2 p13523x0_7 (by decide +kernel))
private theorem g13523 : Mixed 13524 13537 := from_sparse (skip_interval (n:=13) (w:=0x2002808060403808a608288083204) (by decide +kernel))
private theorem s13537x0_1 : Sum (candidate 13537) 1 192 1187 := checked (by decide +kernel)
private theorem s13537x1_2 : Sum (candidate 13537) 193 165 (-3663) := checked (by decide +kernel)
private theorem s13537x0_2 : Sum (candidate 13537) 1 357 (-2476) := join (a:=1) (n:=192) (m:=165) (z:=1187) (w:=(-3663)) s13537x0_1 s13537x1_2
private theorem p13537x0_1 : Sum (page 13537) 0 32 68084 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13537x1_2 : Sum (page 13537) 32 32 (-54888) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13537x2_3 : Sum (page 13537) 64 32 (-70044) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13537x1_3 : Sum (page 13537) 32 64 (-124932) := join (a:=32) (n:=32) (m:=32) (z:=(-54888)) (w:=(-70044)) p13537x1_2 p13537x2_3
private theorem p13537x0_3 : Sum (page 13537) 0 96 (-56848) := join (a:=0) (n:=32) (m:=64) (z:=68084) (w:=(-124932)) p13537x0_1 p13537x1_3
private theorem p13537x3_4 : Sum (page 13537) 96 32 49637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13537x4_5 : Sum (page 13537) 128 32 7448 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13537x3_5 : Sum (page 13537) 96 64 57085 := join (a:=96) (n:=32) (m:=32) (z:=49637) (w:=7448) p13537x3_4 p13537x4_5
private theorem p13537x5_6 : Sum (page 13537) 160 32 2380 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13537x6_7 : Sum (page 13537) 192 10 (-3353) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13537x5_7 : Sum (page 13537) 160 42 (-973) := join (a:=160) (n:=32) (m:=10) (z:=2380) (w:=(-3353)) p13537x5_6 p13537x6_7
private theorem p13537x3_7 : Sum (page 13537) 96 106 56112 := join (a:=96) (n:=64) (m:=42) (z:=57085) (w:=(-973)) p13537x3_5 p13537x5_7
private theorem p13537x0_7 : Sum (page 13537) 0 202 (-736) := join (a:=0) (n:=96) (m:=106) (z:=(-56848)) (w:=56112) p13537x0_3 p13537x3_7
private theorem r13537 : Mixed 13537 13538 := rect_one (certify (K:=357) (blocks:=202) (s:=(-2476)) (t:=(-736)) (by decide +kernel) s13537x0_2 p13537x0_7 (by decide +kernel))
private theorem g13537 : Mixed 13538 13553 := from_sparse (skip_interval (n:=15) (w:=0x400602088102602048203a02058100602) (by decide +kernel))
private theorem s13553x0_1 : Sum (candidate 13553) 1 192 1316 := checked (by decide +kernel)
private theorem s13553x1_2 : Sum (candidate 13553) 193 164 (-3604) := checked (by decide +kernel)
private theorem s13553x0_2 : Sum (candidate 13553) 1 356 (-2288) := join (a:=1) (n:=192) (m:=164) (z:=1316) (w:=(-3604)) s13553x0_1 s13553x1_2
private theorem p13553x0_1 : Sum (page 13553) 0 32 67943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13553x1_2 : Sum (page 13553) 32 32 (-54733) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13553x2_3 : Sum (page 13553) 64 32 (-69970) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13553x1_3 : Sum (page 13553) 32 64 (-124703) := join (a:=32) (n:=32) (m:=32) (z:=(-54733)) (w:=(-69970)) p13553x1_2 p13553x2_3
private theorem p13553x0_3 : Sum (page 13553) 0 96 (-56760) := join (a:=0) (n:=32) (m:=64) (z:=67943) (w:=(-124703)) p13553x0_1 p13553x1_3
private theorem p13553x3_4 : Sum (page 13553) 96 32 49499 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13553x4_5 : Sum (page 13553) 128 32 7298 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13553x3_5 : Sum (page 13553) 96 64 56797 := join (a:=96) (n:=32) (m:=32) (z:=49499) (w:=7298) p13553x3_4 p13553x4_5
private theorem p13553x5_6 : Sum (page 13553) 160 32 2413 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13553x6_7 : Sum (page 13553) 192 10 (-3365) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13553x5_7 : Sum (page 13553) 160 42 (-952) := join (a:=160) (n:=32) (m:=10) (z:=2413) (w:=(-3365)) p13553x5_6 p13553x6_7
private theorem p13553x3_7 : Sum (page 13553) 96 106 55845 := join (a:=96) (n:=64) (m:=42) (z:=56797) (w:=(-952)) p13553x3_5 p13553x5_7
private theorem p13553x0_7 : Sum (page 13553) 0 202 (-915) := join (a:=0) (n:=96) (m:=106) (z:=(-56760)) (w:=55845) p13553x0_3 p13553x3_7
private theorem r13553 : Mixed 13553 13554 := rect_one (certify (K:=356) (blocks:=202) (s:=(-2288)) (t:=(-915)) (by decide +kernel) s13553x0_2 p13553x0_7 (by decide +kernel))
private theorem g13553 : Mixed 13554 13567 := from_sparse (skip_interval (n:=13) (w:=0x2028101202238200e02018100a02) (by decide +kernel))
private theorem s13567x0_1 : Sum (candidate 13567) 1 192 1044 := checked (by decide +kernel)
private theorem s13567x1_2 : Sum (candidate 13567) 193 164 (-3632) := checked (by decide +kernel)
private theorem s13567x0_2 : Sum (candidate 13567) 1 356 (-2588) := join (a:=1) (n:=192) (m:=164) (z:=1044) (w:=(-3632)) s13567x0_1 s13567x1_2
private theorem p13567x0_1 : Sum (page 13567) 0 32 67861 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13567x1_2 : Sum (page 13567) 32 32 (-54657) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13567x2_3 : Sum (page 13567) 64 32 (-69903) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13567x1_3 : Sum (page 13567) 32 64 (-124560) := join (a:=32) (n:=32) (m:=32) (z:=(-54657)) (w:=(-69903)) p13567x1_2 p13567x2_3
private theorem p13567x0_3 : Sum (page 13567) 0 96 (-56699) := join (a:=0) (n:=32) (m:=64) (z:=67861) (w:=(-124560)) p13567x0_1 p13567x1_3
private theorem p13567x3_4 : Sum (page 13567) 96 32 49588 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13567x4_5 : Sum (page 13567) 128 32 7431 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13567x3_5 : Sum (page 13567) 96 64 57019 := join (a:=96) (n:=32) (m:=32) (z:=49588) (w:=7431) p13567x3_4 p13567x4_5
private theorem p13567x5_6 : Sum (page 13567) 160 32 2373 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13567x6_7 : Sum (page 13567) 192 10 (-3308) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13567x5_7 : Sum (page 13567) 160 42 (-935) := join (a:=160) (n:=32) (m:=10) (z:=2373) (w:=(-3308)) p13567x5_6 p13567x6_7
private theorem p13567x3_7 : Sum (page 13567) 96 106 56084 := join (a:=96) (n:=64) (m:=42) (z:=57019) (w:=(-935)) p13567x3_5 p13567x5_7
private theorem p13567x0_7 : Sum (page 13567) 0 202 (-615) := join (a:=0) (n:=96) (m:=106) (z:=(-56699)) (w:=56084) p13567x0_3 p13567x3_7
private theorem r13567 : Mixed 13567 13568 := rect_one (certify (K:=356) (blocks:=202) (s:=(-2588)) (t:=(-615)) (by decide +kernel) s13567x0_2 p13567x0_7 (by decide +kernel))
private theorem g13567 : Mixed 13568 13577 := from_sparse (skip_interval (n:=9) (w:=0x8018086204148080635) (by decide +kernel))
private theorem s13577x0_1 : Sum (candidate 13577) 1 192 1146 := checked (by decide +kernel)
private theorem s13577x1_2 : Sum (candidate 13577) 193 164 (-3446) := checked (by decide +kernel)
private theorem s13577x0_2 : Sum (candidate 13577) 1 356 (-2300) := join (a:=1) (n:=192) (m:=164) (z:=1146) (w:=(-3446)) s13577x0_1 s13577x1_2
private theorem p13577x0_1 : Sum (page 13577) 0 32 67805 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13577x1_2 : Sum (page 13577) 32 32 (-54646) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13577x2_3 : Sum (page 13577) 64 32 (-69812) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13577x1_3 : Sum (page 13577) 32 64 (-124458) := join (a:=32) (n:=32) (m:=32) (z:=(-54646)) (w:=(-69812)) p13577x1_2 p13577x2_3
private theorem p13577x0_3 : Sum (page 13577) 0 96 (-56653) := join (a:=0) (n:=32) (m:=64) (z:=67805) (w:=(-124458)) p13577x0_1 p13577x1_3
private theorem p13577x3_4 : Sum (page 13577) 96 32 49452 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13577x4_5 : Sum (page 13577) 128 32 7290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13577x3_5 : Sum (page 13577) 96 64 56742 := join (a:=96) (n:=32) (m:=32) (z:=49452) (w:=7290) p13577x3_4 p13577x4_5
private theorem p13577x5_6 : Sum (page 13577) 160 32 2381 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13577x6_7 : Sum (page 13577) 192 10 (-3373) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13577x5_7 : Sum (page 13577) 160 42 (-992) := join (a:=160) (n:=32) (m:=10) (z:=2381) (w:=(-3373)) p13577x5_6 p13577x6_7
private theorem p13577x3_7 : Sum (page 13577) 96 106 55750 := join (a:=96) (n:=64) (m:=42) (z:=56742) (w:=(-992)) p13577x3_5 p13577x5_7
private theorem p13577x0_7 : Sum (page 13577) 0 202 (-903) := join (a:=0) (n:=96) (m:=106) (z:=(-56653)) (w:=55750) p13577x0_3 p13577x3_7
private theorem r13577 : Mixed 13577 13578 := rect_one (certify (K:=356) (blocks:=202) (s:=(-2300)) (t:=(-903)) (by decide +kernel) s13577x0_2 p13577x0_7 (by decide +kernel))
private theorem g13577 : Mixed 13578 13591 := from_sparse (skip_interval (n:=13) (w:=0x2358100602028405e020d8104a02) (by decide +kernel))
private theorem s13591x0_1 : Sum (candidate 13591) 1 192 1109 := checked (by decide +kernel)
private theorem s13591x1_2 : Sum (candidate 13591) 193 163 (-3560) := checked (by decide +kernel)
private theorem s13591x0_2 : Sum (candidate 13591) 1 355 (-2451) := join (a:=1) (n:=192) (m:=163) (z:=1109) (w:=(-3560)) s13591x0_1 s13591x1_2
private theorem p13591x0_1 : Sum (page 13591) 0 32 67838 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13591x1_2 : Sum (page 13591) 32 32 (-54667) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13591x2_3 : Sum (page 13591) 64 32 (-69762) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13591x1_3 : Sum (page 13591) 32 64 (-124429) := join (a:=32) (n:=32) (m:=32) (z:=(-54667)) (w:=(-69762)) p13591x1_2 p13591x2_3
private theorem p13591x0_3 : Sum (page 13591) 0 96 (-56591) := join (a:=0) (n:=32) (m:=64) (z:=67838) (w:=(-124429)) p13591x0_1 p13591x1_3
private theorem p13591x3_4 : Sum (page 13591) 96 32 49421 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13591x4_5 : Sum (page 13591) 128 32 7374 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13591x3_5 : Sum (page 13591) 96 64 56795 := join (a:=96) (n:=32) (m:=32) (z:=49421) (w:=7374) p13591x3_4 p13591x4_5
private theorem p13591x5_6 : Sum (page 13591) 160 32 2406 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13591x6_7 : Sum (page 13591) 192 10 (-3353) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13591x5_7 : Sum (page 13591) 160 42 (-947) := join (a:=160) (n:=32) (m:=10) (z:=2406) (w:=(-3353)) p13591x5_6 p13591x6_7
private theorem p13591x3_7 : Sum (page 13591) 96 106 55848 := join (a:=96) (n:=64) (m:=42) (z:=56795) (w:=(-947)) p13591x3_5 p13591x5_7
private theorem p13591x0_7 : Sum (page 13591) 0 202 (-743) := join (a:=0) (n:=96) (m:=106) (z:=(-56591)) (w:=55848) p13591x0_3 p13591x3_7
private theorem r13591 : Mixed 13591 13592 := rect_one (certify (K:=355) (blocks:=202) (s:=(-2451)) (t:=(-743)) (by decide +kernel) s13591x0_2 p13591x0_7 (by decide +kernel))
private theorem g13591 : Mixed 13592 13597 := from_sparse (skip_interval (n:=5) (w:=0x4028080608) (by decide +kernel))
private theorem s13597x0_1 : Sum (candidate 13597) 1 192 1292 := checked (by decide +kernel)
private theorem s13597x1_2 : Sum (candidate 13597) 193 165 (-3779) := checked (by decide +kernel)
private theorem s13597x0_2 : Sum (candidate 13597) 1 357 (-2487) := join (a:=1) (n:=192) (m:=165) (z:=1292) (w:=(-3779)) s13597x0_1 s13597x1_2
private theorem p13597x0_1 : Sum (page 13597) 0 32 67747 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13597x1_2 : Sum (page 13597) 32 32 (-54640) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13597x2_3 : Sum (page 13597) 64 32 (-69788) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13597x1_3 : Sum (page 13597) 32 64 (-124428) := join (a:=32) (n:=32) (m:=32) (z:=(-54640)) (w:=(-69788)) p13597x1_2 p13597x2_3
private theorem p13597x0_3 : Sum (page 13597) 0 96 (-56681) := join (a:=0) (n:=32) (m:=64) (z:=67747) (w:=(-124428)) p13597x0_1 p13597x1_3
private theorem p13597x3_4 : Sum (page 13597) 96 32 49462 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13597x4_5 : Sum (page 13597) 128 32 7386 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13597x3_5 : Sum (page 13597) 96 64 56848 := join (a:=96) (n:=32) (m:=32) (z:=49462) (w:=7386) p13597x3_4 p13597x4_5
private theorem p13597x5_6 : Sum (page 13597) 160 32 2463 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13597x6_7 : Sum (page 13597) 192 9 9854 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13597x5_7 : Sum (page 13597) 160 41 12317 := join (a:=160) (n:=32) (m:=9) (z:=2463) (w:=9854) p13597x5_6 p13597x6_7
private theorem p13597x3_7 : Sum (page 13597) 96 105 69165 := join (a:=96) (n:=64) (m:=41) (z:=56848) (w:=12317) p13597x3_5 p13597x5_7
private theorem p13597x0_7 : Sum (page 13597) 0 201 12484 := join (a:=0) (n:=96) (m:=105) (z:=(-56681)) (w:=69165) p13597x0_3 p13597x3_7
private theorem r13597 : Mixed 13597 13598 := rect_one (certify (K:=357) (blocks:=201) (s:=(-2487)) (t:=12484) (by decide +kernel) s13597x0_2 p13597x0_7 (by decide +kernel))
private theorem g13597 : Mixed 13598 13613 := from_sparse (skip_interval (n:=15) (w:=0x1006020f8201602018107a02038801202) (by decide +kernel))
private theorem s13613x0_1 : Sum (candidate 13613) 1 192 1240 := checked (by decide +kernel)
private theorem s13613x1_2 : Sum (candidate 13613) 193 164 (-3675) := checked (by decide +kernel)
private theorem s13613x0_2 : Sum (candidate 13613) 1 356 (-2435) := join (a:=1) (n:=192) (m:=164) (z:=1240) (w:=(-3675)) s13613x0_1 s13613x1_2
private theorem p13613x0_1 : Sum (page 13613) 0 32 67619 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13613x1_2 : Sum (page 13613) 32 32 (-54504) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13613x2_3 : Sum (page 13613) 64 32 (-69670) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13613x1_3 : Sum (page 13613) 32 64 (-124174) := join (a:=32) (n:=32) (m:=32) (z:=(-54504)) (w:=(-69670)) p13613x1_2 p13613x2_3
private theorem p13613x0_3 : Sum (page 13613) 0 96 (-56555) := join (a:=0) (n:=32) (m:=64) (z:=67619) (w:=(-124174)) p13613x0_1 p13613x1_3
private theorem p13613x3_4 : Sum (page 13613) 96 32 49372 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13613x4_5 : Sum (page 13613) 128 32 7340 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13613x3_5 : Sum (page 13613) 96 64 56712 := join (a:=96) (n:=32) (m:=32) (z:=49372) (w:=7340) p13613x3_4 p13613x4_5
private theorem p13613x5_6 : Sum (page 13613) 160 32 2444 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13613x6_7 : Sum (page 13613) 192 9 9803 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13613x5_7 : Sum (page 13613) 160 41 12247 := join (a:=160) (n:=32) (m:=9) (z:=2444) (w:=9803) p13613x5_6 p13613x6_7
private theorem p13613x3_7 : Sum (page 13613) 96 105 68959 := join (a:=96) (n:=64) (m:=41) (z:=56712) (w:=12247) p13613x3_5 p13613x5_7
private theorem p13613x0_7 : Sum (page 13613) 0 201 12404 := join (a:=0) (n:=96) (m:=105) (z:=(-56555)) (w:=68959) p13613x0_3 p13613x3_7
private theorem r13613 : Mixed 13613 13614 := rect_one (certify (K:=356) (blocks:=201) (s:=(-2435)) (t:=12404) (by decide +kernel) s13613x0_2 p13613x0_7 (by decide +kernel))
private theorem g13613 : Mixed 13614 13619 := from_sparse (skip_interval (n:=5) (w:=0x2048400a02) (by decide +kernel))
private theorem s13619x0_1 : Sum (candidate 13619) 1 192 1122 := checked (by decide +kernel)
private theorem s13619x1_2 : Sum (candidate 13619) 193 164 (-3584) := checked (by decide +kernel)
private theorem s13619x0_2 : Sum (candidate 13619) 1 356 (-2462) := join (a:=1) (n:=192) (m:=164) (z:=1122) (w:=(-3584)) s13619x0_1 s13619x1_2
private theorem p13619x0_1 : Sum (page 13619) 0 32 67613 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13619x1_2 : Sum (page 13619) 32 32 (-54534) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13619x2_3 : Sum (page 13619) 64 32 (-69611) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13619x1_3 : Sum (page 13619) 32 64 (-124145) := join (a:=32) (n:=32) (m:=32) (z:=(-54534)) (w:=(-69611)) p13619x1_2 p13619x2_3
private theorem p13619x0_3 : Sum (page 13619) 0 96 (-56532) := join (a:=0) (n:=32) (m:=64) (z:=67613) (w:=(-124145)) p13619x0_1 p13619x1_3
private theorem p13619x3_4 : Sum (page 13619) 96 32 49439 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13619x4_5 : Sum (page 13619) 128 32 7363 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13619x3_5 : Sum (page 13619) 96 64 56802 := join (a:=96) (n:=32) (m:=32) (z:=49439) (w:=7363) p13619x3_4 p13619x4_5
private theorem p13619x5_6 : Sum (page 13619) 160 32 2389 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13619x6_7 : Sum (page 13619) 192 9 9772 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13619x5_7 : Sum (page 13619) 160 41 12161 := join (a:=160) (n:=32) (m:=9) (z:=2389) (w:=9772) p13619x5_6 p13619x6_7
private theorem p13619x3_7 : Sum (page 13619) 96 105 68963 := join (a:=96) (n:=64) (m:=41) (z:=56802) (w:=12161) p13619x3_5 p13619x5_7
private theorem p13619x0_7 : Sum (page 13619) 0 201 12431 := join (a:=0) (n:=96) (m:=105) (z:=(-56532)) (w:=68963) p13619x0_3 p13619x3_7
private theorem r13619 : Mixed 13619 13620 := rect_one (certify (K:=356) (blocks:=201) (s:=(-2462)) (t:=12431) (by decide +kernel) s13619x0_2 p13619x0_7 (by decide +kernel))
private theorem g13619 : Mixed 13620 13627 := from_sparse (skip_interval (n:=7) (w:=0x8da08018086a04) (by decide +kernel))
private theorem s13627x0_1 : Sum (candidate 13627) 1 192 1164 := checked (by decide +kernel)
private theorem s13627x1_2 : Sum (candidate 13627) 193 164 (-3596) := checked (by decide +kernel)
private theorem s13627x0_2 : Sum (candidate 13627) 1 356 (-2432) := join (a:=1) (n:=192) (m:=164) (z:=1164) (w:=(-3596)) s13627x0_1 s13627x1_2
private theorem p13627x0_1 : Sum (page 13627) 0 32 67577 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13627x1_2 : Sum (page 13627) 32 32 (-54442) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13627x2_3 : Sum (page 13627) 64 32 (-69609) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13627x1_3 : Sum (page 13627) 32 64 (-124051) := join (a:=32) (n:=32) (m:=32) (z:=(-54442)) (w:=(-69609)) p13627x1_2 p13627x2_3
private theorem p13627x0_3 : Sum (page 13627) 0 96 (-56474) := join (a:=0) (n:=32) (m:=64) (z:=67577) (w:=(-124051)) p13627x0_1 p13627x1_3
private theorem p13627x3_4 : Sum (page 13627) 96 32 49326 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13627x4_5 : Sum (page 13627) 128 32 7368 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13627x3_5 : Sum (page 13627) 96 64 56694 := join (a:=96) (n:=32) (m:=32) (z:=49326) (w:=7368) p13627x3_4 p13627x4_5
private theorem p13627x5_6 : Sum (page 13627) 160 32 2386 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13627x6_7 : Sum (page 13627) 192 9 9795 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13627x5_7 : Sum (page 13627) 160 41 12181 := join (a:=160) (n:=32) (m:=9) (z:=2386) (w:=9795) p13627x5_6 p13627x6_7
private theorem p13627x3_7 : Sum (page 13627) 96 105 68875 := join (a:=96) (n:=64) (m:=41) (z:=56694) (w:=12181) p13627x3_5 p13627x5_7
private theorem p13627x0_7 : Sum (page 13627) 0 201 12401 := join (a:=0) (n:=96) (m:=105) (z:=(-56474)) (w:=68875) p13627x0_3 p13627x3_7
private theorem r13627 : Mixed 13627 13628 := rect_one (certify (K:=356) (blocks:=201) (s:=(-2432)) (t:=12401) (by decide +kernel) s13627x0_2 p13627x0_7 (by decide +kernel))
private theorem g13627 : Mixed 13628 13633 := from_sparse (skip_interval (n:=5) (w:=0x40158080604) (by decide +kernel))
private theorem s13633x0_1 : Sum (candidate 13633) 1 192 1057 := checked (by decide +kernel)
private theorem s13633x1_2 : Sum (candidate 13633) 193 164 (-3533) := checked (by decide +kernel)
private theorem s13633x0_2 : Sum (candidate 13633) 1 356 (-2476) := join (a:=1) (n:=192) (m:=164) (z:=1057) (w:=(-3533)) s13633x0_1 s13633x1_2
private theorem p13633x0_1 : Sum (page 13633) 0 32 67588 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13633x1_2 : Sum (page 13633) 32 32 (-54450) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13633x2_3 : Sum (page 13633) 64 32 (-69488) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13633x1_3 : Sum (page 13633) 32 64 (-123938) := join (a:=32) (n:=32) (m:=32) (z:=(-54450)) (w:=(-69488)) p13633x1_2 p13633x2_3
private theorem p13633x0_3 : Sum (page 13633) 0 96 (-56350) := join (a:=0) (n:=32) (m:=64) (z:=67588) (w:=(-123938)) p13633x0_1 p13633x1_3
private theorem p13633x3_4 : Sum (page 13633) 96 32 49302 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13633x4_5 : Sum (page 13633) 128 32 7310 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13633x3_5 : Sum (page 13633) 96 64 56612 := join (a:=96) (n:=32) (m:=32) (z:=49302) (w:=7310) p13633x3_4 p13633x4_5
private theorem p13633x5_6 : Sum (page 13633) 160 32 2354 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13633x6_7 : Sum (page 13633) 192 9 9829 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13633x5_7 : Sum (page 13633) 160 41 12183 := join (a:=160) (n:=32) (m:=9) (z:=2354) (w:=9829) p13633x5_6 p13633x6_7
private theorem p13633x3_7 : Sum (page 13633) 96 105 68795 := join (a:=96) (n:=64) (m:=41) (z:=56612) (w:=12183) p13633x3_5 p13633x5_7
private theorem p13633x0_7 : Sum (page 13633) 0 201 12445 := join (a:=0) (n:=96) (m:=105) (z:=(-56350)) (w:=68795) p13633x0_3 p13633x3_7
private theorem r13633 : Mixed 13633 13634 := rect_one (certify (K:=356) (blocks:=201) (s:=(-2476)) (t:=12445) (by decide +kernel) s13633x0_2 p13633x0_7 (by decide +kernel))
private theorem g13633 : Mixed 13634 13649 := from_sparse (skip_interval (n:=15) (w:=0x400602028100e02018202e02068103602) (by decide +kernel))
private theorem s13649x0_1 : Sum (candidate 13649) 1 192 1201 := checked (by decide +kernel)
private theorem s13649x1_2 : Sum (candidate 13649) 193 163 (-3620) := checked (by decide +kernel)
private theorem s13649x0_2 : Sum (candidate 13649) 1 355 (-2419) := join (a:=1) (n:=192) (m:=163) (z:=1201) (w:=(-3620)) s13649x0_1 s13649x1_2
private theorem p13649x0_1 : Sum (page 13649) 0 32 67448 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13649x1_2 : Sum (page 13649) 32 32 (-54360) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13649x2_3 : Sum (page 13649) 64 32 (-69453) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13649x1_3 : Sum (page 13649) 32 64 (-123813) := join (a:=32) (n:=32) (m:=32) (z:=(-54360)) (w:=(-69453)) p13649x1_2 p13649x2_3
private theorem p13649x0_3 : Sum (page 13649) 0 96 (-56365) := join (a:=0) (n:=32) (m:=64) (z:=67448) (w:=(-123813)) p13649x0_1 p13649x1_3
private theorem p13649x3_4 : Sum (page 13649) 96 32 49239 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13649x4_5 : Sum (page 13649) 128 32 7330 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13649x3_5 : Sum (page 13649) 96 64 56569 := join (a:=96) (n:=32) (m:=32) (z:=49239) (w:=7330) p13649x3_4 p13649x4_5
private theorem p13649x5_6 : Sum (page 13649) 160 32 2369 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13649x6_7 : Sum (page 13649) 192 9 9787 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13649x5_7 : Sum (page 13649) 160 41 12156 := join (a:=160) (n:=32) (m:=9) (z:=2369) (w:=9787) p13649x5_6 p13649x6_7
private theorem p13649x3_7 : Sum (page 13649) 96 105 68725 := join (a:=96) (n:=64) (m:=41) (z:=56569) (w:=12156) p13649x3_5 p13649x5_7
private theorem p13649x0_7 : Sum (page 13649) 0 201 12360 := join (a:=0) (n:=96) (m:=105) (z:=(-56365)) (w:=68725) p13649x0_3 p13649x3_7
private theorem r13649 : Mixed 13649 13650 := rect_one (certify (K:=355) (blocks:=201) (s:=(-2419)) (t:=12360) (by decide +kernel) s13649x0_2 p13649x0_7 (by decide +kernel))
private theorem g13649 : Mixed 13650 13669 := from_sparse (skip_interval (n:=19) (w:=0x109e02018801a02098100602038200a02048101602) (by decide +kernel))
private theorem s13669x0_1 : Sum (candidate 13669) 1 192 1278 := checked (by decide +kernel)
private theorem s13669x1_2 : Sum (candidate 13669) 193 163 (-3692) := checked (by decide +kernel)
private theorem s13669x0_2 : Sum (candidate 13669) 1 355 (-2414) := join (a:=1) (n:=192) (m:=163) (z:=1278) (w:=(-3692)) s13669x0_1 s13669x1_2
private theorem p13669x0_1 : Sum (page 13669) 0 32 67394 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13669x1_2 : Sum (page 13669) 32 32 (-54360) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13669x2_3 : Sum (page 13669) 64 32 (-69366) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13669x1_3 : Sum (page 13669) 32 64 (-123726) := join (a:=32) (n:=32) (m:=32) (z:=(-54360)) (w:=(-69366)) p13669x1_2 p13669x2_3
private theorem p13669x0_3 : Sum (page 13669) 0 96 (-56332) := join (a:=0) (n:=32) (m:=64) (z:=67394) (w:=(-123726)) p13669x0_1 p13669x1_3
private theorem p13669x3_4 : Sum (page 13669) 96 32 49192 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13669x4_5 : Sum (page 13669) 128 32 7295 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13669x3_5 : Sum (page 13669) 96 64 56487 := join (a:=96) (n:=32) (m:=32) (z:=49192) (w:=7295) p13669x3_4 p13669x4_5
private theorem p13669x5_6 : Sum (page 13669) 160 32 2383 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13669x6_7 : Sum (page 13669) 192 9 9817 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13669x5_7 : Sum (page 13669) 160 41 12200 := join (a:=160) (n:=32) (m:=9) (z:=2383) (w:=9817) p13669x5_6 p13669x6_7
private theorem p13669x3_7 : Sum (page 13669) 96 105 68687 := join (a:=96) (n:=64) (m:=41) (z:=56487) (w:=12200) p13669x3_5 p13669x5_7
private theorem p13669x0_7 : Sum (page 13669) 0 201 12355 := join (a:=0) (n:=96) (m:=105) (z:=(-56332)) (w:=68687) p13669x0_3 p13669x3_7
private theorem r13669 : Mixed 13669 13670 := rect_one (certify (K:=355) (blocks:=201) (s:=(-2414)) (t:=12355) (by decide +kernel) s13669x0_2 p13669x0_7 (by decide +kernel))
private theorem g13669 : Mixed 13670 13679 := from_sparse (skip_interval (n:=9) (w:=0x2018103202388201202) (by decide +kernel))
private theorem s13679x0_1 : Sum (candidate 13679) 1 192 1197 := checked (by decide +kernel)
private theorem s13679x1_2 : Sum (candidate 13679) 193 163 (-3679) := checked (by decide +kernel)
private theorem s13679x0_2 : Sum (candidate 13679) 1 355 (-2482) := join (a:=1) (n:=192) (m:=163) (z:=1197) (w:=(-3679)) s13679x0_1 s13679x1_2
private theorem p13679x0_1 : Sum (page 13679) 0 32 67374 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13679x1_2 : Sum (page 13679) 32 32 (-54302) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13679x2_3 : Sum (page 13679) 64 32 (-69298) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13679x1_3 : Sum (page 13679) 32 64 (-123600) := join (a:=32) (n:=32) (m:=32) (z:=(-54302)) (w:=(-69298)) p13679x1_2 p13679x2_3
private theorem p13679x0_3 : Sum (page 13679) 0 96 (-56226) := join (a:=0) (n:=32) (m:=64) (z:=67374) (w:=(-123600)) p13679x0_1 p13679x1_3
private theorem p13679x3_4 : Sum (page 13679) 96 32 49175 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13679x4_5 : Sum (page 13679) 128 32 7295 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13679x3_5 : Sum (page 13679) 96 64 56470 := join (a:=96) (n:=32) (m:=32) (z:=49175) (w:=7295) p13679x3_4 p13679x4_5
private theorem p13679x5_6 : Sum (page 13679) 160 32 2388 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13679x6_7 : Sum (page 13679) 192 9 9791 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13679x5_7 : Sum (page 13679) 160 41 12179 := join (a:=160) (n:=32) (m:=9) (z:=2388) (w:=9791) p13679x5_6 p13679x6_7
private theorem p13679x3_7 : Sum (page 13679) 96 105 68649 := join (a:=96) (n:=64) (m:=41) (z:=56470) (w:=12179) p13679x3_5 p13679x5_7
private theorem p13679x0_7 : Sum (page 13679) 0 201 12423 := join (a:=0) (n:=96) (m:=105) (z:=(-56226)) (w:=68649) p13679x0_3 p13679x3_7
private theorem r13679 : Mixed 13679 13680 := rect_one (certify (K:=355) (blocks:=201) (s:=(-2482)) (t:=12423) (by decide +kernel) s13679x0_2 p13679x0_7 (by decide +kernel))
private theorem g13679 : Mixed 13680 13681 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s13681x0_1 : Sum (candidate 13681) 1 192 1224 := checked (by decide +kernel)
private theorem s13681x1_2 : Sum (candidate 13681) 193 163 (-3645) := checked (by decide +kernel)
private theorem s13681x0_2 : Sum (candidate 13681) 1 355 (-2421) := join (a:=1) (n:=192) (m:=163) (z:=1224) (w:=(-3645)) s13681x0_1 s13681x1_2
private theorem p13681x0_1 : Sum (page 13681) 0 32 67322 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13681x1_2 : Sum (page 13681) 32 32 (-54244) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13681x2_3 : Sum (page 13681) 64 32 (-69378) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13681x1_3 : Sum (page 13681) 32 64 (-123622) := join (a:=32) (n:=32) (m:=32) (z:=(-54244)) (w:=(-69378)) p13681x1_2 p13681x2_3
private theorem p13681x0_3 : Sum (page 13681) 0 96 (-56300) := join (a:=0) (n:=32) (m:=64) (z:=67322) (w:=(-123622)) p13681x0_1 p13681x1_3
private theorem p13681x3_4 : Sum (page 13681) 96 32 49202 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13681x4_5 : Sum (page 13681) 128 32 7290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13681x3_5 : Sum (page 13681) 96 64 56492 := join (a:=96) (n:=32) (m:=32) (z:=49202) (w:=7290) p13681x3_4 p13681x4_5
private theorem p13681x5_6 : Sum (page 13681) 160 32 2363 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13681x6_7 : Sum (page 13681) 192 9 9807 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13681x5_7 : Sum (page 13681) 160 41 12170 := join (a:=160) (n:=32) (m:=9) (z:=2363) (w:=9807) p13681x5_6 p13681x6_7
private theorem p13681x3_7 : Sum (page 13681) 96 105 68662 := join (a:=96) (n:=64) (m:=41) (z:=56492) (w:=12170) p13681x3_5 p13681x5_7
private theorem p13681x0_7 : Sum (page 13681) 0 201 12362 := join (a:=0) (n:=96) (m:=105) (z:=(-56300)) (w:=68662) p13681x0_3 p13681x3_7
private theorem r13681 : Mixed 13681 13682 := rect_one (certify (K:=355) (blocks:=201) (s:=(-2421)) (t:=12362) (by decide +kernel) s13681x0_2 p13681x0_7 (by decide +kernel))
private theorem g13681 : Mixed 13682 13687 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s13687x0_1 : Sum (candidate 13687) 1 192 1134 := checked (by decide +kernel)
private theorem s13687x1_2 : Sum (candidate 13687) 193 162 (-3631) := checked (by decide +kernel)
private theorem s13687x0_2 : Sum (candidate 13687) 1 354 (-2497) := join (a:=1) (n:=192) (m:=162) (z:=1134) (w:=(-3631)) s13687x0_1 s13687x1_2
private theorem p13687x0_1 : Sum (page 13687) 0 32 67293 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13687x1_2 : Sum (page 13687) 32 32 (-54171) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13687x2_3 : Sum (page 13687) 64 32 (-69202) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13687x1_3 : Sum (page 13687) 32 64 (-123373) := join (a:=32) (n:=32) (m:=32) (z:=(-54171)) (w:=(-69202)) p13687x1_2 p13687x2_3
private theorem p13687x0_3 : Sum (page 13687) 0 96 (-56080) := join (a:=0) (n:=32) (m:=64) (z:=67293) (w:=(-123373)) p13687x0_1 p13687x1_3
private theorem p13687x3_4 : Sum (page 13687) 96 32 49095 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13687x4_5 : Sum (page 13687) 128 32 7294 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13687x3_5 : Sum (page 13687) 96 64 56389 := join (a:=96) (n:=32) (m:=32) (z:=49095) (w:=7294) p13687x3_4 p13687x4_5
private theorem p13687x5_6 : Sum (page 13687) 160 32 2338 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13687x6_7 : Sum (page 13687) 192 9 9763 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13687x5_7 : Sum (page 13687) 160 41 12101 := join (a:=160) (n:=32) (m:=9) (z:=2338) (w:=9763) p13687x5_6 p13687x6_7
private theorem p13687x3_7 : Sum (page 13687) 96 105 68490 := join (a:=96) (n:=64) (m:=41) (z:=56389) (w:=12101) p13687x3_5 p13687x5_7
private theorem p13687x0_7 : Sum (page 13687) 0 201 12410 := join (a:=0) (n:=96) (m:=105) (z:=(-56080)) (w:=68490) p13687x0_3 p13687x3_7
private theorem r13687 : Mixed 13687 13688 := rect_one (certify (K:=354) (blocks:=201) (s:=(-2497)) (t:=12410) (by decide +kernel) s13687x0_2 p13687x0_7 (by decide +kernel))
private theorem g13687 : Mixed 13688 13691 := from_sparse (skip_interval (n:=3) (w:=0x8a208) (by decide +kernel))
private theorem s13691x0_1 : Sum (candidate 13691) 1 192 1198 := checked (by decide +kernel)
private theorem s13691x1_2 : Sum (candidate 13691) 193 162 (-3560) := checked (by decide +kernel)
private theorem s13691x0_2 : Sum (candidate 13691) 1 354 (-2362) := join (a:=1) (n:=192) (m:=162) (z:=1198) (w:=(-3560)) s13691x0_1 s13691x1_2
private theorem p13691x0_1 : Sum (page 13691) 0 32 67304 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13691x1_2 : Sum (page 13691) 32 32 (-54286) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13691x2_3 : Sum (page 13691) 64 32 (-69274) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13691x1_3 : Sum (page 13691) 32 64 (-123560) := join (a:=32) (n:=32) (m:=32) (z:=(-54286)) (w:=(-69274)) p13691x1_2 p13691x2_3
private theorem p13691x0_3 : Sum (page 13691) 0 96 (-56256) := join (a:=0) (n:=32) (m:=64) (z:=67304) (w:=(-123560)) p13691x0_1 p13691x1_3
private theorem p13691x3_4 : Sum (page 13691) 96 32 49192 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13691x4_5 : Sum (page 13691) 128 32 7268 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13691x3_5 : Sum (page 13691) 96 64 56460 := join (a:=96) (n:=32) (m:=32) (z:=49192) (w:=7268) p13691x3_4 p13691x4_5
private theorem p13691x5_6 : Sum (page 13691) 160 32 2353 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13691x6_7 : Sum (page 13691) 192 9 9718 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13691x5_7 : Sum (page 13691) 160 41 12071 := join (a:=160) (n:=32) (m:=9) (z:=2353) (w:=9718) p13691x5_6 p13691x6_7
private theorem p13691x3_7 : Sum (page 13691) 96 105 68531 := join (a:=96) (n:=64) (m:=41) (z:=56460) (w:=12071) p13691x3_5 p13691x5_7
private theorem p13691x0_7 : Sum (page 13691) 0 201 12275 := join (a:=0) (n:=96) (m:=105) (z:=(-56256)) (w:=68531) p13691x0_3 p13691x3_7
private theorem r13691 : Mixed 13691 13692 := rect_one (certify (K:=354) (blocks:=201) (s:=(-2362)) (t:=12275) (by decide +kernel) s13691x0_2 p13691x0_7 (by decide +kernel))
private theorem g13691 : Mixed 13692 13693 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s13693x0_1 : Sum (candidate 13693) 1 192 1200 := checked (by decide +kernel)
private theorem s13693x1_2 : Sum (candidate 13693) 193 162 (-3478) := checked (by decide +kernel)
private theorem s13693x0_2 : Sum (candidate 13693) 1 354 (-2278) := join (a:=1) (n:=192) (m:=162) (z:=1200) (w:=(-3478)) s13693x0_1 s13693x1_2
private theorem p13693x0_1 : Sum (page 13693) 0 32 67262 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13693x1_2 : Sum (page 13693) 32 32 (-54173) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13693x2_3 : Sum (page 13693) 64 32 (-69330) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13693x1_3 : Sum (page 13693) 32 64 (-123503) := join (a:=32) (n:=32) (m:=32) (z:=(-54173)) (w:=(-69330)) p13693x1_2 p13693x2_3
private theorem p13693x0_3 : Sum (page 13693) 0 96 (-56241) := join (a:=0) (n:=32) (m:=64) (z:=67262) (w:=(-123503)) p13693x0_1 p13693x1_3
private theorem p13693x3_4 : Sum (page 13693) 96 32 49082 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13693x4_5 : Sum (page 13693) 128 32 7267 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13693x3_5 : Sum (page 13693) 96 64 56349 := join (a:=96) (n:=32) (m:=32) (z:=49082) (w:=7267) p13693x3_4 p13693x4_5
private theorem p13693x5_6 : Sum (page 13693) 160 32 2346 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13693x6_7 : Sum (page 13693) 192 9 9737 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13693x5_7 : Sum (page 13693) 160 41 12083 := join (a:=160) (n:=32) (m:=9) (z:=2346) (w:=9737) p13693x5_6 p13693x6_7
private theorem p13693x3_7 : Sum (page 13693) 96 105 68432 := join (a:=96) (n:=64) (m:=41) (z:=56349) (w:=12083) p13693x3_5 p13693x5_7
private theorem p13693x0_7 : Sum (page 13693) 0 201 12191 := join (a:=0) (n:=96) (m:=105) (z:=(-56241)) (w:=68432) p13693x0_3 p13693x3_7
private theorem r13693 : Mixed 13693 13694 := rect_one (certify (K:=354) (blocks:=201) (s:=(-2278)) (t:=12191) (by decide +kernel) s13693x0_2 p13693x0_7 (by decide +kernel))
private theorem g13693 : Mixed 13694 13697 := from_sparse (skip_interval (n:=3) (w:=0x1ac0602) (by decide +kernel))
private theorem s13697x0_1 : Sum (candidate 13697) 1 192 1216 := checked (by decide +kernel)
private theorem s13697x1_2 : Sum (candidate 13697) 193 162 (-3622) := checked (by decide +kernel)
private theorem s13697x0_2 : Sum (candidate 13697) 1 354 (-2406) := join (a:=1) (n:=192) (m:=162) (z:=1216) (w:=(-3622)) s13697x0_1 s13697x1_2
private theorem p13697x0_1 : Sum (page 13697) 0 32 67222 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13697x1_2 : Sum (page 13697) 32 32 (-54155) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13697x2_3 : Sum (page 13697) 64 32 (-69155) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13697x1_3 : Sum (page 13697) 32 64 (-123310) := join (a:=32) (n:=32) (m:=32) (z:=(-54155)) (w:=(-69155)) p13697x1_2 p13697x2_3
private theorem p13697x0_3 : Sum (page 13697) 0 96 (-56088) := join (a:=0) (n:=32) (m:=64) (z:=67222) (w:=(-123310)) p13697x0_1 p13697x1_3
private theorem p13697x3_4 : Sum (page 13697) 96 32 49065 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13697x4_5 : Sum (page 13697) 128 32 7274 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13697x3_5 : Sum (page 13697) 96 64 56339 := join (a:=96) (n:=32) (m:=32) (z:=49065) (w:=7274) p13697x3_4 p13697x4_5
private theorem p13697x5_6 : Sum (page 13697) 160 32 2323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13697x6_7 : Sum (page 13697) 192 9 9745 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13697x5_7 : Sum (page 13697) 160 41 12068 := join (a:=160) (n:=32) (m:=9) (z:=2323) (w:=9745) p13697x5_6 p13697x6_7
private theorem p13697x3_7 : Sum (page 13697) 96 105 68407 := join (a:=96) (n:=64) (m:=41) (z:=56339) (w:=12068) p13697x3_5 p13697x5_7
private theorem p13697x0_7 : Sum (page 13697) 0 201 12319 := join (a:=0) (n:=96) (m:=105) (z:=(-56088)) (w:=68407) p13697x0_3 p13697x3_7
private theorem r13697 : Mixed 13697 13698 := rect_one (certify (K:=354) (blocks:=201) (s:=(-2406)) (t:=12319) (by decide +kernel) s13697x0_2 p13697x0_7 (by decide +kernel))
private theorem g13697 : Mixed 13698 13709 := from_sparse (skip_interval (n:=11) (w:=0x101202028208e02018100e02) (by decide +kernel))
private theorem s13709x0_1 : Sum (candidate 13709) 1 192 1147 := checked (by decide +kernel)
private theorem s13709x1_2 : Sum (candidate 13709) 193 162 (-3640) := checked (by decide +kernel)
private theorem s13709x0_2 : Sum (candidate 13709) 1 354 (-2493) := join (a:=1) (n:=192) (m:=162) (z:=1147) (w:=(-3640)) s13709x0_1 s13709x1_2
private theorem p13709x0_1 : Sum (page 13709) 0 32 67204 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13709x1_2 : Sum (page 13709) 32 32 (-54113) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13709x2_3 : Sum (page 13709) 64 32 (-69277) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13709x1_3 : Sum (page 13709) 32 64 (-123390) := join (a:=32) (n:=32) (m:=32) (z:=(-54113)) (w:=(-69277)) p13709x1_2 p13709x2_3
private theorem p13709x0_3 : Sum (page 13709) 0 96 (-56186) := join (a:=0) (n:=32) (m:=64) (z:=67204) (w:=(-123390)) p13709x0_1 p13709x1_3
private theorem p13709x3_4 : Sum (page 13709) 96 32 49083 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13709x4_5 : Sum (page 13709) 128 32 7303 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13709x3_5 : Sum (page 13709) 96 64 56386 := join (a:=96) (n:=32) (m:=32) (z:=49083) (w:=7303) p13709x3_4 p13709x4_5
private theorem p13709x5_6 : Sum (page 13709) 160 32 2421 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13709x6_7 : Sum (page 13709) 192 9 9785 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13709x5_7 : Sum (page 13709) 160 41 12206 := join (a:=160) (n:=32) (m:=9) (z:=2421) (w:=9785) p13709x5_6 p13709x6_7
private theorem p13709x3_7 : Sum (page 13709) 96 105 68592 := join (a:=96) (n:=64) (m:=41) (z:=56386) (w:=12206) p13709x3_5 p13709x5_7
private theorem p13709x0_7 : Sum (page 13709) 0 201 12406 := join (a:=0) (n:=96) (m:=105) (z:=(-56186)) (w:=68592) p13709x0_3 p13709x3_7
private theorem r13709 : Mixed 13709 13710 := rect_one (certify (K:=354) (blocks:=201) (s:=(-2493)) (t:=12406) (by decide +kernel) s13709x0_2 p13709x0_7 (by decide +kernel))
private theorem g13709 : Mixed 13710 13711 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s13711x0_1 : Sum (candidate 13711) 1 192 1139 := checked (by decide +kernel)
private theorem s13711x1_2 : Sum (candidate 13711) 193 162 (-3606) := checked (by decide +kernel)
private theorem s13711x0_2 : Sum (candidate 13711) 1 354 (-2467) := join (a:=1) (n:=192) (m:=162) (z:=1139) (w:=(-3606)) s13711x0_1 s13711x1_2
private theorem p13711x0_1 : Sum (page 13711) 0 32 67136 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13711x1_2 : Sum (page 13711) 32 32 (-54172) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13711x2_3 : Sum (page 13711) 64 32 (-69121) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13711x1_3 : Sum (page 13711) 32 64 (-123293) := join (a:=32) (n:=32) (m:=32) (z:=(-54172)) (w:=(-69121)) p13711x1_2 p13711x2_3
private theorem p13711x0_3 : Sum (page 13711) 0 96 (-56157) := join (a:=0) (n:=32) (m:=64) (z:=67136) (w:=(-123293)) p13711x0_1 p13711x1_3
private theorem p13711x3_4 : Sum (page 13711) 96 32 49097 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13711x4_5 : Sum (page 13711) 128 32 7293 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13711x3_5 : Sum (page 13711) 96 64 56390 := join (a:=96) (n:=32) (m:=32) (z:=49097) (w:=7293) p13711x3_4 p13711x4_5
private theorem p13711x5_6 : Sum (page 13711) 160 32 2371 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13711x6_7 : Sum (page 13711) 192 9 9776 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13711x5_7 : Sum (page 13711) 160 41 12147 := join (a:=160) (n:=32) (m:=9) (z:=2371) (w:=9776) p13711x5_6 p13711x6_7
private theorem p13711x3_7 : Sum (page 13711) 96 105 68537 := join (a:=96) (n:=64) (m:=41) (z:=56390) (w:=12147) p13711x3_5 p13711x5_7
private theorem p13711x0_7 : Sum (page 13711) 0 201 12380 := join (a:=0) (n:=96) (m:=105) (z:=(-56157)) (w:=68537) p13711x0_3 p13711x3_7
private theorem r13711 : Mixed 13711 13712 := rect_one (certify (K:=354) (blocks:=201) (s:=(-2467)) (t:=12380) (by decide +kernel) s13711x0_2 p13711x0_7 (by decide +kernel))
private theorem g13711 : Mixed 13712 13721 := from_sparse (skip_interval (n:=9) (w:=0x8018081604028080610) (by decide +kernel))
private theorem s13721x0_1 : Sum (candidate 13721) 1 192 1259 := checked (by decide +kernel)
private theorem s13721x1_2 : Sum (candidate 13721) 193 162 (-3660) := checked (by decide +kernel)
private theorem s13721x0_2 : Sum (candidate 13721) 1 354 (-2401) := join (a:=1) (n:=192) (m:=162) (z:=1259) (w:=(-3660)) s13721x0_1 s13721x1_2
private theorem p13721x0_1 : Sum (page 13721) 0 32 67106 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13721x1_2 : Sum (page 13721) 32 32 (-54091) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13721x2_3 : Sum (page 13721) 64 32 (-69115) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13721x1_3 : Sum (page 13721) 32 64 (-123206) := join (a:=32) (n:=32) (m:=32) (z:=(-54091)) (w:=(-69115)) p13721x1_2 p13721x2_3
private theorem p13721x0_3 : Sum (page 13721) 0 96 (-56100) := join (a:=0) (n:=32) (m:=64) (z:=67106) (w:=(-123206)) p13721x0_1 p13721x1_3
private theorem p13721x3_4 : Sum (page 13721) 96 32 48982 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13721x4_5 : Sum (page 13721) 128 32 7268 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13721x3_5 : Sum (page 13721) 96 64 56250 := join (a:=96) (n:=32) (m:=32) (z:=48982) (w:=7268) p13721x3_4 p13721x4_5
private theorem p13721x5_6 : Sum (page 13721) 160 32 2380 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13721x6_7 : Sum (page 13721) 192 9 9784 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13721x5_7 : Sum (page 13721) 160 41 12164 := join (a:=160) (n:=32) (m:=9) (z:=2380) (w:=9784) p13721x5_6 p13721x6_7
private theorem p13721x3_7 : Sum (page 13721) 96 105 68414 := join (a:=96) (n:=64) (m:=41) (z:=56250) (w:=12164) p13721x3_5 p13721x5_7
private theorem p13721x0_7 : Sum (page 13721) 0 201 12314 := join (a:=0) (n:=96) (m:=105) (z:=(-56100)) (w:=68414) p13721x0_3 p13721x3_7
private theorem r13721 : Mixed 13721 13722 := rect_one (certify (K:=354) (blocks:=201) (s:=(-2401)) (t:=12314) (by decide +kernel) s13721x0_2 p13721x0_7 (by decide +kernel))
private theorem g13721 : Mixed 13722 13723 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem h0_1 : Mixed 13259 13260 := r13259
private theorem h1_2 : Mixed 13260 13267 := g13259
private theorem h2_3 : Mixed 13267 13268 := r13267
private theorem h1_3 : Mixed 13260 13268 := mixed_join (b:=13267) h1_2 h2_3
private theorem h0_3 : Mixed 13259 13268 := mixed_join (b:=13260) h0_1 h1_3
private theorem h3_4 : Mixed 13268 13291 := g13267
private theorem h4_5 : Mixed 13291 13292 := r13291
private theorem h5_6 : Mixed 13292 13297 := g13291
private theorem h4_6 : Mixed 13291 13297 := mixed_join (b:=13292) h4_5 h5_6
private theorem h3_6 : Mixed 13268 13297 := mixed_join (b:=13291) h3_4 h4_6
private theorem h0_6 : Mixed 13259 13297 := mixed_join (b:=13268) h0_3 h3_6
private theorem h6_7 : Mixed 13297 13298 := r13297
private theorem h7_8 : Mixed 13298 13309 := g13297
private theorem h8_9 : Mixed 13309 13310 := r13309
private theorem h7_9 : Mixed 13298 13310 := mixed_join (b:=13309) h7_8 h8_9
private theorem h6_9 : Mixed 13297 13310 := mixed_join (b:=13298) h6_7 h7_9
private theorem h9_10 : Mixed 13310 13313 := g13309
private theorem h10_11 : Mixed 13313 13314 := r13313
private theorem h11_12 : Mixed 13314 13327 := g13313
private theorem h10_12 : Mixed 13313 13327 := mixed_join (b:=13314) h10_11 h11_12
private theorem h9_12 : Mixed 13310 13327 := mixed_join (b:=13313) h9_10 h10_12
private theorem h6_12 : Mixed 13297 13327 := mixed_join (b:=13310) h6_9 h9_12
private theorem h0_12 : Mixed 13259 13327 := mixed_join (b:=13297) h0_6 h6_12
private theorem h12_13 : Mixed 13327 13328 := r13327
private theorem h13_14 : Mixed 13328 13331 := g13327
private theorem h14_15 : Mixed 13331 13332 := r13331
private theorem h13_15 : Mixed 13328 13332 := mixed_join (b:=13331) h13_14 h14_15
private theorem h12_15 : Mixed 13327 13332 := mixed_join (b:=13328) h12_13 h13_15
private theorem h15_16 : Mixed 13332 13337 := g13331
private theorem h16_17 : Mixed 13337 13338 := r13337
private theorem h17_18 : Mixed 13338 13339 := g13337
private theorem h16_18 : Mixed 13337 13339 := mixed_join (b:=13338) h16_17 h17_18
private theorem h15_18 : Mixed 13332 13339 := mixed_join (b:=13337) h15_16 h16_18
private theorem h12_18 : Mixed 13327 13339 := mixed_join (b:=13332) h12_15 h15_18
private theorem h18_19 : Mixed 13339 13340 := r13339
private theorem h19_20 : Mixed 13340 13367 := g13339
private theorem h20_21 : Mixed 13367 13368 := r13367
private theorem h19_21 : Mixed 13340 13368 := mixed_join (b:=13367) h19_20 h20_21
private theorem h18_21 : Mixed 13339 13368 := mixed_join (b:=13340) h18_19 h19_21
private theorem h21_22 : Mixed 13368 13381 := g13367
private theorem h22_23 : Mixed 13381 13382 := r13381
private theorem h23_24 : Mixed 13382 13397 := g13381
private theorem h22_24 : Mixed 13381 13397 := mixed_join (b:=13382) h22_23 h23_24
private theorem h21_24 : Mixed 13368 13397 := mixed_join (b:=13381) h21_22 h22_24
private theorem h18_24 : Mixed 13339 13397 := mixed_join (b:=13368) h18_21 h21_24
private theorem h12_24 : Mixed 13327 13397 := mixed_join (b:=13339) h12_18 h18_24
private theorem h0_24 : Mixed 13259 13397 := mixed_join (b:=13327) h0_12 h12_24
private theorem h24_25 : Mixed 13397 13398 := r13397
private theorem h25_26 : Mixed 13398 13399 := g13397
private theorem h26_27 : Mixed 13399 13400 := r13399
private theorem h25_27 : Mixed 13398 13400 := mixed_join (b:=13399) h25_26 h26_27
private theorem h24_27 : Mixed 13397 13400 := mixed_join (b:=13398) h24_25 h25_27
private theorem h27_28 : Mixed 13400 13411 := g13399
private theorem h28_29 : Mixed 13411 13412 := r13411
private theorem h29_30 : Mixed 13412 13417 := g13411
private theorem h28_30 : Mixed 13411 13417 := mixed_join (b:=13412) h28_29 h29_30
private theorem h27_30 : Mixed 13400 13417 := mixed_join (b:=13411) h27_28 h28_30
private theorem h24_30 : Mixed 13397 13417 := mixed_join (b:=13400) h24_27 h27_30
private theorem h30_31 : Mixed 13417 13418 := r13417
private theorem h31_32 : Mixed 13418 13421 := g13417
private theorem h32_33 : Mixed 13421 13422 := r13421
private theorem h31_33 : Mixed 13418 13422 := mixed_join (b:=13421) h31_32 h32_33
private theorem h30_33 : Mixed 13417 13422 := mixed_join (b:=13418) h30_31 h31_33
private theorem h33_34 : Mixed 13422 13441 := g13421
private theorem h34_35 : Mixed 13441 13442 := r13441
private theorem h35_36 : Mixed 13442 13451 := g13441
private theorem h34_36 : Mixed 13441 13451 := mixed_join (b:=13442) h34_35 h35_36
private theorem h33_36 : Mixed 13422 13451 := mixed_join (b:=13441) h33_34 h34_36
private theorem h30_36 : Mixed 13417 13451 := mixed_join (b:=13422) h30_33 h33_36
private theorem h24_36 : Mixed 13397 13451 := mixed_join (b:=13417) h24_30 h30_36
private theorem h36_37 : Mixed 13451 13452 := r13451
private theorem h37_38 : Mixed 13452 13457 := g13451
private theorem h38_39 : Mixed 13457 13458 := r13457
private theorem h37_39 : Mixed 13452 13458 := mixed_join (b:=13457) h37_38 h38_39
private theorem h36_39 : Mixed 13451 13458 := mixed_join (b:=13452) h36_37 h37_39
private theorem h39_40 : Mixed 13458 13463 := g13457
private theorem h40_41 : Mixed 13463 13464 := r13463
private theorem h41_42 : Mixed 13464 13469 := g13463
private theorem h40_42 : Mixed 13463 13469 := mixed_join (b:=13464) h40_41 h41_42
private theorem h39_42 : Mixed 13458 13469 := mixed_join (b:=13463) h39_40 h40_42
private theorem h36_42 : Mixed 13451 13469 := mixed_join (b:=13458) h36_39 h39_42
private theorem h42_43 : Mixed 13469 13470 := r13469
private theorem h43_44 : Mixed 13470 13477 := g13469
private theorem h44_45 : Mixed 13477 13478 := r13477
private theorem h43_45 : Mixed 13470 13478 := mixed_join (b:=13477) h43_44 h44_45
private theorem h42_45 : Mixed 13469 13478 := mixed_join (b:=13470) h42_43 h43_45
private theorem h45_46 : Mixed 13478 13487 := g13477
private theorem h46_47 : Mixed 13487 13488 := r13487
private theorem h47_48 : Mixed 13488 13499 := g13487
private theorem h46_48 : Mixed 13487 13499 := mixed_join (b:=13488) h46_47 h47_48
private theorem h45_48 : Mixed 13478 13499 := mixed_join (b:=13487) h45_46 h46_48
private theorem h42_48 : Mixed 13469 13499 := mixed_join (b:=13478) h42_45 h45_48
private theorem h36_48 : Mixed 13451 13499 := mixed_join (b:=13469) h36_42 h42_48
private theorem h24_48 : Mixed 13397 13499 := mixed_join (b:=13451) h24_36 h36_48
private theorem h0_48 : Mixed 13259 13499 := mixed_join (b:=13397) h0_24 h24_48
private theorem h48_49 : Mixed 13499 13500 := r13499
private theorem h49_50 : Mixed 13500 13513 := g13499
private theorem h50_51 : Mixed 13513 13514 := r13513
private theorem h49_51 : Mixed 13500 13514 := mixed_join (b:=13513) h49_50 h50_51
private theorem h48_51 : Mixed 13499 13514 := mixed_join (b:=13500) h48_49 h49_51
private theorem h51_52 : Mixed 13514 13523 := g13513
private theorem h52_53 : Mixed 13523 13524 := r13523
private theorem h53_54 : Mixed 13524 13537 := g13523
private theorem h52_54 : Mixed 13523 13537 := mixed_join (b:=13524) h52_53 h53_54
private theorem h51_54 : Mixed 13514 13537 := mixed_join (b:=13523) h51_52 h52_54
private theorem h48_54 : Mixed 13499 13537 := mixed_join (b:=13514) h48_51 h51_54
private theorem h54_55 : Mixed 13537 13538 := r13537
private theorem h55_56 : Mixed 13538 13553 := g13537
private theorem h56_57 : Mixed 13553 13554 := r13553
private theorem h55_57 : Mixed 13538 13554 := mixed_join (b:=13553) h55_56 h56_57
private theorem h54_57 : Mixed 13537 13554 := mixed_join (b:=13538) h54_55 h55_57
private theorem h57_58 : Mixed 13554 13567 := g13553
private theorem h58_59 : Mixed 13567 13568 := r13567
private theorem h59_60 : Mixed 13568 13577 := g13567
private theorem h58_60 : Mixed 13567 13577 := mixed_join (b:=13568) h58_59 h59_60
private theorem h57_60 : Mixed 13554 13577 := mixed_join (b:=13567) h57_58 h58_60
private theorem h54_60 : Mixed 13537 13577 := mixed_join (b:=13554) h54_57 h57_60
private theorem h48_60 : Mixed 13499 13577 := mixed_join (b:=13537) h48_54 h54_60
private theorem h60_61 : Mixed 13577 13578 := r13577
private theorem h61_62 : Mixed 13578 13591 := g13577
private theorem h62_63 : Mixed 13591 13592 := r13591
private theorem h61_63 : Mixed 13578 13592 := mixed_join (b:=13591) h61_62 h62_63
private theorem h60_63 : Mixed 13577 13592 := mixed_join (b:=13578) h60_61 h61_63
private theorem h63_64 : Mixed 13592 13597 := g13591
private theorem h64_65 : Mixed 13597 13598 := r13597
private theorem h65_66 : Mixed 13598 13613 := g13597
private theorem h64_66 : Mixed 13597 13613 := mixed_join (b:=13598) h64_65 h65_66
private theorem h63_66 : Mixed 13592 13613 := mixed_join (b:=13597) h63_64 h64_66
private theorem h60_66 : Mixed 13577 13613 := mixed_join (b:=13592) h60_63 h63_66
private theorem h66_67 : Mixed 13613 13614 := r13613
private theorem h67_68 : Mixed 13614 13619 := g13613
private theorem h68_69 : Mixed 13619 13620 := r13619
private theorem h67_69 : Mixed 13614 13620 := mixed_join (b:=13619) h67_68 h68_69
private theorem h66_69 : Mixed 13613 13620 := mixed_join (b:=13614) h66_67 h67_69
private theorem h69_70 : Mixed 13620 13627 := g13619
private theorem h70_71 : Mixed 13627 13628 := r13627
private theorem h71_72 : Mixed 13628 13633 := g13627
private theorem h70_72 : Mixed 13627 13633 := mixed_join (b:=13628) h70_71 h71_72
private theorem h69_72 : Mixed 13620 13633 := mixed_join (b:=13627) h69_70 h70_72
private theorem h66_72 : Mixed 13613 13633 := mixed_join (b:=13620) h66_69 h69_72
private theorem h60_72 : Mixed 13577 13633 := mixed_join (b:=13613) h60_66 h66_72
private theorem h48_72 : Mixed 13499 13633 := mixed_join (b:=13577) h48_60 h60_72
private theorem h72_73 : Mixed 13633 13634 := r13633
private theorem h73_74 : Mixed 13634 13649 := g13633
private theorem h74_75 : Mixed 13649 13650 := r13649
private theorem h73_75 : Mixed 13634 13650 := mixed_join (b:=13649) h73_74 h74_75
private theorem h72_75 : Mixed 13633 13650 := mixed_join (b:=13634) h72_73 h73_75
private theorem h75_76 : Mixed 13650 13669 := g13649
private theorem h76_77 : Mixed 13669 13670 := r13669
private theorem h77_78 : Mixed 13670 13679 := g13669
private theorem h76_78 : Mixed 13669 13679 := mixed_join (b:=13670) h76_77 h77_78
private theorem h75_78 : Mixed 13650 13679 := mixed_join (b:=13669) h75_76 h76_78
private theorem h72_78 : Mixed 13633 13679 := mixed_join (b:=13650) h72_75 h75_78
private theorem h78_79 : Mixed 13679 13680 := r13679
private theorem h79_80 : Mixed 13680 13681 := g13679
private theorem h80_81 : Mixed 13681 13682 := r13681
private theorem h79_81 : Mixed 13680 13682 := mixed_join (b:=13681) h79_80 h80_81
private theorem h78_81 : Mixed 13679 13682 := mixed_join (b:=13680) h78_79 h79_81
private theorem h81_82 : Mixed 13682 13687 := g13681
private theorem h82_83 : Mixed 13687 13688 := r13687
private theorem h83_84 : Mixed 13688 13691 := g13687
private theorem h82_84 : Mixed 13687 13691 := mixed_join (b:=13688) h82_83 h83_84
private theorem h81_84 : Mixed 13682 13691 := mixed_join (b:=13687) h81_82 h82_84
private theorem h78_84 : Mixed 13679 13691 := mixed_join (b:=13682) h78_81 h81_84
private theorem h72_84 : Mixed 13633 13691 := mixed_join (b:=13679) h72_78 h78_84
private theorem h84_85 : Mixed 13691 13692 := r13691
private theorem h85_86 : Mixed 13692 13693 := g13691
private theorem h86_87 : Mixed 13693 13694 := r13693
private theorem h85_87 : Mixed 13692 13694 := mixed_join (b:=13693) h85_86 h86_87
private theorem h84_87 : Mixed 13691 13694 := mixed_join (b:=13692) h84_85 h85_87
private theorem h87_88 : Mixed 13694 13697 := g13693
private theorem h88_89 : Mixed 13697 13698 := r13697
private theorem h89_90 : Mixed 13698 13709 := g13697
private theorem h88_90 : Mixed 13697 13709 := mixed_join (b:=13698) h88_89 h89_90
private theorem h87_90 : Mixed 13694 13709 := mixed_join (b:=13697) h87_88 h88_90
private theorem h84_90 : Mixed 13691 13709 := mixed_join (b:=13694) h84_87 h87_90
private theorem h90_91 : Mixed 13709 13710 := r13709
private theorem h91_92 : Mixed 13710 13711 := g13709
private theorem h92_93 : Mixed 13711 13712 := r13711
private theorem h91_93 : Mixed 13710 13712 := mixed_join (b:=13711) h91_92 h92_93
private theorem h90_93 : Mixed 13709 13712 := mixed_join (b:=13710) h90_91 h91_93
private theorem h93_94 : Mixed 13712 13721 := g13711
private theorem h94_95 : Mixed 13721 13722 := r13721
private theorem h95_96 : Mixed 13722 13723 := g13721
private theorem h94_96 : Mixed 13721 13723 := mixed_join (b:=13722) h94_95 h95_96
private theorem h93_96 : Mixed 13712 13723 := mixed_join (b:=13721) h93_94 h94_96
private theorem h90_96 : Mixed 13709 13723 := mixed_join (b:=13712) h90_93 h93_96
private theorem h84_96 : Mixed 13691 13723 := mixed_join (b:=13709) h84_90 h90_96
private theorem h72_96 : Mixed 13633 13723 := mixed_join (b:=13691) h72_84 h84_96
private theorem h48_96 : Mixed 13499 13723 := mixed_join (b:=13633) h48_72 h72_96
private theorem h0_96 : Mixed 13259 13723 := mixed_join (b:=13499) h0_48 h48_96
public theorem rows : Mixed 13259 13723 := h0_96
end ButheNumeric.Rect.RectGroup034
