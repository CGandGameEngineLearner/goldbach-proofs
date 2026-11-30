module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup111
private theorem s51241x0_1 : Sum (candidate 51241) 1 183 379 := checked (by decide +kernel)
private theorem p51241x0_1 : Sum (page 51241) 0 32 18074 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51241x1_2 : Sum (page 51241) 32 32 (-14526) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51241x0_2 : Sum (page 51241) 0 64 3548 := join (a:=0) (n:=32) (m:=32) (z:=18074) (w:=(-14526)) p51241x0_1 p51241x1_2
private theorem p51241x2_3 : Sum (page 51241) 64 32 (-18470) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51241x3_4 : Sum (page 51241) 96 8 9054 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51241x2_4 : Sum (page 51241) 64 40 (-9416) := join (a:=64) (n:=32) (m:=8) (z:=(-18470)) (w:=9054) p51241x2_3 p51241x3_4
private theorem p51241x0_4 : Sum (page 51241) 0 104 (-5868) := join (a:=0) (n:=64) (m:=40) (z:=3548) (w:=(-9416)) p51241x0_2 p51241x2_4
private theorem r51241 : Mixed 51241 51242 := rect_one (certify (K:=183) (blocks:=104) (s:=379) (t:=(-5868)) (by decide +kernel) s51241x0_1 p51241x0_4 (by decide +kernel))
private theorem g51241 : Mixed 51242 51257 := from_sparse (skip_interval (n:=15) (w:=0x201202358106a02018400e02028100602) (by decide +kernel))
private theorem s51257x0_1 : Sum (candidate 51257) 1 183 486 := checked (by decide +kernel)
private theorem p51257x0_1 : Sum (page 51257) 0 32 17948 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51257x1_2 : Sum (page 51257) 32 32 (-14479) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51257x0_2 : Sum (page 51257) 0 64 3469 := join (a:=0) (n:=32) (m:=32) (z:=17948) (w:=(-14479)) p51257x0_1 p51257x1_2
private theorem p51257x2_3 : Sum (page 51257) 64 32 (-18492) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51257x3_4 : Sum (page 51257) 96 8 9048 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51257x2_4 : Sum (page 51257) 64 40 (-9444) := join (a:=64) (n:=32) (m:=8) (z:=(-18492)) (w:=9048) p51257x2_3 p51257x3_4
private theorem p51257x0_4 : Sum (page 51257) 0 104 (-5975) := join (a:=0) (n:=64) (m:=40) (z:=3469) (w:=(-9444)) p51257x0_2 p51257x2_4
private theorem r51257 : Mixed 51257 51258 := rect_one (certify (K:=183) (blocks:=104) (s:=486) (t:=(-5975)) (by decide +kernel) s51257x0_1 p51257x0_4 (by decide +kernel))
private theorem g51257 : Mixed 51258 51263 := from_sparse (skip_interval (n:=5) (w:=0x2018101a02) (by decide +kernel))
private theorem s51263x0_1 : Sum (candidate 51263) 1 183 513 := checked (by decide +kernel)
private theorem p51263x0_1 : Sum (page 51263) 0 32 17921 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51263x1_2 : Sum (page 51263) 32 32 (-14423) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51263x0_2 : Sum (page 51263) 0 64 3498 := join (a:=0) (n:=32) (m:=32) (z:=17921) (w:=(-14423)) p51263x0_1 p51263x1_2
private theorem p51263x2_3 : Sum (page 51263) 64 32 (-18532) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51263x3_4 : Sum (page 51263) 96 8 9032 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51263x2_4 : Sum (page 51263) 64 40 (-9500) := join (a:=64) (n:=32) (m:=8) (z:=(-18532)) (w:=9032) p51263x2_3 p51263x3_4
private theorem p51263x0_4 : Sum (page 51263) 0 104 (-6002) := join (a:=0) (n:=64) (m:=40) (z:=3498) (w:=(-9500)) p51263x0_2 p51263x2_4
private theorem r51263 : Mixed 51263 51264 := rect_one (certify (K:=183) (blocks:=104) (s:=513) (t:=(-6002)) (by decide +kernel) s51263x0_1 p51263x0_4 (by decide +kernel))
private theorem g51263 : Mixed 51264 51283 := from_sparse (skip_interval (n:=19) (w:=0x82610018085e040c809a608058094e04018080a40) (by decide +kernel))
private theorem s51283x0_1 : Sum (candidate 51283) 1 183 495 := checked (by decide +kernel)
private theorem p51283x0_1 : Sum (page 51283) 0 32 17948 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51283x1_2 : Sum (page 51283) 32 32 (-14496) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51283x0_2 : Sum (page 51283) 0 64 3452 := join (a:=0) (n:=32) (m:=32) (z:=17948) (w:=(-14496)) p51283x0_1 p51283x1_2
private theorem p51283x2_3 : Sum (page 51283) 64 32 (-18481) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51283x3_4 : Sum (page 51283) 96 8 9045 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51283x2_4 : Sum (page 51283) 64 40 (-9436) := join (a:=64) (n:=32) (m:=8) (z:=(-18481)) (w:=9045) p51283x2_3 p51283x3_4
private theorem p51283x0_4 : Sum (page 51283) 0 104 (-5984) := join (a:=0) (n:=64) (m:=40) (z:=3452) (w:=(-9436)) p51283x0_2 p51283x2_4
private theorem r51283 : Mixed 51283 51284 := rect_one (certify (K:=183) (blocks:=104) (s:=495) (t:=(-5984)) (by decide +kernel) s51283x0_1 p51283x0_4 (by decide +kernel))
private theorem g51283 : Mixed 51284 51287 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s51287x0_1 : Sum (candidate 51287) 1 183 482 := checked (by decide +kernel)
private theorem p51287x0_1 : Sum (page 51287) 0 32 17989 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51287x1_2 : Sum (page 51287) 32 32 (-14489) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51287x0_2 : Sum (page 51287) 0 64 3500 := join (a:=0) (n:=32) (m:=32) (z:=17989) (w:=(-14489)) p51287x0_1 p51287x1_2
private theorem p51287x2_3 : Sum (page 51287) 64 32 (-18515) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51287x3_4 : Sum (page 51287) 96 8 9044 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51287x2_4 : Sum (page 51287) 64 40 (-9471) := join (a:=64) (n:=32) (m:=8) (z:=(-18515)) (w:=9044) p51287x2_3 p51287x3_4
private theorem p51287x0_4 : Sum (page 51287) 0 104 (-5971) := join (a:=0) (n:=64) (m:=40) (z:=3500) (w:=(-9471)) p51287x0_2 p51287x2_4
private theorem r51287 : Mixed 51287 51288 := rect_one (certify (K:=183) (blocks:=104) (s:=482) (t:=(-5971)) (by decide +kernel) s51287x0_1 p51287x0_4 (by decide +kernel))
private theorem g51287 : Mixed 51288 51307 := from_sparse (skip_interval (n:=19) (w:=0x80a08018087a04158080620028081604048080e08) (by decide +kernel))
private theorem s51307x0_1 : Sum (candidate 51307) 1 183 477 := checked (by decide +kernel)
private theorem p51307x0_1 : Sum (page 51307) 0 32 17919 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51307x1_2 : Sum (page 51307) 32 32 (-14420) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51307x0_2 : Sum (page 51307) 0 64 3499 := join (a:=0) (n:=32) (m:=32) (z:=17919) (w:=(-14420)) p51307x0_1 p51307x1_2
private theorem p51307x2_3 : Sum (page 51307) 64 32 (-18517) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51307x3_4 : Sum (page 51307) 96 8 9052 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51307x2_4 : Sum (page 51307) 64 40 (-9465) := join (a:=64) (n:=32) (m:=8) (z:=(-18517)) (w:=9052) p51307x2_3 p51307x3_4
private theorem p51307x0_4 : Sum (page 51307) 0 104 (-5966) := join (a:=0) (n:=64) (m:=40) (z:=3499) (w:=(-9465)) p51307x0_2 p51307x2_4
private theorem r51307 : Mixed 51307 51308 := rect_one (certify (K:=183) (blocks:=104) (s:=477) (t:=(-5966)) (by decide +kernel) s51307x0_1 p51307x0_4 (by decide +kernel))
private theorem g51307 : Mixed 51308 51329 := from_sparse (skip_interval (n:=21) (w:=0x800d8083204088080608098080e0401808c210068081204) (by decide +kernel))
private theorem s51329x0_1 : Sum (candidate 51329) 1 182 457 := checked (by decide +kernel)
private theorem p51329x0_1 : Sum (page 51329) 0 32 17953 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51329x1_2 : Sum (page 51329) 32 32 (-14452) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51329x0_2 : Sum (page 51329) 0 64 3501 := join (a:=0) (n:=32) (m:=32) (z:=17953) (w:=(-14452)) p51329x0_1 p51329x1_2
private theorem p51329x2_3 : Sum (page 51329) 64 32 (-18485) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51329x3_4 : Sum (page 51329) 96 8 9068 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51329x2_4 : Sum (page 51329) 64 40 (-9417) := join (a:=64) (n:=32) (m:=8) (z:=(-18485)) (w:=9068) p51329x2_3 p51329x3_4
private theorem p51329x0_4 : Sum (page 51329) 0 104 (-5916) := join (a:=0) (n:=64) (m:=40) (z:=3501) (w:=(-9417)) p51329x0_2 p51329x2_4
private theorem r51329 : Mixed 51329 51330 := rect_one (certify (K:=182) (blocks:=104) (s:=457) (t:=(-5916)) (by decide +kernel) s51329x0_1 p51329x0_4 (by decide +kernel))
private theorem g51329 : Mixed 51330 51341 := from_sparse (skip_interval (n:=11) (w:=0x100602058200a02018100e02) (by decide +kernel))
private theorem s51341x0_1 : Sum (candidate 51341) 1 182 505 := checked (by decide +kernel)
private theorem p51341x0_1 : Sum (page 51341) 0 32 17948 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51341x1_2 : Sum (page 51341) 32 32 (-14520) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51341x0_2 : Sum (page 51341) 0 64 3428 := join (a:=0) (n:=32) (m:=32) (z:=17948) (w:=(-14520)) p51341x0_1 p51341x1_2
private theorem p51341x2_3 : Sum (page 51341) 64 32 (-18461) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51341x3_4 : Sum (page 51341) 96 8 9069 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51341x2_4 : Sum (page 51341) 64 40 (-9392) := join (a:=64) (n:=32) (m:=8) (z:=(-18461)) (w:=9069) p51341x2_3 p51341x3_4
private theorem p51341x0_4 : Sum (page 51341) 0 104 (-5964) := join (a:=0) (n:=64) (m:=40) (z:=3428) (w:=(-9392)) p51341x0_2 p51341x2_4
private theorem r51341 : Mixed 51341 51342 := rect_one (certify (K:=182) (blocks:=104) (s:=505) (t:=(-5964)) (by decide +kernel) s51341x0_1 p51341x0_4 (by decide +kernel))
private theorem g51341 : Mixed 51342 51343 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s51343x0_1 : Sum (candidate 51343) 1 182 497 := checked (by decide +kernel)
private theorem p51343x0_1 : Sum (page 51343) 0 32 17939 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51343x1_2 : Sum (page 51343) 32 32 (-14522) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51343x0_2 : Sum (page 51343) 0 64 3417 := join (a:=0) (n:=32) (m:=32) (z:=17939) (w:=(-14522)) p51343x0_1 p51343x1_2
private theorem p51343x2_3 : Sum (page 51343) 64 32 (-18443) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51343x3_4 : Sum (page 51343) 96 8 9070 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51343x2_4 : Sum (page 51343) 64 40 (-9373) := join (a:=64) (n:=32) (m:=8) (z:=(-18443)) (w:=9070) p51343x2_3 p51343x3_4
private theorem p51343x0_4 : Sum (page 51343) 0 104 (-5956) := join (a:=0) (n:=64) (m:=40) (z:=3417) (w:=(-9373)) p51343x0_2 p51343x2_4
private theorem r51343 : Mixed 51343 51344 := rect_one (certify (K:=182) (blocks:=104) (s:=497) (t:=(-5956)) (by decide +kernel) s51343x0_1 p51343x0_4 (by decide +kernel))
private theorem g51343 : Mixed 51344 51347 := from_sparse (skip_interval (n:=3) (w:=0x81210) (by decide +kernel))
private theorem s51347x0_1 : Sum (candidate 51347) 1 182 463 := checked (by decide +kernel)
private theorem p51347x0_1 : Sum (page 51347) 0 32 17950 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51347x1_2 : Sum (page 51347) 32 32 (-14512) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51347x0_2 : Sum (page 51347) 0 64 3438 := join (a:=0) (n:=32) (m:=32) (z:=17950) (w:=(-14512)) p51347x0_1 p51347x1_2
private theorem p51347x2_3 : Sum (page 51347) 64 32 (-18445) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51347x3_4 : Sum (page 51347) 96 8 9085 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51347x2_4 : Sum (page 51347) 64 40 (-9360) := join (a:=64) (n:=32) (m:=8) (z:=(-18445)) (w:=9085) p51347x2_3 p51347x3_4
private theorem p51347x0_4 : Sum (page 51347) 0 104 (-5922) := join (a:=0) (n:=64) (m:=40) (z:=3438) (w:=(-9360)) p51347x0_2 p51347x2_4
private theorem r51347 : Mixed 51347 51348 := rect_one (certify (K:=182) (blocks:=104) (s:=463) (t:=(-5922)) (by decide +kernel) s51347x0_1 p51347x0_4 (by decide +kernel))
private theorem g51347 : Mixed 51348 51349 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s51349x0_1 : Sum (candidate 51349) 1 182 490 := checked (by decide +kernel)
private theorem p51349x0_1 : Sum (page 51349) 0 32 17934 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51349x1_2 : Sum (page 51349) 32 32 (-14522) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51349x0_2 : Sum (page 51349) 0 64 3412 := join (a:=0) (n:=32) (m:=32) (z:=17934) (w:=(-14522)) p51349x0_1 p51349x1_2
private theorem p51349x2_3 : Sum (page 51349) 64 32 (-18445) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51349x3_4 : Sum (page 51349) 96 8 9084 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51349x2_4 : Sum (page 51349) 64 40 (-9361) := join (a:=64) (n:=32) (m:=8) (z:=(-18445)) (w:=9084) p51349x2_3 p51349x3_4
private theorem p51349x0_4 : Sum (page 51349) 0 104 (-5949) := join (a:=0) (n:=64) (m:=40) (z:=3412) (w:=(-9361)) p51349x0_2 p51349x2_4
private theorem r51349 : Mixed 51349 51350 := rect_one (certify (K:=182) (blocks:=104) (s:=490) (t:=(-5949)) (by decide +kernel) s51349x0_1 p51349x0_4 (by decide +kernel))
private theorem g51349 : Mixed 51350 51361 := from_sparse (skip_interval (n:=11) (w:=0x800e02018100a022c8200602) (by decide +kernel))
private theorem s51361x0_1 : Sum (candidate 51361) 1 182 451 := checked (by decide +kernel)
private theorem p51361x0_1 : Sum (page 51361) 0 32 17896 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51361x1_2 : Sum (page 51361) 32 32 (-14447) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51361x0_2 : Sum (page 51361) 0 64 3449 := join (a:=0) (n:=32) (m:=32) (z:=17896) (w:=(-14447)) p51361x0_1 p51361x1_2
private theorem p51361x2_3 : Sum (page 51361) 64 32 (-18425) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51361x3_4 : Sum (page 51361) 96 8 9066 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51361x2_4 : Sum (page 51361) 64 40 (-9359) := join (a:=64) (n:=32) (m:=8) (z:=(-18425)) (w:=9066) p51361x2_3 p51361x3_4
private theorem p51361x0_4 : Sum (page 51361) 0 104 (-5910) := join (a:=0) (n:=64) (m:=40) (z:=3449) (w:=(-9359)) p51361x0_2 p51361x2_4
private theorem r51361 : Mixed 51361 51362 := rect_one (certify (K:=182) (blocks:=104) (s:=451) (t:=(-5910)) (by decide +kernel) s51361x0_1 p51361x0_4 (by decide +kernel))
private theorem g51361 : Mixed 51362 51383 := from_sparse (skip_interval (n:=21) (w:=0x20d8117e02298400602038105e02018203e02028101202) (by decide +kernel))
private theorem s51383x0_1 : Sum (candidate 51383) 1 182 397 := checked (by decide +kernel)
private theorem p51383x0_1 : Sum (page 51383) 0 32 17991 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51383x1_2 : Sum (page 51383) 32 32 (-14488) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51383x0_2 : Sum (page 51383) 0 64 3503 := join (a:=0) (n:=32) (m:=32) (z:=17991) (w:=(-14488)) p51383x0_1 p51383x1_2
private theorem p51383x2_3 : Sum (page 51383) 64 32 (-18420) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51383x3_4 : Sum (page 51383) 96 8 9061 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51383x2_4 : Sum (page 51383) 64 40 (-9359) := join (a:=64) (n:=32) (m:=8) (z:=(-18420)) (w:=9061) p51383x2_3 p51383x3_4
private theorem p51383x0_4 : Sum (page 51383) 0 104 (-5856) := join (a:=0) (n:=64) (m:=40) (z:=3503) (w:=(-9359)) p51383x0_2 p51383x2_4
private theorem r51383 : Mixed 51383 51384 := rect_one (certify (K:=182) (blocks:=104) (s:=397) (t:=(-5856)) (by decide +kernel) s51383x0_1 p51383x0_4 (by decide +kernel))
private theorem g51383 : Mixed 51384 51407 := from_sparse (skip_interval (n:=23) (w:=0x8060405808620804808ce04028080640088081a04018080a08) (by decide +kernel))
private theorem s51407x0_1 : Sum (candidate 51407) 1 182 434 := checked (by decide +kernel)
private theorem p51407x0_1 : Sum (page 51407) 0 32 17846 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51407x1_2 : Sum (page 51407) 32 32 (-14406) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51407x0_2 : Sum (page 51407) 0 64 3440 := join (a:=0) (n:=32) (m:=32) (z:=17846) (w:=(-14406)) p51407x0_1 p51407x1_2
private theorem p51407x2_3 : Sum (page 51407) 64 32 (-18367) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51407x3_4 : Sum (page 51407) 96 8 9034 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51407x2_4 : Sum (page 51407) 64 40 (-9333) := join (a:=64) (n:=32) (m:=8) (z:=(-18367)) (w:=9034) p51407x2_3 p51407x3_4
private theorem p51407x0_4 : Sum (page 51407) 0 104 (-5893) := join (a:=0) (n:=64) (m:=40) (z:=3440) (w:=(-9333)) p51407x0_2 p51407x2_4
private theorem r51407 : Mixed 51407 51408 := rect_one (certify (K:=182) (blocks:=104) (s:=434) (t:=(-5893)) (by decide +kernel) s51407x0_1 p51407x0_4 (by decide +kernel))
private theorem g51407 : Mixed 51408 51413 := from_sparse (skip_interval (n:=5) (w:=0x401808ca10) (by decide +kernel))
private theorem s51413x0_1 : Sum (candidate 51413) 1 182 376 := checked (by decide +kernel)
private theorem p51413x0_1 : Sum (page 51413) 0 32 17900 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51413x1_2 : Sum (page 51413) 32 32 (-14393) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51413x0_2 : Sum (page 51413) 0 64 3507 := join (a:=0) (n:=32) (m:=32) (z:=17900) (w:=(-14393)) p51413x0_1 p51413x1_2
private theorem p51413x2_3 : Sum (page 51413) 64 32 (-18366) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51413x3_4 : Sum (page 51413) 96 8 9024 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51413x2_4 : Sum (page 51413) 64 40 (-9342) := join (a:=64) (n:=32) (m:=8) (z:=(-18366)) (w:=9024) p51413x2_3 p51413x3_4
private theorem p51413x0_4 : Sum (page 51413) 0 104 (-5835) := join (a:=0) (n:=64) (m:=40) (z:=3507) (w:=(-9342)) p51413x0_2 p51413x2_4
private theorem r51413 : Mixed 51413 51414 := rect_one (certify (K:=182) (blocks:=104) (s:=376) (t:=(-5835)) (by decide +kernel) s51413x0_1 p51413x0_4 (by decide +kernel))
private theorem g51413 : Mixed 51414 51419 := from_sparse (skip_interval (n:=5) (w:=0x2048200a02) (by decide +kernel))
private theorem s51419x0_1 : Sum (candidate 51419) 1 182 389 := checked (by decide +kernel)
private theorem p51419x0_1 : Sum (page 51419) 0 32 17981 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51419x1_2 : Sum (page 51419) 32 32 (-14435) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51419x0_2 : Sum (page 51419) 0 64 3546 := join (a:=0) (n:=32) (m:=32) (z:=17981) (w:=(-14435)) p51419x0_1 p51419x1_2
private theorem p51419x2_3 : Sum (page 51419) 64 32 (-18409) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51419x3_4 : Sum (page 51419) 96 8 9015 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51419x2_4 : Sum (page 51419) 64 40 (-9394) := join (a:=64) (n:=32) (m:=8) (z:=(-18409)) (w:=9015) p51419x2_3 p51419x3_4
private theorem p51419x0_4 : Sum (page 51419) 0 104 (-5848) := join (a:=0) (n:=64) (m:=40) (z:=3546) (w:=(-9394)) p51419x0_2 p51419x2_4
private theorem r51419 : Mixed 51419 51420 := rect_one (certify (K:=182) (blocks:=104) (s:=389) (t:=(-5848)) (by decide +kernel) s51419x0_1 p51419x0_4 (by decide +kernel))
private theorem g51419 : Mixed 51420 51421 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s51421x0_1 : Sum (candidate 51421) 1 182 375 := checked (by decide +kernel)
private theorem p51421x0_1 : Sum (page 51421) 0 32 17975 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51421x1_2 : Sum (page 51421) 32 32 (-14427) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51421x0_2 : Sum (page 51421) 0 64 3548 := join (a:=0) (n:=32) (m:=32) (z:=17975) (w:=(-14427)) p51421x0_1 p51421x1_2
private theorem p51421x2_3 : Sum (page 51421) 64 32 (-18398) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51421x3_4 : Sum (page 51421) 96 8 9016 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51421x2_4 : Sum (page 51421) 64 40 (-9382) := join (a:=64) (n:=32) (m:=8) (z:=(-18398)) (w:=9016) p51421x2_3 p51421x3_4
private theorem p51421x0_4 : Sum (page 51421) 0 104 (-5834) := join (a:=0) (n:=64) (m:=40) (z:=3548) (w:=(-9382)) p51421x0_2 p51421x2_4
private theorem r51421 : Mixed 51421 51422 := rect_one (certify (K:=182) (blocks:=104) (s:=375) (t:=(-5834)) (by decide +kernel) s51421x0_1 p51421x0_4 (by decide +kernel))
private theorem g51421 : Mixed 51422 51427 := from_sparse (skip_interval (n:=5) (w:=0x20c8800602) (by decide +kernel))
private theorem s51427x0_1 : Sum (candidate 51427) 1 182 356 := checked (by decide +kernel)
private theorem p51427x0_1 : Sum (page 51427) 0 32 17953 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51427x1_2 : Sum (page 51427) 32 32 (-14436) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51427x0_2 : Sum (page 51427) 0 64 3517 := join (a:=0) (n:=32) (m:=32) (z:=17953) (w:=(-14436)) p51427x0_1 p51427x1_2
private theorem p51427x2_3 : Sum (page 51427) 64 32 (-18351) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51427x3_4 : Sum (page 51427) 96 8 9019 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51427x2_4 : Sum (page 51427) 64 40 (-9332) := join (a:=64) (n:=32) (m:=8) (z:=(-18351)) (w:=9019) p51427x2_3 p51427x3_4
private theorem p51427x0_4 : Sum (page 51427) 0 104 (-5815) := join (a:=0) (n:=64) (m:=40) (z:=3517) (w:=(-9332)) p51427x0_2 p51427x2_4
private theorem r51427 : Mixed 51427 51428 := rect_one (certify (K:=182) (blocks:=104) (s:=356) (t:=(-5815)) (by decide +kernel) s51427x0_1 p51427x0_4 (by decide +kernel))
private theorem g51427 : Mixed 51428 51431 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s51431x0_1 : Sum (candidate 51431) 1 182 333 := checked (by decide +kernel)
private theorem p51431x0_1 : Sum (page 51431) 0 32 17869 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51431x1_2 : Sum (page 51431) 32 32 (-14352) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51431x0_2 : Sum (page 51431) 0 64 3517 := join (a:=0) (n:=32) (m:=32) (z:=17869) (w:=(-14352)) p51431x0_1 p51431x1_2
private theorem p51431x2_3 : Sum (page 51431) 64 32 (-18336) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51431x3_4 : Sum (page 51431) 96 8 9027 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51431x2_4 : Sum (page 51431) 64 40 (-9309) := join (a:=64) (n:=32) (m:=8) (z:=(-18336)) (w:=9027) p51431x2_3 p51431x3_4
private theorem p51431x0_4 : Sum (page 51431) 0 104 (-5792) := join (a:=0) (n:=64) (m:=40) (z:=3517) (w:=(-9309)) p51431x0_2 p51431x2_4
private theorem r51431 : Mixed 51431 51432 := rect_one (certify (K:=182) (blocks:=104) (s:=333) (t:=(-5792)) (by decide +kernel) s51431x0_1 p51431x0_4 (by decide +kernel))
private theorem g51431 : Mixed 51432 51437 := from_sparse (skip_interval (n:=5) (w:=0x4288082608) (by decide +kernel))
private theorem s51437x0_1 : Sum (candidate 51437) 1 182 380 := checked (by decide +kernel)
private theorem p51437x0_1 : Sum (page 51437) 0 32 17888 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51437x1_2 : Sum (page 51437) 32 32 (-14404) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51437x0_2 : Sum (page 51437) 0 64 3484 := join (a:=0) (n:=32) (m:=32) (z:=17888) (w:=(-14404)) p51437x0_1 p51437x1_2
private theorem p51437x2_3 : Sum (page 51437) 64 32 (-18363) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51437x3_4 : Sum (page 51437) 96 8 9040 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51437x2_4 : Sum (page 51437) 64 40 (-9323) := join (a:=64) (n:=32) (m:=8) (z:=(-18363)) (w:=9040) p51437x2_3 p51437x3_4
private theorem p51437x0_4 : Sum (page 51437) 0 104 (-5839) := join (a:=0) (n:=64) (m:=40) (z:=3484) (w:=(-9323)) p51437x0_2 p51437x2_4
private theorem r51437 : Mixed 51437 51438 := rect_one (certify (K:=182) (blocks:=104) (s:=380) (t:=(-5839)) (by decide +kernel) s51437x0_1 p51437x0_4 (by decide +kernel))
private theorem g51437 : Mixed 51438 51439 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s51439x0_1 : Sum (candidate 51439) 1 182 378 := checked (by decide +kernel)
private theorem p51439x0_1 : Sum (page 51439) 0 32 17915 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51439x1_2 : Sum (page 51439) 32 32 (-14418) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51439x0_2 : Sum (page 51439) 0 64 3497 := join (a:=0) (n:=32) (m:=32) (z:=17915) (w:=(-14418)) p51439x0_1 p51439x1_2
private theorem p51439x2_3 : Sum (page 51439) 64 32 (-18368) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51439x3_4 : Sum (page 51439) 96 8 9034 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51439x2_4 : Sum (page 51439) 64 40 (-9334) := join (a:=64) (n:=32) (m:=8) (z:=(-18368)) (w:=9034) p51439x2_3 p51439x3_4
private theorem p51439x0_4 : Sum (page 51439) 0 104 (-5837) := join (a:=0) (n:=64) (m:=40) (z:=3497) (w:=(-9334)) p51439x0_2 p51439x2_4
private theorem r51439 : Mixed 51439 51440 := rect_one (certify (K:=182) (blocks:=104) (s:=378) (t:=(-5837)) (by decide +kernel) s51439x0_1 p51439x0_4 (by decide +kernel))
private theorem g51439 : Mixed 51440 51449 := from_sparse (skip_interval (n:=9) (w:=0x8018080a04038080610) (by decide +kernel))
private theorem s51449x0_1 : Sum (candidate 51449) 1 182 407 := checked (by decide +kernel)
private theorem p51449x0_1 : Sum (page 51449) 0 32 17874 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51449x1_2 : Sum (page 51449) 32 32 (-14395) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51449x0_2 : Sum (page 51449) 0 64 3479 := join (a:=0) (n:=32) (m:=32) (z:=17874) (w:=(-14395)) p51449x0_1 p51449x1_2
private theorem p51449x2_3 : Sum (page 51449) 64 32 (-18351) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51449x3_4 : Sum (page 51449) 96 8 9006 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51449x2_4 : Sum (page 51449) 64 40 (-9345) := join (a:=64) (n:=32) (m:=8) (z:=(-18351)) (w:=9006) p51449x2_3 p51449x3_4
private theorem p51449x0_4 : Sum (page 51449) 0 104 (-5866) := join (a:=0) (n:=64) (m:=40) (z:=3479) (w:=(-9345)) p51449x0_2 p51449x2_4
private theorem r51449 : Mixed 51449 51450 := rect_one (certify (K:=182) (blocks:=104) (s:=407) (t:=(-5866)) (by decide +kernel) s51449x0_1 p51449x0_4 (by decide +kernel))
private theorem g51449 : Mixed 51450 51461 := from_sparse (skip_interval (n:=11) (w:=0x10060203b240a02048102e02) (by decide +kernel))
private theorem s51461x0_1 : Sum (candidate 51461) 1 182 415 := checked (by decide +kernel)
private theorem p51461x0_1 : Sum (page 51461) 0 32 17863 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51461x1_2 : Sum (page 51461) 32 32 (-14377) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51461x0_2 : Sum (page 51461) 0 64 3486 := join (a:=0) (n:=32) (m:=32) (z:=17863) (w:=(-14377)) p51461x0_1 p51461x1_2
private theorem p51461x2_3 : Sum (page 51461) 64 32 (-18360) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51461x3_4 : Sum (page 51461) 96 8 9000 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51461x2_4 : Sum (page 51461) 64 40 (-9360) := join (a:=64) (n:=32) (m:=8) (z:=(-18360)) (w:=9000) p51461x2_3 p51461x3_4
private theorem p51461x0_4 : Sum (page 51461) 0 104 (-5874) := join (a:=0) (n:=64) (m:=40) (z:=3486) (w:=(-9360)) p51461x0_2 p51461x2_4
private theorem r51461 : Mixed 51461 51462 := rect_one (certify (K:=182) (blocks:=104) (s:=415) (t:=(-5874)) (by decide +kernel) s51461x0_1 p51461x0_4 (by decide +kernel))
private theorem g51461 : Mixed 51462 51473 := from_sparse (skip_interval (n:=11) (w:=0x401202058101a02018206a02) (by decide +kernel))
private theorem s51473x0_1 : Sum (candidate 51473) 1 182 385 := checked (by decide +kernel)
private theorem p51473x0_1 : Sum (page 51473) 0 32 17883 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51473x1_2 : Sum (page 51473) 32 32 (-14430) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51473x0_2 : Sum (page 51473) 0 64 3453 := join (a:=0) (n:=32) (m:=32) (z:=17883) (w:=(-14430)) p51473x0_1 p51473x1_2
private theorem p51473x2_3 : Sum (page 51473) 64 32 (-18324) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51473x3_4 : Sum (page 51473) 96 8 9027 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51473x2_4 : Sum (page 51473) 64 40 (-9297) := join (a:=64) (n:=32) (m:=8) (z:=(-18324)) (w:=9027) p51473x2_3 p51473x3_4
private theorem p51473x0_4 : Sum (page 51473) 0 104 (-5844) := join (a:=0) (n:=64) (m:=40) (z:=3453) (w:=(-9297)) p51473x0_2 p51473x2_4
private theorem r51473 : Mixed 51473 51474 := rect_one (certify (K:=182) (blocks:=104) (s:=385) (t:=(-5844)) (by decide +kernel) s51473x0_1 p51473x0_4 (by decide +kernel))
private theorem g51473 : Mixed 51474 51479 := from_sparse (skip_interval (n:=5) (w:=0x2018103202) (by decide +kernel))
private theorem s51479x0_1 : Sum (candidate 51479) 1 182 395 := checked (by decide +kernel)
private theorem p51479x0_1 : Sum (page 51479) 0 32 17910 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51479x1_2 : Sum (page 51479) 32 32 (-14426) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51479x0_2 : Sum (page 51479) 0 64 3484 := join (a:=0) (n:=32) (m:=32) (z:=17910) (w:=(-14426)) p51479x0_1 p51479x1_2
private theorem p51479x2_3 : Sum (page 51479) 64 32 (-18362) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51479x3_4 : Sum (page 51479) 96 8 9024 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51479x2_4 : Sum (page 51479) 64 40 (-9338) := join (a:=64) (n:=32) (m:=8) (z:=(-18362)) (w:=9024) p51479x2_3 p51479x3_4
private theorem p51479x0_4 : Sum (page 51479) 0 104 (-5854) := join (a:=0) (n:=64) (m:=40) (z:=3484) (w:=(-9338)) p51479x0_2 p51479x2_4
private theorem r51479 : Mixed 51479 51480 := rect_one (certify (K:=182) (blocks:=104) (s:=395) (t:=(-5854)) (by decide +kernel) s51479x0_1 p51479x0_4 (by decide +kernel))
private theorem g51479 : Mixed 51480 51481 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s51481x0_1 : Sum (candidate 51481) 1 182 383 := checked (by decide +kernel)
private theorem p51481x0_1 : Sum (page 51481) 0 32 17909 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51481x1_2 : Sum (page 51481) 32 32 (-14416) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51481x0_2 : Sum (page 51481) 0 64 3493 := join (a:=0) (n:=32) (m:=32) (z:=17909) (w:=(-14416)) p51481x0_1 p51481x1_2
private theorem p51481x2_3 : Sum (page 51481) 64 32 (-18353) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51481x3_4 : Sum (page 51481) 96 8 9018 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51481x2_4 : Sum (page 51481) 64 40 (-9335) := join (a:=64) (n:=32) (m:=8) (z:=(-18353)) (w:=9018) p51481x2_3 p51481x3_4
private theorem p51481x0_4 : Sum (page 51481) 0 104 (-5842) := join (a:=0) (n:=64) (m:=40) (z:=3493) (w:=(-9335)) p51481x0_2 p51481x2_4
private theorem r51481 : Mixed 51481 51482 := rect_one (certify (K:=182) (blocks:=104) (s:=383) (t:=(-5842)) (by decide +kernel) s51481x0_1 p51481x0_4 (by decide +kernel))
private theorem g51481 : Mixed 51482 51487 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s51487x0_1 : Sum (candidate 51487) 1 182 367 := checked (by decide +kernel)
private theorem p51487x0_1 : Sum (page 51487) 0 32 17880 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51487x1_2 : Sum (page 51487) 32 32 (-14400) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51487x0_2 : Sum (page 51487) 0 64 3480 := join (a:=0) (n:=32) (m:=32) (z:=17880) (w:=(-14400)) p51487x0_1 p51487x1_2
private theorem p51487x2_3 : Sum (page 51487) 64 32 (-18318) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51487x3_4 : Sum (page 51487) 96 8 9012 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51487x2_4 : Sum (page 51487) 64 40 (-9306) := join (a:=64) (n:=32) (m:=8) (z:=(-18318)) (w:=9012) p51487x2_3 p51487x3_4
private theorem p51487x0_4 : Sum (page 51487) 0 104 (-5826) := join (a:=0) (n:=64) (m:=40) (z:=3480) (w:=(-9306)) p51487x0_2 p51487x2_4
private theorem r51487 : Mixed 51487 51488 := rect_one (certify (K:=182) (blocks:=104) (s:=367) (t:=(-5826)) (by decide +kernel) s51487x0_1 p51487x0_4 (by decide +kernel))
private theorem g51487 : Mixed 51488 51503 := from_sparse (skip_interval (n:=15) (w:=0x80604188082e08018081a04058083620) (by decide +kernel))
private theorem s51503x0_1 : Sum (candidate 51503) 1 182 478 := checked (by decide +kernel)
private theorem p51503x0_1 : Sum (page 51503) 0 32 17868 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51503x1_2 : Sum (page 51503) 32 32 (-14456) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51503x0_2 : Sum (page 51503) 0 64 3412 := join (a:=0) (n:=32) (m:=32) (z:=17868) (w:=(-14456)) p51503x0_1 p51503x1_2
private theorem p51503x2_3 : Sum (page 51503) 64 32 (-18360) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51503x3_4 : Sum (page 51503) 96 8 9011 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51503x2_4 : Sum (page 51503) 64 40 (-9349) := join (a:=64) (n:=32) (m:=8) (z:=(-18360)) (w:=9011) p51503x2_3 p51503x3_4
private theorem p51503x0_4 : Sum (page 51503) 0 104 (-5937) := join (a:=0) (n:=64) (m:=40) (z:=3412) (w:=(-9349)) p51503x0_2 p51503x2_4
private theorem r51503 : Mixed 51503 51504 := rect_one (certify (K:=182) (blocks:=104) (s:=478) (t:=(-5937)) (by decide +kernel) s51503x0_1 p51503x0_4 (by decide +kernel))
private theorem g51503 : Mixed 51504 51511 := from_sparse (skip_interval (n:=7) (w:=0x82604048080a10) (by decide +kernel))
private theorem s51511x0_1 : Sum (candidate 51511) 1 182 451 := checked (by decide +kernel)
private theorem p51511x0_1 : Sum (page 51511) 0 32 17898 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51511x1_2 : Sum (page 51511) 32 32 (-14436) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51511x0_2 : Sum (page 51511) 0 64 3462 := join (a:=0) (n:=32) (m:=32) (z:=17898) (w:=(-14436)) p51511x0_1 p51511x1_2
private theorem p51511x2_3 : Sum (page 51511) 64 32 (-18381) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51511x3_4 : Sum (page 51511) 96 8 9009 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51511x2_4 : Sum (page 51511) 64 40 (-9372) := join (a:=64) (n:=32) (m:=8) (z:=(-18381)) (w:=9009) p51511x2_3 p51511x3_4
private theorem p51511x0_4 : Sum (page 51511) 0 104 (-5910) := join (a:=0) (n:=64) (m:=40) (z:=3462) (w:=(-9372)) p51511x0_2 p51511x2_4
private theorem r51511 : Mixed 51511 51512 := rect_one (certify (K:=182) (blocks:=104) (s:=451) (t:=(-5910)) (by decide +kernel) s51511x0_1 p51511x0_4 (by decide +kernel))
private theorem g51511 : Mixed 51512 51517 := from_sparse (skip_interval (n:=5) (w:=0x4028080608) (by decide +kernel))
private theorem s51517x0_1 : Sum (candidate 51517) 1 182 435 := checked (by decide +kernel)
private theorem p51517x0_1 : Sum (page 51517) 0 32 17905 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51517x1_2 : Sum (page 51517) 32 32 (-14432) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51517x0_2 : Sum (page 51517) 0 64 3473 := join (a:=0) (n:=32) (m:=32) (z:=17905) (w:=(-14432)) p51517x0_1 p51517x1_2
private theorem p51517x2_3 : Sum (page 51517) 64 32 (-18370) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51517x3_4 : Sum (page 51517) 96 8 9003 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51517x2_4 : Sum (page 51517) 64 40 (-9367) := join (a:=64) (n:=32) (m:=8) (z:=(-18370)) (w:=9003) p51517x2_3 p51517x3_4
private theorem p51517x0_4 : Sum (page 51517) 0 104 (-5894) := join (a:=0) (n:=64) (m:=40) (z:=3473) (w:=(-9367)) p51517x0_2 p51517x2_4
private theorem r51517 : Mixed 51517 51518 := rect_one (certify (K:=182) (blocks:=104) (s:=435) (t:=(-5894)) (by decide +kernel) s51517x0_1 p51517x0_4 (by decide +kernel))
private theorem g51517 : Mixed 51518 51521 := from_sparse (skip_interval (n:=3) (w:=0x1000602) (by decide +kernel))
private theorem s51521x0_1 : Sum (candidate 51521) 1 182 445 := checked (by decide +kernel)
private theorem p51521x0_1 : Sum (page 51521) 0 32 17898 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51521x1_2 : Sum (page 51521) 32 32 (-14436) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51521x0_2 : Sum (page 51521) 0 64 3462 := join (a:=0) (n:=32) (m:=32) (z:=17898) (w:=(-14436)) p51521x0_1 p51521x1_2
private theorem p51521x2_3 : Sum (page 51521) 64 32 (-18371) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51521x3_4 : Sum (page 51521) 96 8 9005 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51521x2_4 : Sum (page 51521) 64 40 (-9366) := join (a:=64) (n:=32) (m:=8) (z:=(-18371)) (w:=9005) p51521x2_3 p51521x3_4
private theorem p51521x0_4 : Sum (page 51521) 0 104 (-5904) := join (a:=0) (n:=64) (m:=40) (z:=3462) (w:=(-9366)) p51521x0_2 p51521x2_4
private theorem r51521 : Mixed 51521 51522 := rect_one (certify (K:=182) (blocks:=104) (s:=445) (t:=(-5904)) (by decide +kernel) s51521x0_1 p51521x0_4 (by decide +kernel))
private theorem g51521 : Mixed 51522 51529 := from_sparse (skip_interval (n:=7) (w:=0x200e02048108602) (by decide +kernel))
private theorem s51529x0_1 : Sum (candidate 51529) 1 182 456 := checked (by decide +kernel)
private theorem p51529x0_1 : Sum (page 51529) 0 32 17855 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51529x1_2 : Sum (page 51529) 32 32 (-14426) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51529x0_2 : Sum (page 51529) 0 64 3429 := join (a:=0) (n:=32) (m:=32) (z:=17855) (w:=(-14426)) p51529x0_1 p51529x1_2
private theorem p51529x2_3 : Sum (page 51529) 64 32 (-18349) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51529x3_4 : Sum (page 51529) 96 8 9005 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51529x2_4 : Sum (page 51529) 64 40 (-9344) := join (a:=64) (n:=32) (m:=8) (z:=(-18349)) (w:=9005) p51529x2_3 p51529x3_4
private theorem p51529x0_4 : Sum (page 51529) 0 104 (-5915) := join (a:=0) (n:=64) (m:=40) (z:=3429) (w:=(-9344)) p51529x0_2 p51529x2_4
private theorem r51529 : Mixed 51529 51530 := rect_one (certify (K:=182) (blocks:=104) (s:=456) (t:=(-5915)) (by decide +kernel) s51529x0_1 p51529x0_4 (by decide +kernel))
private theorem g51529 : Mixed 51530 51539 := from_sparse (skip_interval (n:=9) (w:=0x2018400a020e8100602) (by decide +kernel))
private theorem s51539x0_1 : Sum (candidate 51539) 1 182 535 := checked (by decide +kernel)
private theorem p51539x0_1 : Sum (page 51539) 0 32 17854 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51539x1_2 : Sum (page 51539) 32 32 (-14423) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51539x0_2 : Sum (page 51539) 0 64 3431 := join (a:=0) (n:=32) (m:=32) (z:=17854) (w:=(-14423)) p51539x0_1 p51539x1_2
private theorem p51539x2_3 : Sum (page 51539) 64 32 (-18414) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51539x3_4 : Sum (page 51539) 96 8 8989 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51539x2_4 : Sum (page 51539) 64 40 (-9425) := join (a:=64) (n:=32) (m:=8) (z:=(-18414)) (w:=8989) p51539x2_3 p51539x3_4
private theorem p51539x0_4 : Sum (page 51539) 0 104 (-5994) := join (a:=0) (n:=64) (m:=40) (z:=3431) (w:=(-9425)) p51539x0_2 p51539x2_4
private theorem r51539 : Mixed 51539 51540 := rect_one (certify (K:=182) (blocks:=104) (s:=535) (t:=(-5994)) (by decide +kernel) s51539x0_1 p51539x0_4 (by decide +kernel))
private theorem g51539 : Mixed 51540 51551 := from_sparse (skip_interval (n:=11) (w:=0x80604098080a080d8080e04) (by decide +kernel))
private theorem s51551x0_1 : Sum (candidate 51551) 1 182 511 := checked (by decide +kernel)
private theorem p51551x0_1 : Sum (page 51551) 0 32 17794 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51551x1_2 : Sum (page 51551) 32 32 (-14338) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51551x0_2 : Sum (page 51551) 0 64 3456 := join (a:=0) (n:=32) (m:=32) (z:=17794) (w:=(-14338)) p51551x0_1 p51551x1_2
private theorem p51551x2_3 : Sum (page 51551) 64 32 (-18417) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51551x3_4 : Sum (page 51551) 96 8 8991 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51551x2_4 : Sum (page 51551) 64 40 (-9426) := join (a:=64) (n:=32) (m:=8) (z:=(-18417)) (w:=8991) p51551x2_3 p51551x3_4
private theorem p51551x0_4 : Sum (page 51551) 0 104 (-5970) := join (a:=0) (n:=64) (m:=40) (z:=3456) (w:=(-9426)) p51551x0_2 p51551x2_4
private theorem r51551 : Mixed 51551 51552 := rect_one (certify (K:=182) (blocks:=104) (s:=511) (t:=(-5970)) (by decide +kernel) s51551x0_1 p51551x0_4 (by decide +kernel))
private theorem g51551 : Mixed 51552 51563 := from_sparse (skip_interval (n:=11) (w:=0x81208178081604018083e20) (by decide +kernel))
private theorem s51563x0_1 : Sum (candidate 51563) 1 182 486 := checked (by decide +kernel)
private theorem p51563x0_1 : Sum (page 51563) 0 32 17822 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51563x1_2 : Sum (page 51563) 32 32 (-14337) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51563x0_2 : Sum (page 51563) 0 64 3485 := join (a:=0) (n:=32) (m:=32) (z:=17822) (w:=(-14337)) p51563x0_1 p51563x1_2
private theorem p51563x2_3 : Sum (page 51563) 64 32 (-18421) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51563x3_4 : Sum (page 51563) 96 8 8991 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51563x2_4 : Sum (page 51563) 64 40 (-9430) := join (a:=64) (n:=32) (m:=8) (z:=(-18421)) (w:=8991) p51563x2_3 p51563x3_4
private theorem p51563x0_4 : Sum (page 51563) 0 104 (-5945) := join (a:=0) (n:=64) (m:=40) (z:=3485) (w:=(-9430)) p51563x0_2 p51563x2_4
private theorem r51563 : Mixed 51563 51564 := rect_one (certify (K:=182) (blocks:=104) (s:=486) (t:=(-5945)) (by decide +kernel) s51563x0_1 p51563x0_4 (by decide +kernel))
private theorem g51563 : Mixed 51564 51577 := from_sparse (skip_interval (n:=13) (w:=0x80c8080604068080e10018080a04) (by decide +kernel))
private theorem s51577x0_1 : Sum (candidate 51577) 1 182 428 := checked (by decide +kernel)
private theorem p51577x0_1 : Sum (page 51577) 0 32 17907 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51577x1_2 : Sum (page 51577) 32 32 (-14404) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51577x0_2 : Sum (page 51577) 0 64 3503 := join (a:=0) (n:=32) (m:=32) (z:=17907) (w:=(-14404)) p51577x0_1 p51577x1_2
private theorem p51577x2_3 : Sum (page 51577) 64 32 (-18396) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51577x3_4 : Sum (page 51577) 96 8 9006 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51577x2_4 : Sum (page 51577) 64 40 (-9390) := join (a:=64) (n:=32) (m:=8) (z:=(-18396)) (w:=9006) p51577x2_3 p51577x3_4
private theorem p51577x0_4 : Sum (page 51577) 0 104 (-5887) := join (a:=0) (n:=64) (m:=40) (z:=3503) (w:=(-9390)) p51577x0_2 p51577x2_4
private theorem r51577 : Mixed 51577 51578 := rect_one (certify (K:=182) (blocks:=104) (s:=428) (t:=(-5887)) (by decide +kernel) s51577x0_1 p51577x0_4 (by decide +kernel))
private theorem g51577 : Mixed 51578 51581 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s51581x0_1 : Sum (candidate 51581) 1 182 427 := checked (by decide +kernel)
private theorem p51581x0_1 : Sum (page 51581) 0 32 17898 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51581x1_2 : Sum (page 51581) 32 32 (-14386) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51581x0_2 : Sum (page 51581) 0 64 3512 := join (a:=0) (n:=32) (m:=32) (z:=17898) (w:=(-14386)) p51581x0_1 p51581x1_2
private theorem p51581x2_3 : Sum (page 51581) 64 32 (-18403) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51581x3_4 : Sum (page 51581) 96 8 9005 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51581x2_4 : Sum (page 51581) 64 40 (-9398) := join (a:=64) (n:=32) (m:=8) (z:=(-18403)) (w:=9005) p51581x2_3 p51581x3_4
private theorem p51581x0_4 : Sum (page 51581) 0 104 (-5886) := join (a:=0) (n:=64) (m:=40) (z:=3512) (w:=(-9398)) p51581x0_2 p51581x2_4
private theorem r51581 : Mixed 51581 51582 := rect_one (certify (K:=182) (blocks:=104) (s:=427) (t:=(-5886)) (by decide +kernel) s51581x0_1 p51581x0_4 (by decide +kernel))
private theorem g51581 : Mixed 51582 51593 := from_sparse (skip_interval (n:=11) (w:=0x2006020b8109e0201a000e02) (by decide +kernel))
private theorem s51593x0_1 : Sum (candidate 51593) 1 182 458 := checked (by decide +kernel)
private theorem p51593x0_1 : Sum (page 51593) 0 32 17864 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51593x1_2 : Sum (page 51593) 32 32 (-14394) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51593x0_2 : Sum (page 51593) 0 64 3470 := join (a:=0) (n:=32) (m:=32) (z:=17864) (w:=(-14394)) p51593x0_1 p51593x1_2
private theorem p51593x2_3 : Sum (page 51593) 64 32 (-18404) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51593x3_4 : Sum (page 51593) 96 8 9017 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51593x2_4 : Sum (page 51593) 64 40 (-9387) := join (a:=64) (n:=32) (m:=8) (z:=(-18404)) (w:=9017) p51593x2_3 p51593x3_4
private theorem p51593x0_4 : Sum (page 51593) 0 104 (-5917) := join (a:=0) (n:=64) (m:=40) (z:=3470) (w:=(-9387)) p51593x0_2 p51593x2_4
private theorem r51593 : Mixed 51593 51594 := rect_one (certify (K:=182) (blocks:=104) (s:=458) (t:=(-5917)) (by decide +kernel) s51593x0_1 p51593x0_4 (by decide +kernel))
private theorem g51593 : Mixed 51594 51599 := from_sparse (skip_interval (n:=5) (w:=0x2288100a02) (by decide +kernel))
private theorem s51599x0_1 : Sum (candidate 51599) 1 181 486 := checked (by decide +kernel)
private theorem p51599x0_1 : Sum (page 51599) 0 32 17812 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51599x1_2 : Sum (page 51599) 32 32 (-14347) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51599x0_2 : Sum (page 51599) 0 64 3465 := join (a:=0) (n:=32) (m:=32) (z:=17812) (w:=(-14347)) p51599x0_1 p51599x1_2
private theorem p51599x2_3 : Sum (page 51599) 64 32 (-18396) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51599x3_4 : Sum (page 51599) 96 8 9016 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51599x2_4 : Sum (page 51599) 64 40 (-9380) := join (a:=64) (n:=32) (m:=8) (z:=(-18396)) (w:=9016) p51599x2_3 p51599x3_4
private theorem p51599x0_4 : Sum (page 51599) 0 104 (-5915) := join (a:=0) (n:=64) (m:=40) (z:=3465) (w:=(-9380)) p51599x0_2 p51599x2_4
private theorem r51599 : Mixed 51599 51600 := rect_one (certify (K:=181) (blocks:=104) (s:=486) (t:=(-5915)) (by decide +kernel) s51599x0_1 p51599x0_4 (by decide +kernel))
private theorem g51599 : Mixed 51600 51607 := from_sparse (skip_interval (n:=7) (w:=0x80a04018081610) (by decide +kernel))
private theorem s51607x0_1 : Sum (candidate 51607) 1 181 463 := checked (by decide +kernel)
private theorem p51607x0_1 : Sum (page 51607) 0 32 17817 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51607x1_2 : Sum (page 51607) 32 32 (-14340) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51607x0_2 : Sum (page 51607) 0 64 3477 := join (a:=0) (n:=32) (m:=32) (z:=17817) (w:=(-14340)) p51607x0_1 p51607x1_2
private theorem p51607x2_3 : Sum (page 51607) 64 32 (-18400) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51607x3_4 : Sum (page 51607) 96 8 9031 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51607x2_4 : Sum (page 51607) 64 40 (-9369) := join (a:=64) (n:=32) (m:=8) (z:=(-18400)) (w:=9031) p51607x2_3 p51607x3_4
private theorem p51607x0_4 : Sum (page 51607) 0 104 (-5892) := join (a:=0) (n:=64) (m:=40) (z:=3477) (w:=(-9369)) p51607x0_2 p51607x2_4
private theorem r51607 : Mixed 51607 51608 := rect_one (certify (K:=181) (blocks:=104) (s:=463) (t:=(-5892)) (by decide +kernel) s51607x0_1 p51607x0_4 (by decide +kernel))
private theorem g51607 : Mixed 51608 51613 := from_sparse (skip_interval (n:=5) (w:=0x4038080608) (by decide +kernel))
private theorem s51613x0_1 : Sum (candidate 51613) 1 181 477 := checked (by decide +kernel)
private theorem p51613x0_1 : Sum (page 51613) 0 32 17802 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51613x1_2 : Sum (page 51613) 32 32 (-14358) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51613x0_2 : Sum (page 51613) 0 64 3444 := join (a:=0) (n:=32) (m:=32) (z:=17802) (w:=(-14358)) p51613x0_1 p51613x1_2
private theorem p51613x2_3 : Sum (page 51613) 64 32 (-18373) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51613x3_4 : Sum (page 51613) 96 8 9023 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51613x2_4 : Sum (page 51613) 64 40 (-9350) := join (a:=64) (n:=32) (m:=8) (z:=(-18373)) (w:=9023) p51613x2_3 p51613x3_4
private theorem p51613x0_4 : Sum (page 51613) 0 104 (-5906) := join (a:=0) (n:=64) (m:=40) (z:=3444) (w:=(-9350)) p51613x0_2 p51613x2_4
private theorem r51613 : Mixed 51613 51614 := rect_one (certify (K:=181) (blocks:=104) (s:=477) (t:=(-5906)) (by decide +kernel) s51613x0_1 p51613x0_4 (by decide +kernel))
private theorem g51613 : Mixed 51614 51631 := from_sparse (skip_interval (n:=17) (w:=0x20881006023e8201602018105202238801202) (by decide +kernel))
private theorem s51631x0_1 : Sum (candidate 51631) 1 181 429 := checked (by decide +kernel)
private theorem p51631x0_1 : Sum (page 51631) 0 32 17828 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51631x1_2 : Sum (page 51631) 32 32 (-14377) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51631x0_2 : Sum (page 51631) 0 64 3451 := join (a:=0) (n:=32) (m:=32) (z:=17828) (w:=(-14377)) p51631x0_1 p51631x1_2
private theorem p51631x2_3 : Sum (page 51631) 64 32 (-18318) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51631x3_4 : Sum (page 51631) 96 8 9009 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51631x2_4 : Sum (page 51631) 64 40 (-9309) := join (a:=64) (n:=32) (m:=8) (z:=(-18318)) (w:=9009) p51631x2_3 p51631x3_4
private theorem p51631x0_4 : Sum (page 51631) 0 104 (-5858) := join (a:=0) (n:=64) (m:=40) (z:=3451) (w:=(-9309)) p51631x0_2 p51631x2_4
private theorem r51631 : Mixed 51631 51632 := rect_one (certify (K:=181) (blocks:=104) (s:=429) (t:=(-5858)) (by decide +kernel) s51631x0_1 p51631x0_4 (by decide +kernel))
private theorem g51631 : Mixed 51632 51637 := from_sparse (skip_interval (n:=5) (w:=0x4028081210) (by decide +kernel))
private theorem s51637x0_1 : Sum (candidate 51637) 1 181 419 := checked (by decide +kernel)
private theorem p51637x0_1 : Sum (page 51637) 0 32 17803 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51637x1_2 : Sum (page 51637) 32 32 (-14371) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51637x0_2 : Sum (page 51637) 0 64 3432 := join (a:=0) (n:=32) (m:=32) (z:=17803) (w:=(-14371)) p51637x0_1 p51637x1_2
private theorem p51637x2_3 : Sum (page 51637) 64 32 (-18286) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51637x3_4 : Sum (page 51637) 96 8 9006 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51637x2_4 : Sum (page 51637) 64 40 (-9280) := join (a:=64) (n:=32) (m:=8) (z:=(-18286)) (w:=9006) p51637x2_3 p51637x3_4
private theorem p51637x0_4 : Sum (page 51637) 0 104 (-5848) := join (a:=0) (n:=64) (m:=40) (z:=3432) (w:=(-9280)) p51637x0_2 p51637x2_4
private theorem r51637 : Mixed 51637 51638 := rect_one (certify (K:=181) (blocks:=104) (s:=419) (t:=(-5848)) (by decide +kernel) s51637x0_1 p51637x0_4 (by decide +kernel))
private theorem g51637 : Mixed 51638 51647 := from_sparse (skip_interval (n:=9) (w:=0x2018105602388200602) (by decide +kernel))
private theorem s51647x0_1 : Sum (candidate 51647) 1 181 395 := checked (by decide +kernel)
private theorem p51647x0_1 : Sum (page 51647) 0 32 17820 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51647x1_2 : Sum (page 51647) 32 32 (-14382) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51647x0_2 : Sum (page 51647) 0 64 3438 := join (a:=0) (n:=32) (m:=32) (z:=17820) (w:=(-14382)) p51647x0_1 p51647x1_2
private theorem p51647x2_3 : Sum (page 51647) 64 32 (-18280) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51647x3_4 : Sum (page 51647) 96 8 9018 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51647x2_4 : Sum (page 51647) 64 40 (-9262) := join (a:=64) (n:=32) (m:=8) (z:=(-18280)) (w:=9018) p51647x2_3 p51647x3_4
private theorem p51647x0_4 : Sum (page 51647) 0 104 (-5824) := join (a:=0) (n:=64) (m:=40) (z:=3438) (w:=(-9262)) p51647x0_2 p51647x2_4
private theorem r51647 : Mixed 51647 51648 := rect_one (certify (K:=181) (blocks:=104) (s:=395) (t:=(-5824)) (by decide +kernel) s51647x0_1 p51647x0_4 (by decide +kernel))
private theorem g51647 : Mixed 51648 51659 := from_sparse (skip_interval (n:=11) (w:=0x80608028080e040d8081a40) (by decide +kernel))
private theorem s51659x0_1 : Sum (candidate 51659) 1 181 421 := checked (by decide +kernel)
private theorem p51659x0_1 : Sum (page 51659) 0 32 17829 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51659x1_2 : Sum (page 51659) 32 32 (-14396) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51659x0_2 : Sum (page 51659) 0 64 3433 := join (a:=0) (n:=32) (m:=32) (z:=17829) (w:=(-14396)) p51659x0_1 p51659x1_2
private theorem p51659x2_3 : Sum (page 51659) 64 32 (-18286) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51659x3_4 : Sum (page 51659) 96 8 9003 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51659x2_4 : Sum (page 51659) 64 40 (-9283) := join (a:=64) (n:=32) (m:=8) (z:=(-18286)) (w:=9003) p51659x2_3 p51659x3_4
private theorem p51659x0_4 : Sum (page 51659) 0 104 (-5850) := join (a:=0) (n:=64) (m:=40) (z:=3433) (w:=(-9283)) p51659x0_2 p51659x2_4
private theorem r51659 : Mixed 51659 51660 := rect_one (certify (K:=181) (blocks:=104) (s:=421) (t:=(-5850)) (by decide +kernel) s51659x0_1 p51659x0_4 (by decide +kernel))
private theorem g51659 : Mixed 51660 51673 := from_sparse (skip_interval (n:=13) (w:=0x8518081204038080a10018082604) (by decide +kernel))
private theorem s51673x0_1 : Sum (candidate 51673) 1 181 442 := checked (by decide +kernel)
private theorem p51673x0_1 : Sum (page 51673) 0 32 17848 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51673x1_2 : Sum (page 51673) 32 32 (-14397) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51673x0_2 : Sum (page 51673) 0 64 3451 := join (a:=0) (n:=32) (m:=32) (z:=17848) (w:=(-14397)) p51673x0_1 p51673x1_2
private theorem p51673x2_3 : Sum (page 51673) 64 32 (-18313) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51673x3_4 : Sum (page 51673) 96 8 8991 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51673x2_4 : Sum (page 51673) 64 40 (-9322) := join (a:=64) (n:=32) (m:=8) (z:=(-18313)) (w:=8991) p51673x2_3 p51673x3_4
private theorem p51673x0_4 : Sum (page 51673) 0 104 (-5871) := join (a:=0) (n:=64) (m:=40) (z:=3451) (w:=(-9322)) p51673x0_2 p51673x2_4
private theorem r51673 : Mixed 51673 51674 := rect_one (certify (K:=181) (blocks:=104) (s:=442) (t:=(-5871)) (by decide +kernel) s51673x0_1 p51673x0_4 (by decide +kernel))
private theorem g51673 : Mixed 51674 51679 := from_sparse (skip_interval (n:=5) (w:=0x20f8100602) (by decide +kernel))
private theorem s51679x0_1 : Sum (candidate 51679) 1 181 471 := checked (by decide +kernel)
private theorem p51679x0_1 : Sum (page 51679) 0 32 17788 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51679x1_2 : Sum (page 51679) 32 32 (-14385) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51679x0_2 : Sum (page 51679) 0 64 3403 := join (a:=0) (n:=32) (m:=32) (z:=17788) (w:=(-14385)) p51679x0_1 p51679x1_2
private theorem p51679x2_3 : Sum (page 51679) 64 32 (-18290) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51679x3_4 : Sum (page 51679) 96 8 8987 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51679x2_4 : Sum (page 51679) 64 40 (-9303) := join (a:=64) (n:=32) (m:=8) (z:=(-18290)) (w:=8987) p51679x2_3 p51679x3_4
private theorem p51679x0_4 : Sum (page 51679) 0 104 (-5900) := join (a:=0) (n:=64) (m:=40) (z:=3403) (w:=(-9303)) p51679x0_2 p51679x2_4
private theorem r51679 : Mixed 51679 51680 := rect_one (certify (K:=181) (blocks:=104) (s:=471) (t:=(-5900)) (by decide +kernel) s51679x0_1 p51679x0_4 (by decide +kernel))
private theorem g51679 : Mixed 51680 51683 := from_sparse (skip_interval (n:=3) (w:=0x80620) (by decide +kernel))
private theorem s51683x0_1 : Sum (candidate 51683) 1 181 440 := checked (by decide +kernel)
private theorem p51683x0_1 : Sum (page 51683) 0 32 17785 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51683x1_2 : Sum (page 51683) 32 32 (-14377) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51683x0_2 : Sum (page 51683) 0 64 3408 := join (a:=0) (n:=32) (m:=32) (z:=17785) (w:=(-14377)) p51683x0_1 p51683x1_2
private theorem p51683x2_3 : Sum (page 51683) 64 32 (-18249) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51683x3_4 : Sum (page 51683) 96 8 8972 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51683x2_4 : Sum (page 51683) 64 40 (-9277) := join (a:=64) (n:=32) (m:=8) (z:=(-18249)) (w:=8972) p51683x2_3 p51683x3_4
private theorem p51683x0_4 : Sum (page 51683) 0 104 (-5869) := join (a:=0) (n:=64) (m:=40) (z:=3408) (w:=(-9277)) p51683x0_2 p51683x2_4
private theorem r51683 : Mixed 51683 51684 := rect_one (certify (K:=181) (blocks:=104) (s:=440) (t:=(-5869)) (by decide +kernel) s51683x0_1 p51683x0_4 (by decide +kernel))
private theorem g51683 : Mixed 51684 51691 := from_sparse (skip_interval (n:=7) (w:=0x81608048080a04) (by decide +kernel))
private theorem h0_1 : Mixed 51241 51242 := r51241
private theorem h1_2 : Mixed 51242 51257 := g51241
private theorem h2_3 : Mixed 51257 51258 := r51257
private theorem h1_3 : Mixed 51242 51258 := mixed_join (b:=51257) h1_2 h2_3
private theorem h0_3 : Mixed 51241 51258 := mixed_join (b:=51242) h0_1 h1_3
private theorem h3_4 : Mixed 51258 51263 := g51257
private theorem h4_5 : Mixed 51263 51264 := r51263
private theorem h5_6 : Mixed 51264 51283 := g51263
private theorem h4_6 : Mixed 51263 51283 := mixed_join (b:=51264) h4_5 h5_6
private theorem h3_6 : Mixed 51258 51283 := mixed_join (b:=51263) h3_4 h4_6
private theorem h0_6 : Mixed 51241 51283 := mixed_join (b:=51258) h0_3 h3_6
private theorem h6_7 : Mixed 51283 51284 := r51283
private theorem h7_8 : Mixed 51284 51287 := g51283
private theorem h8_9 : Mixed 51287 51288 := r51287
private theorem h7_9 : Mixed 51284 51288 := mixed_join (b:=51287) h7_8 h8_9
private theorem h6_9 : Mixed 51283 51288 := mixed_join (b:=51284) h6_7 h7_9
private theorem h9_10 : Mixed 51288 51307 := g51287
private theorem h10_11 : Mixed 51307 51308 := r51307
private theorem h11_12 : Mixed 51308 51329 := g51307
private theorem h10_12 : Mixed 51307 51329 := mixed_join (b:=51308) h10_11 h11_12
private theorem h9_12 : Mixed 51288 51329 := mixed_join (b:=51307) h9_10 h10_12
private theorem h6_12 : Mixed 51283 51329 := mixed_join (b:=51288) h6_9 h9_12
private theorem h0_12 : Mixed 51241 51329 := mixed_join (b:=51283) h0_6 h6_12
private theorem h12_13 : Mixed 51329 51330 := r51329
private theorem h13_14 : Mixed 51330 51341 := g51329
private theorem h14_15 : Mixed 51341 51342 := r51341
private theorem h13_15 : Mixed 51330 51342 := mixed_join (b:=51341) h13_14 h14_15
private theorem h12_15 : Mixed 51329 51342 := mixed_join (b:=51330) h12_13 h13_15
private theorem h15_16 : Mixed 51342 51343 := g51341
private theorem h16_17 : Mixed 51343 51344 := r51343
private theorem h17_18 : Mixed 51344 51347 := g51343
private theorem h16_18 : Mixed 51343 51347 := mixed_join (b:=51344) h16_17 h17_18
private theorem h15_18 : Mixed 51342 51347 := mixed_join (b:=51343) h15_16 h16_18
private theorem h12_18 : Mixed 51329 51347 := mixed_join (b:=51342) h12_15 h15_18
private theorem h18_19 : Mixed 51347 51348 := r51347
private theorem h19_20 : Mixed 51348 51349 := g51347
private theorem h20_21 : Mixed 51349 51350 := r51349
private theorem h19_21 : Mixed 51348 51350 := mixed_join (b:=51349) h19_20 h20_21
private theorem h18_21 : Mixed 51347 51350 := mixed_join (b:=51348) h18_19 h19_21
private theorem h21_22 : Mixed 51350 51361 := g51349
private theorem h22_23 : Mixed 51361 51362 := r51361
private theorem h23_24 : Mixed 51362 51383 := g51361
private theorem h22_24 : Mixed 51361 51383 := mixed_join (b:=51362) h22_23 h23_24
private theorem h21_24 : Mixed 51350 51383 := mixed_join (b:=51361) h21_22 h22_24
private theorem h18_24 : Mixed 51347 51383 := mixed_join (b:=51350) h18_21 h21_24
private theorem h12_24 : Mixed 51329 51383 := mixed_join (b:=51347) h12_18 h18_24
private theorem h0_24 : Mixed 51241 51383 := mixed_join (b:=51329) h0_12 h12_24
private theorem h24_25 : Mixed 51383 51384 := r51383
private theorem h25_26 : Mixed 51384 51407 := g51383
private theorem h26_27 : Mixed 51407 51408 := r51407
private theorem h25_27 : Mixed 51384 51408 := mixed_join (b:=51407) h25_26 h26_27
private theorem h24_27 : Mixed 51383 51408 := mixed_join (b:=51384) h24_25 h25_27
private theorem h27_28 : Mixed 51408 51413 := g51407
private theorem h28_29 : Mixed 51413 51414 := r51413
private theorem h29_30 : Mixed 51414 51419 := g51413
private theorem h28_30 : Mixed 51413 51419 := mixed_join (b:=51414) h28_29 h29_30
private theorem h27_30 : Mixed 51408 51419 := mixed_join (b:=51413) h27_28 h28_30
private theorem h24_30 : Mixed 51383 51419 := mixed_join (b:=51408) h24_27 h27_30
private theorem h30_31 : Mixed 51419 51420 := r51419
private theorem h31_32 : Mixed 51420 51421 := g51419
private theorem h32_33 : Mixed 51421 51422 := r51421
private theorem h31_33 : Mixed 51420 51422 := mixed_join (b:=51421) h31_32 h32_33
private theorem h30_33 : Mixed 51419 51422 := mixed_join (b:=51420) h30_31 h31_33
private theorem h33_34 : Mixed 51422 51427 := g51421
private theorem h34_35 : Mixed 51427 51428 := r51427
private theorem h35_36 : Mixed 51428 51431 := g51427
private theorem h34_36 : Mixed 51427 51431 := mixed_join (b:=51428) h34_35 h35_36
private theorem h33_36 : Mixed 51422 51431 := mixed_join (b:=51427) h33_34 h34_36
private theorem h30_36 : Mixed 51419 51431 := mixed_join (b:=51422) h30_33 h33_36
private theorem h24_36 : Mixed 51383 51431 := mixed_join (b:=51419) h24_30 h30_36
private theorem h36_37 : Mixed 51431 51432 := r51431
private theorem h37_38 : Mixed 51432 51437 := g51431
private theorem h38_39 : Mixed 51437 51438 := r51437
private theorem h37_39 : Mixed 51432 51438 := mixed_join (b:=51437) h37_38 h38_39
private theorem h36_39 : Mixed 51431 51438 := mixed_join (b:=51432) h36_37 h37_39
private theorem h39_40 : Mixed 51438 51439 := g51437
private theorem h40_41 : Mixed 51439 51440 := r51439
private theorem h41_42 : Mixed 51440 51449 := g51439
private theorem h40_42 : Mixed 51439 51449 := mixed_join (b:=51440) h40_41 h41_42
private theorem h39_42 : Mixed 51438 51449 := mixed_join (b:=51439) h39_40 h40_42
private theorem h36_42 : Mixed 51431 51449 := mixed_join (b:=51438) h36_39 h39_42
private theorem h42_43 : Mixed 51449 51450 := r51449
private theorem h43_44 : Mixed 51450 51461 := g51449
private theorem h44_45 : Mixed 51461 51462 := r51461
private theorem h43_45 : Mixed 51450 51462 := mixed_join (b:=51461) h43_44 h44_45
private theorem h42_45 : Mixed 51449 51462 := mixed_join (b:=51450) h42_43 h43_45
private theorem h45_46 : Mixed 51462 51473 := g51461
private theorem h46_47 : Mixed 51473 51474 := r51473
private theorem h47_48 : Mixed 51474 51479 := g51473
private theorem h46_48 : Mixed 51473 51479 := mixed_join (b:=51474) h46_47 h47_48
private theorem h45_48 : Mixed 51462 51479 := mixed_join (b:=51473) h45_46 h46_48
private theorem h42_48 : Mixed 51449 51479 := mixed_join (b:=51462) h42_45 h45_48
private theorem h36_48 : Mixed 51431 51479 := mixed_join (b:=51449) h36_42 h42_48
private theorem h24_48 : Mixed 51383 51479 := mixed_join (b:=51431) h24_36 h36_48
private theorem h0_48 : Mixed 51241 51479 := mixed_join (b:=51383) h0_24 h24_48
private theorem h48_49 : Mixed 51479 51480 := r51479
private theorem h49_50 : Mixed 51480 51481 := g51479
private theorem h50_51 : Mixed 51481 51482 := r51481
private theorem h49_51 : Mixed 51480 51482 := mixed_join (b:=51481) h49_50 h50_51
private theorem h48_51 : Mixed 51479 51482 := mixed_join (b:=51480) h48_49 h49_51
private theorem h51_52 : Mixed 51482 51487 := g51481
private theorem h52_53 : Mixed 51487 51488 := r51487
private theorem h53_54 : Mixed 51488 51503 := g51487
private theorem h52_54 : Mixed 51487 51503 := mixed_join (b:=51488) h52_53 h53_54
private theorem h51_54 : Mixed 51482 51503 := mixed_join (b:=51487) h51_52 h52_54
private theorem h48_54 : Mixed 51479 51503 := mixed_join (b:=51482) h48_51 h51_54
private theorem h54_55 : Mixed 51503 51504 := r51503
private theorem h55_56 : Mixed 51504 51511 := g51503
private theorem h56_57 : Mixed 51511 51512 := r51511
private theorem h55_57 : Mixed 51504 51512 := mixed_join (b:=51511) h55_56 h56_57
private theorem h54_57 : Mixed 51503 51512 := mixed_join (b:=51504) h54_55 h55_57
private theorem h57_58 : Mixed 51512 51517 := g51511
private theorem h58_59 : Mixed 51517 51518 := r51517
private theorem h59_60 : Mixed 51518 51521 := g51517
private theorem h58_60 : Mixed 51517 51521 := mixed_join (b:=51518) h58_59 h59_60
private theorem h57_60 : Mixed 51512 51521 := mixed_join (b:=51517) h57_58 h58_60
private theorem h54_60 : Mixed 51503 51521 := mixed_join (b:=51512) h54_57 h57_60
private theorem h48_60 : Mixed 51479 51521 := mixed_join (b:=51503) h48_54 h54_60
private theorem h60_61 : Mixed 51521 51522 := r51521
private theorem h61_62 : Mixed 51522 51529 := g51521
private theorem h62_63 : Mixed 51529 51530 := r51529
private theorem h61_63 : Mixed 51522 51530 := mixed_join (b:=51529) h61_62 h62_63
private theorem h60_63 : Mixed 51521 51530 := mixed_join (b:=51522) h60_61 h61_63
private theorem h63_64 : Mixed 51530 51539 := g51529
private theorem h64_65 : Mixed 51539 51540 := r51539
private theorem h65_66 : Mixed 51540 51551 := g51539
private theorem h64_66 : Mixed 51539 51551 := mixed_join (b:=51540) h64_65 h65_66
private theorem h63_66 : Mixed 51530 51551 := mixed_join (b:=51539) h63_64 h64_66
private theorem h60_66 : Mixed 51521 51551 := mixed_join (b:=51530) h60_63 h63_66
private theorem h66_67 : Mixed 51551 51552 := r51551
private theorem h67_68 : Mixed 51552 51563 := g51551
private theorem h68_69 : Mixed 51563 51564 := r51563
private theorem h67_69 : Mixed 51552 51564 := mixed_join (b:=51563) h67_68 h68_69
private theorem h66_69 : Mixed 51551 51564 := mixed_join (b:=51552) h66_67 h67_69
private theorem h69_70 : Mixed 51564 51577 := g51563
private theorem h70_71 : Mixed 51577 51578 := r51577
private theorem h71_72 : Mixed 51578 51581 := g51577
private theorem h70_72 : Mixed 51577 51581 := mixed_join (b:=51578) h70_71 h71_72
private theorem h69_72 : Mixed 51564 51581 := mixed_join (b:=51577) h69_70 h70_72
private theorem h66_72 : Mixed 51551 51581 := mixed_join (b:=51564) h66_69 h69_72
private theorem h60_72 : Mixed 51521 51581 := mixed_join (b:=51551) h60_66 h66_72
private theorem h48_72 : Mixed 51479 51581 := mixed_join (b:=51521) h48_60 h60_72
private theorem h72_73 : Mixed 51581 51582 := r51581
private theorem h73_74 : Mixed 51582 51593 := g51581
private theorem h74_75 : Mixed 51593 51594 := r51593
private theorem h73_75 : Mixed 51582 51594 := mixed_join (b:=51593) h73_74 h74_75
private theorem h72_75 : Mixed 51581 51594 := mixed_join (b:=51582) h72_73 h73_75
private theorem h75_76 : Mixed 51594 51599 := g51593
private theorem h76_77 : Mixed 51599 51600 := r51599
private theorem h77_78 : Mixed 51600 51607 := g51599
private theorem h76_78 : Mixed 51599 51607 := mixed_join (b:=51600) h76_77 h77_78
private theorem h75_78 : Mixed 51594 51607 := mixed_join (b:=51599) h75_76 h76_78
private theorem h72_78 : Mixed 51581 51607 := mixed_join (b:=51594) h72_75 h75_78
private theorem h78_79 : Mixed 51607 51608 := r51607
private theorem h79_80 : Mixed 51608 51613 := g51607
private theorem h80_81 : Mixed 51613 51614 := r51613
private theorem h79_81 : Mixed 51608 51614 := mixed_join (b:=51613) h79_80 h80_81
private theorem h78_81 : Mixed 51607 51614 := mixed_join (b:=51608) h78_79 h79_81
private theorem h81_82 : Mixed 51614 51631 := g51613
private theorem h82_83 : Mixed 51631 51632 := r51631
private theorem h83_84 : Mixed 51632 51637 := g51631
private theorem h82_84 : Mixed 51631 51637 := mixed_join (b:=51632) h82_83 h83_84
private theorem h81_84 : Mixed 51614 51637 := mixed_join (b:=51631) h81_82 h82_84
private theorem h78_84 : Mixed 51607 51637 := mixed_join (b:=51614) h78_81 h81_84
private theorem h72_84 : Mixed 51581 51637 := mixed_join (b:=51607) h72_78 h78_84
private theorem h84_85 : Mixed 51637 51638 := r51637
private theorem h85_86 : Mixed 51638 51647 := g51637
private theorem h86_87 : Mixed 51647 51648 := r51647
private theorem h85_87 : Mixed 51638 51648 := mixed_join (b:=51647) h85_86 h86_87
private theorem h84_87 : Mixed 51637 51648 := mixed_join (b:=51638) h84_85 h85_87
private theorem h87_88 : Mixed 51648 51659 := g51647
private theorem h88_89 : Mixed 51659 51660 := r51659
private theorem h89_90 : Mixed 51660 51673 := g51659
private theorem h88_90 : Mixed 51659 51673 := mixed_join (b:=51660) h88_89 h89_90
private theorem h87_90 : Mixed 51648 51673 := mixed_join (b:=51659) h87_88 h88_90
private theorem h84_90 : Mixed 51637 51673 := mixed_join (b:=51648) h84_87 h87_90
private theorem h90_91 : Mixed 51673 51674 := r51673
private theorem h91_92 : Mixed 51674 51679 := g51673
private theorem h92_93 : Mixed 51679 51680 := r51679
private theorem h91_93 : Mixed 51674 51680 := mixed_join (b:=51679) h91_92 h92_93
private theorem h90_93 : Mixed 51673 51680 := mixed_join (b:=51674) h90_91 h91_93
private theorem h93_94 : Mixed 51680 51683 := g51679
private theorem h94_95 : Mixed 51683 51684 := r51683
private theorem h95_96 : Mixed 51684 51691 := g51683
private theorem h94_96 : Mixed 51683 51691 := mixed_join (b:=51684) h94_95 h95_96
private theorem h93_96 : Mixed 51680 51691 := mixed_join (b:=51683) h93_94 h94_96
private theorem h90_96 : Mixed 51673 51691 := mixed_join (b:=51680) h90_93 h93_96
private theorem h84_96 : Mixed 51637 51691 := mixed_join (b:=51673) h84_90 h90_96
private theorem h72_96 : Mixed 51581 51691 := mixed_join (b:=51637) h72_84 h84_96
private theorem h48_96 : Mixed 51479 51691 := mixed_join (b:=51581) h48_72 h72_96
private theorem h0_96 : Mixed 51241 51691 := mixed_join (b:=51479) h0_48 h48_96
public theorem rows : Mixed 51241 51691 := h0_96
end ButheNumeric.Rect.RectGroup111
