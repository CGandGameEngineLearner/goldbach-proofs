module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup240
private theorem s121189x0_1 : Sum (candidate 121189) 1 118 44 := checked (by decide +kernel)
private theorem p121189x0_1 : Sum (page 121189) 0 32 7607 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121189x1_2 : Sum (page 121189) 32 32 (-6139) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121189x2_3 : Sum (page 121189) 64 4 9345 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121189x1_3 : Sum (page 121189) 32 36 3206 := join (a:=32) (n:=32) (m:=4) (z:=(-6139)) (w:=9345) p121189x1_2 p121189x2_3
private theorem p121189x0_3 : Sum (page 121189) 0 68 10813 := join (a:=0) (n:=32) (m:=36) (z:=7607) (w:=3206) p121189x0_1 p121189x1_3
private theorem r121189 : Mixed 121189 121190 := rect_one (certify (K:=118) (blocks:=68) (s:=44) (t:=10813) (by decide +kernel) s121189x0_1 p121189x0_3 (by decide +kernel))
private theorem g121189 : Mixed 121190 121229 := from_sparse (skip_interval (n:=39) (w:=0x1006020c821e202048100e0215a000602178106a02018207a02028103602098401a02018100a02088200602) (by decide +kernel))
private theorem s121229x0_1 : Sum (candidate 121229) 1 118 46 := checked (by decide +kernel)
private theorem p121229x0_1 : Sum (page 121229) 0 32 7580 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121229x1_2 : Sum (page 121229) 32 32 (-6105) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121229x2_3 : Sum (page 121229) 64 4 9336 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121229x1_3 : Sum (page 121229) 32 36 3231 := join (a:=32) (n:=32) (m:=4) (z:=(-6105)) (w:=9336) p121229x1_2 p121229x2_3
private theorem p121229x0_3 : Sum (page 121229) 0 68 10811 := join (a:=0) (n:=32) (m:=36) (z:=7580) (w:=3231) p121229x0_1 p121229x1_3
private theorem r121229 : Mixed 121229 121230 := rect_one (certify (K:=118) (blocks:=68) (s:=46) (t:=10811) (by decide +kernel) s121229x0_1 p121229x0_3 (by decide +kernel))
private theorem g121229 : Mixed 121230 121259 := from_sparse (skip_interval (n:=29) (w:=0x2798200a020581006020e8800e02018120e020f8201202148100a02018401602) (by decide +kernel))
private theorem s121259x0_1 : Sum (candidate 121259) 1 118 36 := checked (by decide +kernel)
private theorem p121259x0_1 : Sum (page 121259) 0 32 7554 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121259x1_2 : Sum (page 121259) 32 32 (-6086) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121259x2_3 : Sum (page 121259) 64 4 9353 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121259x1_3 : Sum (page 121259) 32 36 3267 := join (a:=32) (n:=32) (m:=4) (z:=(-6086)) (w:=9353) p121259x1_2 p121259x2_3
private theorem p121259x0_3 : Sum (page 121259) 0 68 10821 := join (a:=0) (n:=32) (m:=36) (z:=7554) (w:=3267) p121259x0_1 p121259x1_3
private theorem r121259 : Mixed 121259 121260 := rect_one (certify (K:=118) (blocks:=68) (s:=36) (t:=10821) (by decide +kernel) s121259x0_1 p121259x0_3 (by decide +kernel))
private theorem g121259 : Mixed 121260 121267 := from_sparse (skip_interval (n:=7) (w:=0x80a10018080e04) (by decide +kernel))
private theorem s121267x0_1 : Sum (candidate 121267) 1 118 28 := checked (by decide +kernel)
private theorem p121267x0_1 : Sum (page 121267) 0 32 7587 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121267x1_2 : Sum (page 121267) 32 32 (-6102) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121267x2_3 : Sum (page 121267) 64 4 9344 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121267x1_3 : Sum (page 121267) 32 36 3242 := join (a:=32) (n:=32) (m:=4) (z:=(-6102)) (w:=9344) p121267x1_2 p121267x2_3
private theorem p121267x0_3 : Sum (page 121267) 0 68 10829 := join (a:=0) (n:=32) (m:=36) (z:=7587) (w:=3242) p121267x0_1 p121267x1_3
private theorem r121267 : Mixed 121267 121268 := rect_one (certify (K:=118) (blocks:=68) (s:=28) (t:=10829) (by decide +kernel) s121267x0_1 p121267x0_3 (by decide +kernel))
private theorem g121267 : Mixed 121268 121271 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s121271x0_1 : Sum (candidate 121271) 1 118 16 := checked (by decide +kernel)
private theorem p121271x0_1 : Sum (page 121271) 0 32 7580 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121271x1_2 : Sum (page 121271) 32 32 (-6077) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121271x2_3 : Sum (page 121271) 64 4 9338 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121271x1_3 : Sum (page 121271) 32 36 3261 := join (a:=32) (n:=32) (m:=4) (z:=(-6077)) (w:=9338) p121271x1_2 p121271x2_3
private theorem p121271x0_3 : Sum (page 121271) 0 68 10841 := join (a:=0) (n:=32) (m:=36) (z:=7580) (w:=3261) p121271x0_1 p121271x1_3
private theorem r121271 : Mixed 121271 121272 := rect_one (certify (K:=118) (blocks:=68) (s:=16) (t:=10841) (by decide +kernel) s121271x0_1 p121271x0_3 (by decide +kernel))
private theorem g121271 : Mixed 121272 121283 := from_sparse (skip_interval (n:=11) (w:=0x806400b8081a04048095a08) (by decide +kernel))
private theorem s121283x0_1 : Sum (candidate 121283) 1 118 (-14) := checked (by decide +kernel)
private theorem p121283x0_1 : Sum (page 121283) 0 32 7594 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121283x1_2 : Sum (page 121283) 32 32 (-6071) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121283x2_3 : Sum (page 121283) 64 4 9348 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121283x1_3 : Sum (page 121283) 32 36 3277 := join (a:=32) (n:=32) (m:=4) (z:=(-6071)) (w:=9348) p121283x1_2 p121283x2_3
private theorem p121283x0_3 : Sum (page 121283) 0 68 10871 := join (a:=0) (n:=32) (m:=36) (z:=7594) (w:=3277) p121283x0_1 p121283x1_3
private theorem r121283 : Mixed 121283 121284 := rect_one (certify (K:=118) (blocks:=68) (s:=(-14)) (t:=10871) (by decide +kernel) s121283x0_1 p121283x0_3 (by decide +kernel))
private theorem g121283 : Mixed 121284 121291 := from_sparse (skip_interval (n:=7) (w:=0x80e08018080a04) (by decide +kernel))
private theorem s121291x0_1 : Sum (candidate 121291) 1 118 (-12) := checked (by decide +kernel)
private theorem p121291x0_1 : Sum (page 121291) 0 32 7572 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121291x1_2 : Sum (page 121291) 32 32 (-6049) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121291x2_3 : Sum (page 121291) 64 4 9346 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121291x1_3 : Sum (page 121291) 32 36 3297 := join (a:=32) (n:=32) (m:=4) (z:=(-6049)) (w:=9346) p121291x1_2 p121291x2_3
private theorem p121291x0_3 : Sum (page 121291) 0 68 10869 := join (a:=0) (n:=32) (m:=36) (z:=7572) (w:=3297) p121291x0_1 p121291x1_3
private theorem r121291 : Mixed 121291 121292 := rect_one (certify (K:=118) (blocks:=68) (s:=(-12)) (t:=10869) (by decide +kernel) s121291x0_1 p121291x0_3 (by decide +kernel))
private theorem g121291 : Mixed 121292 121309 := from_sparse (skip_interval (n:=17) (w:=0x40e808060803808ca04018081610028081204) (by decide +kernel))
private theorem s121309x0_1 : Sum (candidate 121309) 1 118 5 := checked (by decide +kernel)
private theorem p121309x0_1 : Sum (page 121309) 0 32 7578 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121309x1_2 : Sum (page 121309) 32 32 (-6062) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121309x2_3 : Sum (page 121309) 64 4 9336 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121309x1_3 : Sum (page 121309) 32 36 3274 := join (a:=32) (n:=32) (m:=4) (z:=(-6062)) (w:=9336) p121309x1_2 p121309x2_3
private theorem p121309x0_3 : Sum (page 121309) 0 68 10852 := join (a:=0) (n:=32) (m:=36) (z:=7578) (w:=3274) p121309x0_1 p121309x1_3
private theorem r121309 : Mixed 121309 121310 := rect_one (certify (K:=118) (blocks:=68) (s:=5) (t:=10852) (by decide +kernel) s121309x0_1 p121309x0_3 (by decide +kernel))
private theorem g121309 : Mixed 121310 121313 := from_sparse (skip_interval (n:=3) (w:=0x803602) (by decide +kernel))
private theorem s121313x0_1 : Sum (candidate 121313) 1 118 13 := checked (by decide +kernel)
private theorem p121313x0_1 : Sum (page 121313) 0 32 7591 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121313x1_2 : Sum (page 121313) 32 32 (-6080) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121313x2_3 : Sum (page 121313) 64 4 9333 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121313x1_3 : Sum (page 121313) 32 36 3253 := join (a:=32) (n:=32) (m:=4) (z:=(-6080)) (w:=9333) p121313x1_2 p121313x2_3
private theorem p121313x0_3 : Sum (page 121313) 0 68 10844 := join (a:=0) (n:=32) (m:=36) (z:=7591) (w:=3253) p121313x0_1 p121313x1_3
private theorem r121313 : Mixed 121313 121314 := rect_one (certify (K:=118) (blocks:=68) (s:=13) (t:=10844) (by decide +kernel) s121313x0_1 p121313x0_3 (by decide +kernel))
private theorem g121313 : Mixed 121314 121321 := from_sparse (skip_interval (n:=7) (w:=0x201602018100a02) (by decide +kernel))
private theorem s121321x0_1 : Sum (candidate 121321) 1 118 1 := checked (by decide +kernel)
private theorem p121321x0_1 : Sum (page 121321) 0 32 7572 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121321x1_2 : Sum (page 121321) 32 32 (-6049) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121321x2_3 : Sum (page 121321) 64 4 9333 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121321x1_3 : Sum (page 121321) 32 36 3284 := join (a:=32) (n:=32) (m:=4) (z:=(-6049)) (w:=9333) p121321x1_2 p121321x2_3
private theorem p121321x0_3 : Sum (page 121321) 0 68 10856 := join (a:=0) (n:=32) (m:=36) (z:=7572) (w:=3284) p121321x0_1 p121321x1_3
private theorem r121321 : Mixed 121321 121322 := rect_one (certify (K:=118) (blocks:=68) (s:=1) (t:=10856) (by decide +kernel) s121321x0_1 p121321x0_3 (by decide +kernel))
private theorem g121321 : Mixed 121322 121327 := from_sparse (skip_interval (n:=5) (w:=0x20c8100602) (by decide +kernel))
private theorem s121327x0_1 : Sum (candidate 121327) 1 118 21 := checked (by decide +kernel)
private theorem p121327x0_1 : Sum (page 121327) 0 32 7589 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121327x1_2 : Sum (page 121327) 32 32 (-6087) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121327x2_3 : Sum (page 121327) 64 4 9334 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121327x1_3 : Sum (page 121327) 32 36 3247 := join (a:=32) (n:=32) (m:=4) (z:=(-6087)) (w:=9334) p121327x1_2 p121327x2_3
private theorem p121327x0_3 : Sum (page 121327) 0 68 10836 := join (a:=0) (n:=32) (m:=36) (z:=7589) (w:=3247) p121327x0_1 p121327x1_3
private theorem r121327 : Mixed 121327 121328 := rect_one (certify (K:=118) (blocks:=68) (s:=21) (t:=10836) (by decide +kernel) s121327x0_1 p121327x0_3 (by decide +kernel))
private theorem g121327 : Mixed 121328 121333 := from_sparse (skip_interval (n:=5) (w:=0x4038081210) (by decide +kernel))
private theorem s121333x0_1 : Sum (candidate 121333) 1 118 24 := checked (by decide +kernel)
private theorem p121333x0_1 : Sum (page 121333) 0 32 7582 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121333x1_2 : Sum (page 121333) 32 32 (-6084) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121333x2_3 : Sum (page 121333) 64 4 9335 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121333x1_3 : Sum (page 121333) 32 36 3251 := join (a:=32) (n:=32) (m:=4) (z:=(-6084)) (w:=9335) p121333x1_2 p121333x2_3
private theorem p121333x0_3 : Sum (page 121333) 0 68 10833 := join (a:=0) (n:=32) (m:=36) (z:=7582) (w:=3251) p121333x0_1 p121333x1_3
private theorem r121333 : Mixed 121333 121334 := rect_one (certify (K:=118) (blocks:=68) (s:=24) (t:=10833) (by decide +kernel) s121333x0_1 p121333x0_3 (by decide +kernel))
private theorem g121333 : Mixed 121334 121343 := from_sparse (skip_interval (n:=9) (w:=0x2018108e02218200602) (by decide +kernel))
private theorem s121343x0_1 : Sum (candidate 121343) 1 118 52 := checked (by decide +kernel)
private theorem p121343x0_1 : Sum (page 121343) 0 32 7558 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121343x1_2 : Sum (page 121343) 32 32 (-6088) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121343x2_3 : Sum (page 121343) 64 4 9335 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121343x1_3 : Sum (page 121343) 32 36 3247 := join (a:=32) (n:=32) (m:=4) (z:=(-6088)) (w:=9335) p121343x1_2 p121343x2_3
private theorem p121343x0_3 : Sum (page 121343) 0 68 10805 := join (a:=0) (n:=32) (m:=36) (z:=7558) (w:=3247) p121343x0_1 p121343x1_3
private theorem r121343 : Mixed 121343 121344 := rect_one (certify (K:=118) (blocks:=68) (s:=52) (t:=10805) (by decide +kernel) s121343x0_1 p121343x0_3 (by decide +kernel))
private theorem g121343 : Mixed 121344 121349 := from_sparse (skip_interval (n:=5) (w:=0x4048080aed) (by decide +kernel))
private theorem s121349x0_1 : Sum (candidate 121349) 1 118 60 := checked (by decide +kernel)
private theorem p121349x0_1 : Sum (page 121349) 0 32 7557 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121349x1_2 : Sum (page 121349) 32 32 (-6098) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121349x2_3 : Sum (page 121349) 64 4 9338 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121349x1_3 : Sum (page 121349) 32 36 3240 := join (a:=32) (n:=32) (m:=4) (z:=(-6098)) (w:=9338) p121349x1_2 p121349x2_3
private theorem p121349x0_3 : Sum (page 121349) 0 68 10797 := join (a:=0) (n:=32) (m:=36) (z:=7557) (w:=3240) p121349x0_1 p121349x1_3
private theorem r121349 : Mixed 121349 121350 := rect_one (certify (K:=118) (blocks:=68) (s:=60) (t:=10797) (by decide +kernel) s121349x0_1 p121349x0_3 (by decide +kernel))
private theorem g121349 : Mixed 121350 121351 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s121351x0_1 : Sum (candidate 121351) 1 118 60 := checked (by decide +kernel)
private theorem p121351x0_1 : Sum (page 121351) 0 32 7551 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121351x1_2 : Sum (page 121351) 32 32 (-6094) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121351x2_3 : Sum (page 121351) 64 4 9340 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121351x1_3 : Sum (page 121351) 32 36 3246 := join (a:=32) (n:=32) (m:=4) (z:=(-6094)) (w:=9340) p121351x1_2 p121351x2_3
private theorem p121351x0_3 : Sum (page 121351) 0 68 10797 := join (a:=0) (n:=32) (m:=36) (z:=7551) (w:=3246) p121351x0_1 p121351x1_3
private theorem r121351 : Mixed 121351 121352 := rect_one (certify (K:=118) (blocks:=68) (s:=60) (t:=10797) (by decide +kernel) s121351x0_1 p121351x0_3 (by decide +kernel))
private theorem g121351 : Mixed 121352 121357 := from_sparse (skip_interval (n:=5) (w:=0x4028080608) (by decide +kernel))
private theorem s121357x0_1 : Sum (candidate 121357) 1 118 68 := checked (by decide +kernel)
private theorem p121357x0_1 : Sum (page 121357) 0 32 7558 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121357x1_2 : Sum (page 121357) 32 32 (-6113) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121357x2_3 : Sum (page 121357) 64 4 9344 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121357x1_3 : Sum (page 121357) 32 36 3231 := join (a:=32) (n:=32) (m:=4) (z:=(-6113)) (w:=9344) p121357x1_2 p121357x2_3
private theorem p121357x0_3 : Sum (page 121357) 0 68 10789 := join (a:=0) (n:=32) (m:=36) (z:=7558) (w:=3231) p121357x0_1 p121357x1_3
private theorem r121357 : Mixed 121357 121358 := rect_one (certify (K:=118) (blocks:=68) (s:=68) (t:=10789) (by decide +kernel) s121357x0_1 p121357x0_3 (by decide +kernel))
private theorem g121357 : Mixed 121358 121367 := from_sparse (skip_interval (n:=9) (w:=0x20d810f2024e8400602) (by decide +kernel))
private theorem s121367x0_1 : Sum (candidate 121367) 1 118 69 := checked (by decide +kernel)
private theorem p121367x0_1 : Sum (page 121367) 0 32 7568 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121367x1_2 : Sum (page 121367) 32 32 (-6128) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121367x2_3 : Sum (page 121367) 64 4 9348 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121367x1_3 : Sum (page 121367) 32 36 3220 := join (a:=32) (n:=32) (m:=4) (z:=(-6128)) (w:=9348) p121367x1_2 p121367x2_3
private theorem p121367x0_3 : Sum (page 121367) 0 68 10788 := join (a:=0) (n:=32) (m:=36) (z:=7568) (w:=3220) p121367x0_1 p121367x1_3
private theorem r121367 : Mixed 121367 121368 := rect_one (certify (K:=118) (blocks:=68) (s:=69) (t:=10788) (by decide +kernel) s121367x0_1 p121367x0_3 (by decide +kernel))
private theorem g121367 : Mixed 121368 121369 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s121369x0_1 : Sum (candidate 121369) 1 118 77 := checked (by decide +kernel)
private theorem p121369x0_1 : Sum (page 121369) 0 32 7570 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121369x1_2 : Sum (page 121369) 32 32 (-6139) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121369x2_3 : Sum (page 121369) 64 4 9349 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121369x1_3 : Sum (page 121369) 32 36 3210 := join (a:=32) (n:=32) (m:=4) (z:=(-6139)) (w:=9349) p121369x1_2 p121369x2_3
private theorem p121369x0_3 : Sum (page 121369) 0 68 10780 := join (a:=0) (n:=32) (m:=36) (z:=7570) (w:=3210) p121369x0_1 p121369x1_3
private theorem r121369 : Mixed 121369 121370 := rect_one (certify (K:=118) (blocks:=68) (s:=77) (t:=10780) (by decide +kernel) s121369x0_1 p121369x0_3 (by decide +kernel))
private theorem g121369 : Mixed 121370 121379 := from_sparse (skip_interval (n:=9) (w:=0x201880fa02188100602) (by decide +kernel))
private theorem s121379x0_1 : Sum (candidate 121379) 1 118 76 := checked (by decide +kernel)
private theorem p121379x0_1 : Sum (page 121379) 0 32 7571 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121379x1_2 : Sum (page 121379) 32 32 (-6139) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121379x2_3 : Sum (page 121379) 64 4 9349 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121379x1_3 : Sum (page 121379) 32 36 3210 := join (a:=32) (n:=32) (m:=4) (z:=(-6139)) (w:=9349) p121379x1_2 p121379x2_3
private theorem p121379x0_3 : Sum (page 121379) 0 68 10781 := join (a:=0) (n:=32) (m:=36) (z:=7571) (w:=3210) p121379x0_1 p121379x1_3
private theorem r121379 : Mixed 121379 121380 := rect_one (certify (K:=118) (blocks:=68) (s:=76) (t:=10781) (by decide +kernel) s121379x0_1 p121379x0_3 (by decide +kernel))
private theorem g121379 : Mixed 121380 121403 := from_sparse (skip_interval (n:=23) (w:=0x8120824808220401809d210098080604038080a08048081a04) (by decide +kernel))
private theorem s121403x0_1 : Sum (candidate 121403) 1 118 58 := checked (by decide +kernel)
private theorem p121403x0_1 : Sum (page 121403) 0 32 7592 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121403x1_2 : Sum (page 121403) 32 32 (-6136) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121403x2_3 : Sum (page 121403) 64 4 9343 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121403x1_3 : Sum (page 121403) 32 36 3207 := join (a:=32) (n:=32) (m:=4) (z:=(-6136)) (w:=9343) p121403x1_2 p121403x2_3
private theorem p121403x0_3 : Sum (page 121403) 0 68 10799 := join (a:=0) (n:=32) (m:=36) (z:=7592) (w:=3207) p121403x0_1 p121403x1_3
private theorem r121403 : Mixed 121403 121404 := rect_one (certify (K:=118) (blocks:=68) (s:=58) (t:=10799) (by decide +kernel) s121403x0_1 p121403x0_3 (by decide +kernel))
private theorem g121403 : Mixed 121404 121421 := from_sparse (skip_interval (n:=17) (w:=0x4288082e080280806049e8094e40018080a04) (by decide +kernel))
private theorem s121421x0_1 : Sum (candidate 121421) 1 118 62 := checked (by decide +kernel)
private theorem p121421x0_1 : Sum (page 121421) 0 32 7599 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121421x1_2 : Sum (page 121421) 32 32 (-6133) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121421x2_3 : Sum (page 121421) 64 4 9329 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121421x1_3 : Sum (page 121421) 32 36 3196 := join (a:=32) (n:=32) (m:=4) (z:=(-6133)) (w:=9329) p121421x1_2 p121421x2_3
private theorem p121421x0_3 : Sum (page 121421) 0 68 10795 := join (a:=0) (n:=32) (m:=36) (z:=7599) (w:=3196) p121421x0_1 p121421x1_3
private theorem r121421 : Mixed 121421 121422 := rect_one (certify (K:=118) (blocks:=68) (s:=62) (t:=10795) (by decide +kernel) s121421x0_1 p121421x0_3 (by decide +kernel))
private theorem g121421 : Mixed 121422 121439 := from_sparse (skip_interval (n:=17) (w:=0x2048100a02068200602038103e02018403a02) (by decide +kernel))
private theorem s121439x0_1 : Sum (candidate 121439) 1 118 20 := checked (by decide +kernel)
private theorem p121439x0_1 : Sum (page 121439) 0 32 7609 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121439x1_2 : Sum (page 121439) 32 32 (-6103) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121439x2_3 : Sum (page 121439) 64 4 9331 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121439x1_3 : Sum (page 121439) 32 36 3228 := join (a:=32) (n:=32) (m:=4) (z:=(-6103)) (w:=9331) p121439x1_2 p121439x2_3
private theorem p121439x0_3 : Sum (page 121439) 0 68 10837 := join (a:=0) (n:=32) (m:=36) (z:=7609) (w:=3228) p121439x0_1 p121439x1_3
private theorem r121439 : Mixed 121439 121440 := rect_one (certify (K:=118) (blocks:=68) (s:=20) (t:=10837) (by decide +kernel) s121439x0_1 p121439x0_3 (by decide +kernel))
private theorem g121439 : Mixed 121440 121441 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s121441x0_1 : Sum (candidate 121441) 1 118 (-1) := checked (by decide +kernel)
private theorem p121441x0_1 : Sum (page 121441) 0 32 7619 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121441x1_2 : Sum (page 121441) 32 32 (-6091) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121441x2_3 : Sum (page 121441) 64 4 9330 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121441x1_3 : Sum (page 121441) 32 36 3239 := join (a:=32) (n:=32) (m:=4) (z:=(-6091)) (w:=9330) p121441x1_2 p121441x2_3
private theorem p121441x0_3 : Sum (page 121441) 0 68 10858 := join (a:=0) (n:=32) (m:=36) (z:=7619) (w:=3239) p121441x0_1 p121441x1_3
private theorem r121441 : Mixed 121441 121442 := rect_one (certify (K:=118) (blocks:=68) (s:=(-1)) (t:=10858) (by decide +kernel) s121441x0_1 p121441x0_3 (by decide +kernel))
private theorem g121441 : Mixed 121442 121447 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s121447x0_1 : Sum (candidate 121447) 1 118 11 := checked (by decide +kernel)
private theorem p121447x0_1 : Sum (page 121447) 0 32 7613 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121447x1_2 : Sum (page 121447) 32 32 (-6097) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121447x2_3 : Sum (page 121447) 64 4 9330 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121447x1_3 : Sum (page 121447) 32 36 3233 := join (a:=32) (n:=32) (m:=4) (z:=(-6097)) (w:=9330) p121447x1_2 p121447x2_3
private theorem p121447x0_3 : Sum (page 121447) 0 68 10846 := join (a:=0) (n:=32) (m:=36) (z:=7613) (w:=3233) p121447x0_1 p121447x1_3
private theorem r121447 : Mixed 121447 121448 := rect_one (certify (K:=118) (blocks:=68) (s:=11) (t:=10846) (by decide +kernel) s121447x0_1 p121447x0_3 (by decide +kernel))
private theorem g121447 : Mixed 121448 121453 := from_sparse (skip_interval (n:=5) (w:=0x4058080608) (by decide +kernel))
private theorem s121453x0_1 : Sum (candidate 121453) 1 118 14 := checked (by decide +kernel)
private theorem p121453x0_1 : Sum (page 121453) 0 32 7611 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121453x1_2 : Sum (page 121453) 32 32 (-6098) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121453x2_3 : Sum (page 121453) 64 4 9330 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121453x1_3 : Sum (page 121453) 32 36 3232 := join (a:=32) (n:=32) (m:=4) (z:=(-6098)) (w:=9330) p121453x1_2 p121453x2_3
private theorem p121453x0_3 : Sum (page 121453) 0 68 10843 := join (a:=0) (n:=32) (m:=36) (z:=7611) (w:=3232) p121453x0_1 p121453x1_3
private theorem r121453 : Mixed 121453 121454 := rect_one (certify (K:=118) (blocks:=68) (s:=14) (t:=10843) (by decide +kernel) s121453x0_1 p121453x0_3 (by decide +kernel))
private theorem g121453 : Mixed 121454 121469 := from_sparse (skip_interval (n:=15) (w:=0x100602028202e02018101a02038401202) (by decide +kernel))
private theorem s121469x0_1 : Sum (candidate 121469) 1 118 26 := checked (by decide +kernel)
private theorem p121469x0_1 : Sum (page 121469) 0 32 7588 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121469x1_2 : Sum (page 121469) 32 32 (-6086) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121469x2_3 : Sum (page 121469) 64 4 9329 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121469x1_3 : Sum (page 121469) 32 36 3243 := join (a:=32) (n:=32) (m:=4) (z:=(-6086)) (w:=9329) p121469x1_2 p121469x2_3
private theorem p121469x0_3 : Sum (page 121469) 0 68 10831 := join (a:=0) (n:=32) (m:=36) (z:=7588) (w:=3243) p121469x0_1 p121469x1_3
private theorem r121469 : Mixed 121469 121470 := rect_one (certify (K:=118) (blocks:=68) (s:=26) (t:=10831) (by decide +kernel) s121469x0_1 p121469x0_3 (by decide +kernel))
private theorem g121469 : Mixed 121470 121487 := from_sparse (skip_interval (n:=17) (w:=0x20181052020e8200602a581032020da006202) (by decide +kernel))
private theorem s121487x0_1 : Sum (candidate 121487) 1 118 71 := checked (by decide +kernel)
private theorem p121487x0_1 : Sum (page 121487) 0 32 7559 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121487x1_2 : Sum (page 121487) 32 32 (-6101) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121487x2_3 : Sum (page 121487) 64 4 9328 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121487x1_3 : Sum (page 121487) 32 36 3227 := join (a:=32) (n:=32) (m:=4) (z:=(-6101)) (w:=9328) p121487x1_2 p121487x2_3
private theorem p121487x0_3 : Sum (page 121487) 0 68 10786 := join (a:=0) (n:=32) (m:=36) (z:=7559) (w:=3227) p121487x0_1 p121487x1_3
private theorem r121487 : Mixed 121487 121488 := rect_one (certify (K:=118) (blocks:=68) (s:=71) (t:=10786) (by decide +kernel) s121487x0_1 p121487x0_3 (by decide +kernel))
private theorem g121487 : Mixed 121488 121493 := from_sparse (skip_interval (n:=5) (w:=0x4048083e10) (by decide +kernel))
private theorem s121493x0_1 : Sum (candidate 121493) 1 118 68 := checked (by decide +kernel)
private theorem p121493x0_1 : Sum (page 121493) 0 32 7550 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121493x1_2 : Sum (page 121493) 32 32 (-6089) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121493x2_3 : Sum (page 121493) 64 4 9328 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121493x1_3 : Sum (page 121493) 32 36 3239 := join (a:=32) (n:=32) (m:=4) (z:=(-6089)) (w:=9328) p121493x1_2 p121493x2_3
private theorem p121493x0_3 : Sum (page 121493) 0 68 10789 := join (a:=0) (n:=32) (m:=36) (z:=7550) (w:=3239) p121493x0_1 p121493x1_3
private theorem r121493 : Mixed 121493 121494 := rect_one (certify (K:=118) (blocks:=68) (s:=68) (t:=10789) (by decide +kernel) s121493x0_1 p121493x0_3 (by decide +kernel))
private theorem g121493 : Mixed 121494 121501 := from_sparse (skip_interval (n:=7) (w:=0x100e02018200a02) (by decide +kernel))
private theorem s121501x0_1 : Sum (candidate 121501) 1 118 74 := checked (by decide +kernel)
private theorem p121501x0_1 : Sum (page 121501) 0 32 7560 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121501x1_2 : Sum (page 121501) 32 32 (-6103) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121501x2_3 : Sum (page 121501) 64 4 9326 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121501x1_3 : Sum (page 121501) 32 36 3223 := join (a:=32) (n:=32) (m:=4) (z:=(-6103)) (w:=9326) p121501x1_2 p121501x2_3
private theorem p121501x0_3 : Sum (page 121501) 0 68 10783 := join (a:=0) (n:=32) (m:=36) (z:=7560) (w:=3223) p121501x0_1 p121501x1_3
private theorem r121501 : Mixed 121501 121502 := rect_one (certify (K:=118) (blocks:=68) (s:=74) (t:=10783) (by decide +kernel) s121501x0_1 p121501x0_3 (by decide +kernel))
private theorem g121501 : Mixed 121502 121507 := from_sparse (skip_interval (n:=5) (w:=0x2028800602) (by decide +kernel))
private theorem s121507x0_1 : Sum (candidate 121507) 1 118 70 := checked (by decide +kernel)
private theorem p121507x0_1 : Sum (page 121507) 0 32 7551 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121507x1_2 : Sum (page 121507) 32 32 (-6095) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121507x2_3 : Sum (page 121507) 64 4 9331 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121507x1_3 : Sum (page 121507) 32 36 3236 := join (a:=32) (n:=32) (m:=4) (z:=(-6095)) (w:=9331) p121507x1_2 p121507x2_3
private theorem p121507x0_3 : Sum (page 121507) 0 68 10787 := join (a:=0) (n:=32) (m:=36) (z:=7551) (w:=3236) p121507x0_1 p121507x1_3
private theorem r121507 : Mixed 121507 121508 := rect_one (certify (K:=118) (blocks:=68) (s:=70) (t:=10787) (by decide +kernel) s121507x0_1 p121507x0_3 (by decide +kernel))
private theorem g121507 : Mixed 121508 121523 := from_sparse (skip_interval (n:=15) (w:=0x80610448081604018080e08548081204) (by decide +kernel))
private theorem s121523x0_1 : Sum (candidate 121523) 1 118 74 := checked (by decide +kernel)
private theorem p121523x0_1 : Sum (page 121523) 0 32 7567 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121523x1_2 : Sum (page 121523) 32 32 (-6120) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121523x2_3 : Sum (page 121523) 64 4 9336 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121523x1_3 : Sum (page 121523) 32 36 3216 := join (a:=32) (n:=32) (m:=4) (z:=(-6120)) (w:=9336) p121523x1_2 p121523x2_3
private theorem p121523x0_3 : Sum (page 121523) 0 68 10783 := join (a:=0) (n:=32) (m:=36) (z:=7567) (w:=3216) p121523x0_1 p121523x1_3
private theorem r121523 : Mixed 121523 121524 := rect_one (certify (K:=118) (blocks:=68) (s:=74) (t:=10783) (by decide +kernel) s121523x0_1 p121523x0_3 (by decide +kernel))
private theorem g121523 : Mixed 121524 121531 := from_sparse (skip_interval (n:=7) (w:=0x86a080d8083204) (by decide +kernel))
private theorem s121531x0_1 : Sum (candidate 121531) 1 118 37 := checked (by decide +kernel)
private theorem p121531x0_1 : Sum (page 121531) 0 32 7578 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121531x1_2 : Sum (page 121531) 32 32 (-6090) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121531x2_3 : Sum (page 121531) 64 4 9332 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121531x1_3 : Sum (page 121531) 32 36 3242 := join (a:=32) (n:=32) (m:=4) (z:=(-6090)) (w:=9332) p121531x1_2 p121531x2_3
private theorem p121531x0_3 : Sum (page 121531) 0 68 10820 := join (a:=0) (n:=32) (m:=36) (z:=7578) (w:=3242) p121531x0_1 p121531x1_3
private theorem r121531 : Mixed 121531 121532 := rect_one (certify (K:=118) (blocks:=68) (s:=37) (t:=10820) (by decide +kernel) s121531x0_1 p121531x0_3 (by decide +kernel))
private theorem g121531 : Mixed 121532 121547 := from_sparse (skip_interval (n:=15) (w:=0x81208098080e04018081a40028080604) (by decide +kernel))
private theorem s121547x0_1 : Sum (candidate 121547) 1 118 100 := checked (by decide +kernel)
private theorem p121547x0_1 : Sum (page 121547) 0 32 7510 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121547x1_2 : Sum (page 121547) 32 32 (-6084) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121547x2_3 : Sum (page 121547) 64 4 9331 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121547x1_3 : Sum (page 121547) 32 36 3247 := join (a:=32) (n:=32) (m:=4) (z:=(-6084)) (w:=9331) p121547x1_2 p121547x2_3
private theorem p121547x0_3 : Sum (page 121547) 0 68 10757 := join (a:=0) (n:=32) (m:=36) (z:=7510) (w:=3247) p121547x0_1 p121547x1_3
private theorem r121547 : Mixed 121547 121548 := rect_one (certify (K:=118) (blocks:=68) (s:=100) (t:=10757) (by decide +kernel) s121547x0_1 p121547x0_3 (by decide +kernel))
private theorem g121547 : Mixed 121548 121553 := from_sparse (skip_interval (n:=5) (w:=0x10018098a04) (by decide +kernel))
private theorem s121553x0_1 : Sum (candidate 121553) 1 118 104 := checked (by decide +kernel)
private theorem p121553x0_1 : Sum (page 121553) 0 32 7515 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121553x1_2 : Sum (page 121553) 32 32 (-6092) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121553x2_3 : Sum (page 121553) 64 4 9330 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121553x1_3 : Sum (page 121553) 32 36 3238 := join (a:=32) (n:=32) (m:=4) (z:=(-6092)) (w:=9330) p121553x1_2 p121553x2_3
private theorem p121553x0_3 : Sum (page 121553) 0 68 10753 := join (a:=0) (n:=32) (m:=36) (z:=7515) (w:=3238) p121553x0_1 p121553x1_3
private theorem r121553 : Mixed 121553 121554 := rect_one (certify (K:=118) (blocks:=68) (s:=104) (t:=10753) (by decide +kernel) s121553x0_1 p121553x0_3 (by decide +kernel))
private theorem g121553 : Mixed 121554 121559 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s121559x0_1 : Sum (candidate 121559) 1 118 104 := checked (by decide +kernel)
private theorem p121559x0_1 : Sum (page 121559) 0 32 7504 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121559x1_2 : Sum (page 121559) 32 32 (-6079) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121559x2_3 : Sum (page 121559) 64 4 9328 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121559x1_3 : Sum (page 121559) 32 36 3249 := join (a:=32) (n:=32) (m:=4) (z:=(-6079)) (w:=9328) p121559x1_2 p121559x2_3
private theorem p121559x0_3 : Sum (page 121559) 0 68 10753 := join (a:=0) (n:=32) (m:=36) (z:=7504) (w:=3249) p121559x0_1 p121559x1_3
private theorem r121559 : Mixed 121559 121560 := rect_one (certify (K:=118) (blocks:=68) (s:=104) (t:=10753) (by decide +kernel) s121559x0_1 p121559x0_3 (by decide +kernel))
private theorem g121559 : Mixed 121560 121571 := from_sparse (skip_interval (n:=11) (w:=0x80620088080a04048081608) (by decide +kernel))
private theorem s121571x0_1 : Sum (candidate 121571) 1 118 94 := checked (by decide +kernel)
private theorem p121571x0_1 : Sum (page 121571) 0 32 7514 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121571x1_2 : Sum (page 121571) 32 32 (-6083) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121571x2_3 : Sum (page 121571) 64 4 9332 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121571x1_3 : Sum (page 121571) 32 36 3249 := join (a:=32) (n:=32) (m:=4) (z:=(-6083)) (w:=9332) p121571x1_2 p121571x2_3
private theorem p121571x0_3 : Sum (page 121571) 0 68 10763 := join (a:=0) (n:=32) (m:=36) (z:=7514) (w:=3249) p121571x0_1 p121571x1_3
private theorem r121571 : Mixed 121571 121572 := rect_one (certify (K:=118) (blocks:=68) (s:=94) (t:=10763) (by decide +kernel) s121571x0_1 p121571x0_3 (by decide +kernel))
private theorem g121571 : Mixed 121572 121577 := from_sparse (skip_interval (n:=5) (w:=0x8018087a04) (by decide +kernel))
private theorem s121577x0_1 : Sum (candidate 121577) 1 118 100 := checked (by decide +kernel)
private theorem p121577x0_1 : Sum (page 121577) 0 32 7520 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121577x1_2 : Sum (page 121577) 32 32 (-6089) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121577x2_3 : Sum (page 121577) 64 4 9326 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121577x1_3 : Sum (page 121577) 32 36 3237 := join (a:=32) (n:=32) (m:=4) (z:=(-6089)) (w:=9326) p121577x1_2 p121577x2_3
private theorem p121577x0_3 : Sum (page 121577) 0 68 10757 := join (a:=0) (n:=32) (m:=36) (z:=7520) (w:=3237) p121577x0_1 p121577x1_3
private theorem r121577 : Mixed 121577 121578 := rect_one (certify (K:=118) (blocks:=68) (s:=100) (t:=10757) (by decide +kernel) s121577x0_1 p121577x0_3 (by decide +kernel))
private theorem g121577 : Mixed 121578 121579 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s121579x0_1 : Sum (candidate 121579) 1 118 92 := checked (by decide +kernel)
private theorem p121579x0_1 : Sum (page 121579) 0 32 7522 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121579x1_2 : Sum (page 121579) 32 32 (-6085) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121579x2_3 : Sum (page 121579) 64 4 9328 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121579x1_3 : Sum (page 121579) 32 36 3243 := join (a:=32) (n:=32) (m:=4) (z:=(-6085)) (w:=9328) p121579x1_2 p121579x2_3
private theorem p121579x0_3 : Sum (page 121579) 0 68 10765 := join (a:=0) (n:=32) (m:=36) (z:=7522) (w:=3243) p121579x0_1 p121579x1_3
private theorem r121579 : Mixed 121579 121580 := rect_one (certify (K:=118) (blocks:=68) (s:=92) (t:=10765) (by decide +kernel) s121579x0_1 p121579x0_3 (by decide +kernel))
private theorem g121579 : Mixed 121580 121591 := from_sparse (skip_interval (n:=11) (w:=0x81a04018080a1003808a204) (by decide +kernel))
private theorem s121591x0_1 : Sum (candidate 121591) 1 118 67 := checked (by decide +kernel)
private theorem p121591x0_1 : Sum (page 121591) 0 32 7536 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121591x1_2 : Sum (page 121591) 32 32 (-6080) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121591x2_3 : Sum (page 121591) 64 4 9334 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121591x1_3 : Sum (page 121591) 32 36 3254 := join (a:=32) (n:=32) (m:=4) (z:=(-6080)) (w:=9334) p121591x1_2 p121591x2_3
private theorem p121591x0_3 : Sum (page 121591) 0 68 10790 := join (a:=0) (n:=32) (m:=36) (z:=7536) (w:=3254) p121591x0_1 p121591x1_3
private theorem r121591 : Mixed 121591 121592 := rect_one (certify (K:=118) (blocks:=68) (s:=67) (t:=10790) (by decide +kernel) s121591x0_1 p121591x0_3 (by decide +kernel))
private theorem g121591 : Mixed 121592 121607 := from_sparse (skip_interval (n:=15) (w:=0x806048a8082300048080e04028080608) (by decide +kernel))
private theorem s121607x0_1 : Sum (candidate 121607) 1 118 18 := checked (by decide +kernel)
private theorem p121607x0_1 : Sum (page 121607) 0 32 7578 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121607x1_2 : Sum (page 121607) 32 32 (-6072) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121607x2_3 : Sum (page 121607) 64 4 9333 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121607x1_3 : Sum (page 121607) 32 36 3261 := join (a:=32) (n:=32) (m:=4) (z:=(-6072)) (w:=9333) p121607x1_2 p121607x2_3
private theorem p121607x0_3 : Sum (page 121607) 0 68 10839 := join (a:=0) (n:=32) (m:=36) (z:=7578) (w:=3261) p121607x0_1 p121607x1_3
private theorem r121607 : Mixed 121607 121608 := rect_one (certify (K:=118) (blocks:=68) (s:=18) (t:=10839) (by decide +kernel) s121607x0_1 p121607x0_3 (by decide +kernel))
private theorem g121607 : Mixed 121608 121609 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s121609x0_1 : Sum (candidate 121609) 1 118 19 := checked (by decide +kernel)
private theorem p121609x0_1 : Sum (page 121609) 0 32 7570 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121609x1_2 : Sum (page 121609) 32 32 (-6066) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121609x2_3 : Sum (page 121609) 64 4 9334 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121609x1_3 : Sum (page 121609) 32 36 3268 := join (a:=32) (n:=32) (m:=4) (z:=(-6066)) (w:=9334) p121609x1_2 p121609x2_3
private theorem p121609x0_3 : Sum (page 121609) 0 68 10838 := join (a:=0) (n:=32) (m:=36) (z:=7570) (w:=3268) p121609x0_1 p121609x1_3
private theorem r121609 : Mixed 121609 121610 := rect_one (certify (K:=118) (blocks:=68) (s:=19) (t:=10838) (by decide +kernel) s121609x0_1 p121609x0_3 (by decide +kernel))
private theorem g121609 : Mixed 121610 121621 := from_sparse (skip_interval (n:=11) (w:=0x102602048400a020f8100602) (by decide +kernel))
private theorem s121621x0_1 : Sum (candidate 121621) 1 118 24 := checked (by decide +kernel)
private theorem p121621x0_1 : Sum (page 121621) 0 32 7554 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121621x1_2 : Sum (page 121621) 32 32 (-6052) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121621x2_3 : Sum (page 121621) 64 4 9331 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121621x1_3 : Sum (page 121621) 32 36 3279 := join (a:=32) (n:=32) (m:=4) (z:=(-6052)) (w:=9331) p121621x1_2 p121621x2_3
private theorem p121621x0_3 : Sum (page 121621) 0 68 10833 := join (a:=0) (n:=32) (m:=36) (z:=7554) (w:=3279) p121621x0_1 p121621x1_3
private theorem r121621 : Mixed 121621 121622 := rect_one (certify (K:=118) (blocks:=68) (s:=24) (t:=10833) (by decide +kernel) s121621x0_1 p121621x0_3 (by decide +kernel))
private theorem g121621 : Mixed 121622 121631 := from_sparse (skip_interval (n:=9) (w:=0x20181016023e8200602) (by decide +kernel))
private theorem s121631x0_1 : Sum (candidate 121631) 1 118 8 := checked (by decide +kernel)
private theorem p121631x0_1 : Sum (page 121631) 0 32 7553 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121631x1_2 : Sum (page 121631) 32 32 (-6036) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121631x2_3 : Sum (page 121631) 64 4 9332 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121631x1_3 : Sum (page 121631) 32 36 3296 := join (a:=32) (n:=32) (m:=4) (z:=(-6036)) (w:=9332) p121631x1_2 p121631x2_3
private theorem p121631x0_3 : Sum (page 121631) 0 68 10849 := join (a:=0) (n:=32) (m:=36) (z:=7553) (w:=3296) p121631x0_1 p121631x1_3
private theorem r121631 : Mixed 121631 121632 := rect_one (certify (K:=118) (blocks:=68) (s:=8) (t:=10849) (by decide +kernel) s121631x0_1 p121631x0_3 (by decide +kernel))
private theorem g121631 : Mixed 121632 121633 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s121633x0_1 : Sum (candidate 121633) 1 118 4 := checked (by decide +kernel)
private theorem p121633x0_1 : Sum (page 121633) 0 32 7551 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121633x1_2 : Sum (page 121633) 32 32 (-6030) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121633x2_3 : Sum (page 121633) 64 4 9332 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121633x1_3 : Sum (page 121633) 32 36 3302 := join (a:=32) (n:=32) (m:=4) (z:=(-6030)) (w:=9332) p121633x1_2 p121633x2_3
private theorem p121633x0_3 : Sum (page 121633) 0 68 10853 := join (a:=0) (n:=32) (m:=36) (z:=7551) (w:=3302) p121633x0_1 p121633x1_3
private theorem r121633 : Mixed 121633 121634 := rect_one (certify (K:=118) (blocks:=68) (s:=4) (t:=10853) (by decide +kernel) s121633x0_1 p121633x0_3 (by decide +kernel))
private theorem g121633 : Mixed 121634 121637 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s121637x0_1 : Sum (candidate 121637) 1 118 6 := checked (by decide +kernel)
private theorem p121637x0_1 : Sum (page 121637) 0 32 7562 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121637x1_2 : Sum (page 121637) 32 32 (-6043) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121637x2_3 : Sum (page 121637) 64 4 9332 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121637x1_3 : Sum (page 121637) 32 36 3289 := join (a:=32) (n:=32) (m:=4) (z:=(-6043)) (w:=9332) p121637x1_2 p121637x2_3
private theorem p121637x0_3 : Sum (page 121637) 0 68 10851 := join (a:=0) (n:=32) (m:=36) (z:=7562) (w:=3289) p121637x0_1 p121637x1_3
private theorem r121637 : Mixed 121637 121638 := rect_one (certify (K:=118) (blocks:=68) (s:=6) (t:=10851) (by decide +kernel) s121637x0_1 p121637x0_3 (by decide +kernel))
private theorem g121637 : Mixed 121638 121661 := from_sparse (skip_interval (n:=23) (w:=0x100602a88200a0204811de0205840060202810ce02018200e02) (by decide +kernel))
private theorem s121661x0_1 : Sum (candidate 121661) 1 118 21 := checked (by decide +kernel)
private theorem p121661x0_1 : Sum (page 121661) 0 32 7542 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121661x1_2 : Sum (page 121661) 32 32 (-6033) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121661x2_3 : Sum (page 121661) 64 4 9327 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121661x1_3 : Sum (page 121661) 32 36 3294 := join (a:=32) (n:=32) (m:=4) (z:=(-6033)) (w:=9327) p121661x1_2 p121661x2_3
private theorem p121661x0_3 : Sum (page 121661) 0 68 10836 := join (a:=0) (n:=32) (m:=36) (z:=7542) (w:=3294) p121661x0_1 p121661x1_3
private theorem r121661 : Mixed 121661 121662 := rect_one (certify (K:=118) (blocks:=68) (s:=21) (t:=10836) (by decide +kernel) s121661x0_1 p121661x0_3 (by decide +kernel))
private theorem g121661 : Mixed 121662 121687 := from_sparse (skip_interval (n:=25) (w:=0x2028100602038421e020181032028c820120290810620201900b202) (by decide +kernel))
private theorem s121687x0_1 : Sum (candidate 121687) 1 118 26 := checked (by decide +kernel)
private theorem p121687x0_1 : Sum (page 121687) 0 32 7567 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121687x1_2 : Sum (page 121687) 32 32 (-6067) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121687x2_3 : Sum (page 121687) 64 4 9331 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121687x1_3 : Sum (page 121687) 32 36 3264 := join (a:=32) (n:=32) (m:=4) (z:=(-6067)) (w:=9331) p121687x1_2 p121687x2_3
private theorem p121687x0_3 : Sum (page 121687) 0 68 10831 := join (a:=0) (n:=32) (m:=36) (z:=7567) (w:=3264) p121687x0_1 p121687x1_3
private theorem r121687 : Mixed 121687 121688 := rect_one (certify (K:=118) (blocks:=68) (s:=26) (t:=10831) (by decide +kernel) s121687x0_1 p121687x0_3 (by decide +kernel))
private theorem g121687 : Mixed 121688 121697 := from_sparse (skip_interval (n:=9) (w:=0x20018081604248083608) (by decide +kernel))
private theorem s121697x0_1 : Sum (candidate 121697) 1 118 35 := checked (by decide +kernel)
private theorem p121697x0_1 : Sum (page 121697) 0 32 7566 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121697x1_2 : Sum (page 121697) 32 32 (-6070) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121697x2_3 : Sum (page 121697) 64 4 9326 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121697x1_3 : Sum (page 121697) 32 36 3256 := join (a:=32) (n:=32) (m:=4) (z:=(-6070)) (w:=9326) p121697x1_2 p121697x2_3
private theorem p121697x0_3 : Sum (page 121697) 0 68 10822 := join (a:=0) (n:=32) (m:=36) (z:=7566) (w:=3256) p121697x0_1 p121697x1_3
private theorem r121697 : Mixed 121697 121698 := rect_one (certify (K:=118) (blocks:=68) (s:=35) (t:=10822) (by decide +kernel) s121697x0_1 p121697x0_3 (by decide +kernel))
private theorem g121697 : Mixed 121698 121711 := from_sparse (skip_interval (n:=13) (w:=0x2038101202028202202018110602) (by decide +kernel))
private theorem h0_1 : Mixed 121189 121190 := r121189
private theorem h1_2 : Mixed 121190 121229 := g121189
private theorem h2_3 : Mixed 121229 121230 := r121229
private theorem h1_3 : Mixed 121190 121230 := mixed_join (b:=121229) h1_2 h2_3
private theorem h0_3 : Mixed 121189 121230 := mixed_join (b:=121190) h0_1 h1_3
private theorem h3_4 : Mixed 121230 121259 := g121229
private theorem h4_5 : Mixed 121259 121260 := r121259
private theorem h5_6 : Mixed 121260 121267 := g121259
private theorem h4_6 : Mixed 121259 121267 := mixed_join (b:=121260) h4_5 h5_6
private theorem h3_6 : Mixed 121230 121267 := mixed_join (b:=121259) h3_4 h4_6
private theorem h0_6 : Mixed 121189 121267 := mixed_join (b:=121230) h0_3 h3_6
private theorem h6_7 : Mixed 121267 121268 := r121267
private theorem h7_8 : Mixed 121268 121271 := g121267
private theorem h8_9 : Mixed 121271 121272 := r121271
private theorem h7_9 : Mixed 121268 121272 := mixed_join (b:=121271) h7_8 h8_9
private theorem h6_9 : Mixed 121267 121272 := mixed_join (b:=121268) h6_7 h7_9
private theorem h9_10 : Mixed 121272 121283 := g121271
private theorem h10_11 : Mixed 121283 121284 := r121283
private theorem h11_12 : Mixed 121284 121291 := g121283
private theorem h10_12 : Mixed 121283 121291 := mixed_join (b:=121284) h10_11 h11_12
private theorem h9_12 : Mixed 121272 121291 := mixed_join (b:=121283) h9_10 h10_12
private theorem h6_12 : Mixed 121267 121291 := mixed_join (b:=121272) h6_9 h9_12
private theorem h0_12 : Mixed 121189 121291 := mixed_join (b:=121267) h0_6 h6_12
private theorem h12_13 : Mixed 121291 121292 := r121291
private theorem h13_14 : Mixed 121292 121309 := g121291
private theorem h14_15 : Mixed 121309 121310 := r121309
private theorem h13_15 : Mixed 121292 121310 := mixed_join (b:=121309) h13_14 h14_15
private theorem h12_15 : Mixed 121291 121310 := mixed_join (b:=121292) h12_13 h13_15
private theorem h15_16 : Mixed 121310 121313 := g121309
private theorem h16_17 : Mixed 121313 121314 := r121313
private theorem h17_18 : Mixed 121314 121321 := g121313
private theorem h16_18 : Mixed 121313 121321 := mixed_join (b:=121314) h16_17 h17_18
private theorem h15_18 : Mixed 121310 121321 := mixed_join (b:=121313) h15_16 h16_18
private theorem h12_18 : Mixed 121291 121321 := mixed_join (b:=121310) h12_15 h15_18
private theorem h18_19 : Mixed 121321 121322 := r121321
private theorem h19_20 : Mixed 121322 121327 := g121321
private theorem h20_21 : Mixed 121327 121328 := r121327
private theorem h19_21 : Mixed 121322 121328 := mixed_join (b:=121327) h19_20 h20_21
private theorem h18_21 : Mixed 121321 121328 := mixed_join (b:=121322) h18_19 h19_21
private theorem h21_22 : Mixed 121328 121333 := g121327
private theorem h22_23 : Mixed 121333 121334 := r121333
private theorem h23_24 : Mixed 121334 121343 := g121333
private theorem h22_24 : Mixed 121333 121343 := mixed_join (b:=121334) h22_23 h23_24
private theorem h21_24 : Mixed 121328 121343 := mixed_join (b:=121333) h21_22 h22_24
private theorem h18_24 : Mixed 121321 121343 := mixed_join (b:=121328) h18_21 h21_24
private theorem h12_24 : Mixed 121291 121343 := mixed_join (b:=121321) h12_18 h18_24
private theorem h0_24 : Mixed 121189 121343 := mixed_join (b:=121291) h0_12 h12_24
private theorem h24_25 : Mixed 121343 121344 := r121343
private theorem h25_26 : Mixed 121344 121349 := g121343
private theorem h26_27 : Mixed 121349 121350 := r121349
private theorem h25_27 : Mixed 121344 121350 := mixed_join (b:=121349) h25_26 h26_27
private theorem h24_27 : Mixed 121343 121350 := mixed_join (b:=121344) h24_25 h25_27
private theorem h27_28 : Mixed 121350 121351 := g121349
private theorem h28_29 : Mixed 121351 121352 := r121351
private theorem h29_30 : Mixed 121352 121357 := g121351
private theorem h28_30 : Mixed 121351 121357 := mixed_join (b:=121352) h28_29 h29_30
private theorem h27_30 : Mixed 121350 121357 := mixed_join (b:=121351) h27_28 h28_30
private theorem h24_30 : Mixed 121343 121357 := mixed_join (b:=121350) h24_27 h27_30
private theorem h30_31 : Mixed 121357 121358 := r121357
private theorem h31_32 : Mixed 121358 121367 := g121357
private theorem h32_33 : Mixed 121367 121368 := r121367
private theorem h31_33 : Mixed 121358 121368 := mixed_join (b:=121367) h31_32 h32_33
private theorem h30_33 : Mixed 121357 121368 := mixed_join (b:=121358) h30_31 h31_33
private theorem h33_34 : Mixed 121368 121369 := g121367
private theorem h34_35 : Mixed 121369 121370 := r121369
private theorem h35_36 : Mixed 121370 121379 := g121369
private theorem h34_36 : Mixed 121369 121379 := mixed_join (b:=121370) h34_35 h35_36
private theorem h33_36 : Mixed 121368 121379 := mixed_join (b:=121369) h33_34 h34_36
private theorem h30_36 : Mixed 121357 121379 := mixed_join (b:=121368) h30_33 h33_36
private theorem h24_36 : Mixed 121343 121379 := mixed_join (b:=121357) h24_30 h30_36
private theorem h36_37 : Mixed 121379 121380 := r121379
private theorem h37_38 : Mixed 121380 121403 := g121379
private theorem h38_39 : Mixed 121403 121404 := r121403
private theorem h37_39 : Mixed 121380 121404 := mixed_join (b:=121403) h37_38 h38_39
private theorem h36_39 : Mixed 121379 121404 := mixed_join (b:=121380) h36_37 h37_39
private theorem h39_40 : Mixed 121404 121421 := g121403
private theorem h40_41 : Mixed 121421 121422 := r121421
private theorem h41_42 : Mixed 121422 121439 := g121421
private theorem h40_42 : Mixed 121421 121439 := mixed_join (b:=121422) h40_41 h41_42
private theorem h39_42 : Mixed 121404 121439 := mixed_join (b:=121421) h39_40 h40_42
private theorem h36_42 : Mixed 121379 121439 := mixed_join (b:=121404) h36_39 h39_42
private theorem h42_43 : Mixed 121439 121440 := r121439
private theorem h43_44 : Mixed 121440 121441 := g121439
private theorem h44_45 : Mixed 121441 121442 := r121441
private theorem h43_45 : Mixed 121440 121442 := mixed_join (b:=121441) h43_44 h44_45
private theorem h42_45 : Mixed 121439 121442 := mixed_join (b:=121440) h42_43 h43_45
private theorem h45_46 : Mixed 121442 121447 := g121441
private theorem h46_47 : Mixed 121447 121448 := r121447
private theorem h47_48 : Mixed 121448 121453 := g121447
private theorem h46_48 : Mixed 121447 121453 := mixed_join (b:=121448) h46_47 h47_48
private theorem h45_48 : Mixed 121442 121453 := mixed_join (b:=121447) h45_46 h46_48
private theorem h42_48 : Mixed 121439 121453 := mixed_join (b:=121442) h42_45 h45_48
private theorem h36_48 : Mixed 121379 121453 := mixed_join (b:=121439) h36_42 h42_48
private theorem h24_48 : Mixed 121343 121453 := mixed_join (b:=121379) h24_36 h36_48
private theorem h0_48 : Mixed 121189 121453 := mixed_join (b:=121343) h0_24 h24_48
private theorem h48_49 : Mixed 121453 121454 := r121453
private theorem h49_50 : Mixed 121454 121469 := g121453
private theorem h50_51 : Mixed 121469 121470 := r121469
private theorem h49_51 : Mixed 121454 121470 := mixed_join (b:=121469) h49_50 h50_51
private theorem h48_51 : Mixed 121453 121470 := mixed_join (b:=121454) h48_49 h49_51
private theorem h51_52 : Mixed 121470 121487 := g121469
private theorem h52_53 : Mixed 121487 121488 := r121487
private theorem h53_54 : Mixed 121488 121493 := g121487
private theorem h52_54 : Mixed 121487 121493 := mixed_join (b:=121488) h52_53 h53_54
private theorem h51_54 : Mixed 121470 121493 := mixed_join (b:=121487) h51_52 h52_54
private theorem h48_54 : Mixed 121453 121493 := mixed_join (b:=121470) h48_51 h51_54
private theorem h54_55 : Mixed 121493 121494 := r121493
private theorem h55_56 : Mixed 121494 121501 := g121493
private theorem h56_57 : Mixed 121501 121502 := r121501
private theorem h55_57 : Mixed 121494 121502 := mixed_join (b:=121501) h55_56 h56_57
private theorem h54_57 : Mixed 121493 121502 := mixed_join (b:=121494) h54_55 h55_57
private theorem h57_58 : Mixed 121502 121507 := g121501
private theorem h58_59 : Mixed 121507 121508 := r121507
private theorem h59_60 : Mixed 121508 121523 := g121507
private theorem h58_60 : Mixed 121507 121523 := mixed_join (b:=121508) h58_59 h59_60
private theorem h57_60 : Mixed 121502 121523 := mixed_join (b:=121507) h57_58 h58_60
private theorem h54_60 : Mixed 121493 121523 := mixed_join (b:=121502) h54_57 h57_60
private theorem h48_60 : Mixed 121453 121523 := mixed_join (b:=121493) h48_54 h54_60
private theorem h60_61 : Mixed 121523 121524 := r121523
private theorem h61_62 : Mixed 121524 121531 := g121523
private theorem h62_63 : Mixed 121531 121532 := r121531
private theorem h61_63 : Mixed 121524 121532 := mixed_join (b:=121531) h61_62 h62_63
private theorem h60_63 : Mixed 121523 121532 := mixed_join (b:=121524) h60_61 h61_63
private theorem h63_64 : Mixed 121532 121547 := g121531
private theorem h64_65 : Mixed 121547 121548 := r121547
private theorem h65_66 : Mixed 121548 121553 := g121547
private theorem h64_66 : Mixed 121547 121553 := mixed_join (b:=121548) h64_65 h65_66
private theorem h63_66 : Mixed 121532 121553 := mixed_join (b:=121547) h63_64 h64_66
private theorem h60_66 : Mixed 121523 121553 := mixed_join (b:=121532) h60_63 h63_66
private theorem h66_67 : Mixed 121553 121554 := r121553
private theorem h67_68 : Mixed 121554 121559 := g121553
private theorem h68_69 : Mixed 121559 121560 := r121559
private theorem h67_69 : Mixed 121554 121560 := mixed_join (b:=121559) h67_68 h68_69
private theorem h66_69 : Mixed 121553 121560 := mixed_join (b:=121554) h66_67 h67_69
private theorem h69_70 : Mixed 121560 121571 := g121559
private theorem h70_71 : Mixed 121571 121572 := r121571
private theorem h71_72 : Mixed 121572 121577 := g121571
private theorem h70_72 : Mixed 121571 121577 := mixed_join (b:=121572) h70_71 h71_72
private theorem h69_72 : Mixed 121560 121577 := mixed_join (b:=121571) h69_70 h70_72
private theorem h66_72 : Mixed 121553 121577 := mixed_join (b:=121560) h66_69 h69_72
private theorem h60_72 : Mixed 121523 121577 := mixed_join (b:=121553) h60_66 h66_72
private theorem h48_72 : Mixed 121453 121577 := mixed_join (b:=121523) h48_60 h60_72
private theorem h72_73 : Mixed 121577 121578 := r121577
private theorem h73_74 : Mixed 121578 121579 := g121577
private theorem h74_75 : Mixed 121579 121580 := r121579
private theorem h73_75 : Mixed 121578 121580 := mixed_join (b:=121579) h73_74 h74_75
private theorem h72_75 : Mixed 121577 121580 := mixed_join (b:=121578) h72_73 h73_75
private theorem h75_76 : Mixed 121580 121591 := g121579
private theorem h76_77 : Mixed 121591 121592 := r121591
private theorem h77_78 : Mixed 121592 121607 := g121591
private theorem h76_78 : Mixed 121591 121607 := mixed_join (b:=121592) h76_77 h77_78
private theorem h75_78 : Mixed 121580 121607 := mixed_join (b:=121591) h75_76 h76_78
private theorem h72_78 : Mixed 121577 121607 := mixed_join (b:=121580) h72_75 h75_78
private theorem h78_79 : Mixed 121607 121608 := r121607
private theorem h79_80 : Mixed 121608 121609 := g121607
private theorem h80_81 : Mixed 121609 121610 := r121609
private theorem h79_81 : Mixed 121608 121610 := mixed_join (b:=121609) h79_80 h80_81
private theorem h78_81 : Mixed 121607 121610 := mixed_join (b:=121608) h78_79 h79_81
private theorem h81_82 : Mixed 121610 121621 := g121609
private theorem h82_83 : Mixed 121621 121622 := r121621
private theorem h83_84 : Mixed 121622 121631 := g121621
private theorem h82_84 : Mixed 121621 121631 := mixed_join (b:=121622) h82_83 h83_84
private theorem h81_84 : Mixed 121610 121631 := mixed_join (b:=121621) h81_82 h82_84
private theorem h78_84 : Mixed 121607 121631 := mixed_join (b:=121610) h78_81 h81_84
private theorem h72_84 : Mixed 121577 121631 := mixed_join (b:=121607) h72_78 h78_84
private theorem h84_85 : Mixed 121631 121632 := r121631
private theorem h85_86 : Mixed 121632 121633 := g121631
private theorem h86_87 : Mixed 121633 121634 := r121633
private theorem h85_87 : Mixed 121632 121634 := mixed_join (b:=121633) h85_86 h86_87
private theorem h84_87 : Mixed 121631 121634 := mixed_join (b:=121632) h84_85 h85_87
private theorem h87_88 : Mixed 121634 121637 := g121633
private theorem h88_89 : Mixed 121637 121638 := r121637
private theorem h89_90 : Mixed 121638 121661 := g121637
private theorem h88_90 : Mixed 121637 121661 := mixed_join (b:=121638) h88_89 h89_90
private theorem h87_90 : Mixed 121634 121661 := mixed_join (b:=121637) h87_88 h88_90
private theorem h84_90 : Mixed 121631 121661 := mixed_join (b:=121634) h84_87 h87_90
private theorem h90_91 : Mixed 121661 121662 := r121661
private theorem h91_92 : Mixed 121662 121687 := g121661
private theorem h92_93 : Mixed 121687 121688 := r121687
private theorem h91_93 : Mixed 121662 121688 := mixed_join (b:=121687) h91_92 h92_93
private theorem h90_93 : Mixed 121661 121688 := mixed_join (b:=121662) h90_91 h91_93
private theorem h93_94 : Mixed 121688 121697 := g121687
private theorem h94_95 : Mixed 121697 121698 := r121697
private theorem h95_96 : Mixed 121698 121711 := g121697
private theorem h94_96 : Mixed 121697 121711 := mixed_join (b:=121698) h94_95 h95_96
private theorem h93_96 : Mixed 121688 121711 := mixed_join (b:=121697) h93_94 h94_96
private theorem h90_96 : Mixed 121661 121711 := mixed_join (b:=121688) h90_93 h93_96
private theorem h84_96 : Mixed 121631 121711 := mixed_join (b:=121661) h84_90 h90_96
private theorem h72_96 : Mixed 121577 121711 := mixed_join (b:=121631) h72_84 h84_96
private theorem h48_96 : Mixed 121453 121711 := mixed_join (b:=121577) h48_72 h72_96
private theorem h0_96 : Mixed 121189 121711 := mixed_join (b:=121453) h0_48 h48_96
public theorem rows : Mixed 121189 121711 := h0_96
end ButheNumeric.Rect.RectGroup240
