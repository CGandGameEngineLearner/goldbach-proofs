module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup113
private theorem s52223x0_1 : Sum (candidate 52223) 1 181 341 := checked (by decide +kernel)
private theorem p52223x0_1 : Sum (page 52223) 0 32 17602 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52223x1_2 : Sum (page 52223) 32 32 (-14163) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52223x0_2 : Sum (page 52223) 0 64 3439 := join (a:=0) (n:=32) (m:=32) (z:=17602) (w:=(-14163)) p52223x0_1 p52223x1_2
private theorem p52223x2_3 : Sum (page 52223) 64 32 (-18112) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52223x3_4 : Sum (page 52223) 96 7 10532 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52223x2_4 : Sum (page 52223) 64 39 (-7580) := join (a:=64) (n:=32) (m:=7) (z:=(-18112)) (w:=10532) p52223x2_3 p52223x3_4
private theorem p52223x0_4 : Sum (page 52223) 0 103 (-4141) := join (a:=0) (n:=64) (m:=39) (z:=3439) (w:=(-7580)) p52223x0_2 p52223x2_4
private theorem r52223 : Mixed 52223 52224 := rect_one (certify (K:=181) (blocks:=103) (s:=341) (t:=(-4141)) (by decide +kernel) s52223x0_1 p52223x0_4 (by decide +kernel))
private theorem g52223 : Mixed 52224 52237 := from_sparse (skip_interval (n:=13) (w:=0x4028080608098083a04048083233) (by decide +kernel))
private theorem s52237x0_1 : Sum (candidate 52237) 1 181 378 := checked (by decide +kernel)
private theorem p52237x0_1 : Sum (page 52237) 0 32 17625 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52237x1_2 : Sum (page 52237) 32 32 (-14250) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52237x0_2 : Sum (page 52237) 0 64 3375 := join (a:=0) (n:=32) (m:=32) (z:=17625) (w:=(-14250)) p52237x0_1 p52237x1_2
private theorem p52237x2_3 : Sum (page 52237) 64 32 (-18070) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52237x3_4 : Sum (page 52237) 96 7 10517 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52237x2_4 : Sum (page 52237) 64 39 (-7553) := join (a:=64) (n:=32) (m:=7) (z:=(-18070)) (w:=10517) p52237x2_3 p52237x3_4
private theorem p52237x0_4 : Sum (page 52237) 0 103 (-4178) := join (a:=0) (n:=64) (m:=39) (z:=3375) (w:=(-7553)) p52237x0_2 p52237x2_4
private theorem r52237 : Mixed 52237 52238 := rect_one (certify (K:=181) (blocks:=103) (s:=378) (t:=(-4178)) (by decide +kernel) s52237x0_1 p52237x0_4 (by decide +kernel))
private theorem g52237 : Mixed 52238 52249 := from_sparse (skip_interval (n:=11) (w:=0x201a026b810b202038400602) (by decide +kernel))
private theorem s52249x0_1 : Sum (candidate 52249) 1 181 348 := checked (by decide +kernel)
private theorem p52249x0_1 : Sum (page 52249) 0 32 17654 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52249x1_2 : Sum (page 52249) 32 32 (-14236) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52249x0_2 : Sum (page 52249) 0 64 3418 := join (a:=0) (n:=32) (m:=32) (z:=17654) (w:=(-14236)) p52249x0_1 p52249x1_2
private theorem p52249x2_3 : Sum (page 52249) 64 32 (-18079) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52249x3_4 : Sum (page 52249) 96 7 10513 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52249x2_4 : Sum (page 52249) 64 39 (-7566) := join (a:=64) (n:=32) (m:=7) (z:=(-18079)) (w:=10513) p52249x2_3 p52249x3_4
private theorem p52249x0_4 : Sum (page 52249) 0 103 (-4148) := join (a:=0) (n:=64) (m:=39) (z:=3418) (w:=(-7566)) p52249x0_2 p52249x2_4
private theorem r52249 : Mixed 52249 52250 := rect_one (certify (K:=181) (blocks:=103) (s:=348) (t:=(-4148)) (by decide +kernel) s52249x0_1 p52249x0_4 (by decide +kernel))
private theorem g52249 : Mixed 52250 52253 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s52253x0_1 : Sum (candidate 52253) 1 181 300 := checked (by decide +kernel)
private theorem p52253x0_1 : Sum (page 52253) 0 32 17667 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52253x1_2 : Sum (page 52253) 32 32 (-14189) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52253x0_2 : Sum (page 52253) 0 64 3478 := join (a:=0) (n:=32) (m:=32) (z:=17667) (w:=(-14189)) p52253x0_1 p52253x1_2
private theorem p52253x2_3 : Sum (page 52253) 64 32 (-18071) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52253x3_4 : Sum (page 52253) 96 7 10493 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52253x2_4 : Sum (page 52253) 64 39 (-7578) := join (a:=64) (n:=32) (m:=7) (z:=(-18071)) (w:=10493) p52253x2_3 p52253x3_4
private theorem p52253x0_4 : Sum (page 52253) 0 103 (-4100) := join (a:=0) (n:=64) (m:=39) (z:=3478) (w:=(-7578)) p52253x0_2 p52253x2_4
private theorem r52253 : Mixed 52253 52254 := rect_one (certify (K:=181) (blocks:=103) (s:=300) (t:=(-4100)) (by decide +kernel) s52253x0_1 p52253x0_4 (by decide +kernel))
private theorem g52253 : Mixed 52254 52259 := from_sparse (skip_interval (n:=5) (w:=0x2018800a02) (by decide +kernel))
private theorem s52259x0_1 : Sum (candidate 52259) 1 181 351 := checked (by decide +kernel)
private theorem p52259x0_1 : Sum (page 52259) 0 32 17582 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52259x1_2 : Sum (page 52259) 32 32 (-14157) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52259x0_2 : Sum (page 52259) 0 64 3425 := join (a:=0) (n:=32) (m:=32) (z:=17582) (w:=(-14157)) p52259x0_1 p52259x1_2
private theorem p52259x2_3 : Sum (page 52259) 64 32 (-18071) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52259x3_4 : Sum (page 52259) 96 7 10495 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52259x2_4 : Sum (page 52259) 64 39 (-7576) := join (a:=64) (n:=32) (m:=7) (z:=(-18071)) (w:=10495) p52259x2_3 p52259x3_4
private theorem p52259x0_4 : Sum (page 52259) 0 103 (-4151) := join (a:=0) (n:=64) (m:=39) (z:=3425) (w:=(-7576)) p52259x0_2 p52259x2_4
private theorem r52259 : Mixed 52259 52260 := rect_one (certify (K:=181) (blocks:=103) (s:=351) (t:=(-4151)) (by decide +kernel) s52259x0_1 p52259x0_4 (by decide +kernel))
private theorem g52259 : Mixed 52260 52267 := from_sparse (skip_interval (n:=7) (w:=0x80a08048081604) (by decide +kernel))
private theorem s52267x0_1 : Sum (candidate 52267) 1 181 380 := checked (by decide +kernel)
private theorem p52267x0_1 : Sum (page 52267) 0 32 17562 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52267x1_2 : Sum (page 52267) 32 32 (-14154) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52267x0_2 : Sum (page 52267) 0 64 3408 := join (a:=0) (n:=32) (m:=32) (z:=17562) (w:=(-14154)) p52267x0_1 p52267x1_2
private theorem p52267x2_3 : Sum (page 52267) 64 32 (-18105) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52267x3_4 : Sum (page 52267) 96 7 10517 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52267x2_4 : Sum (page 52267) 64 39 (-7588) := join (a:=64) (n:=32) (m:=7) (z:=(-18105)) (w:=10517) p52267x2_3 p52267x3_4
private theorem p52267x0_4 : Sum (page 52267) 0 103 (-4180) := join (a:=0) (n:=64) (m:=39) (z:=3408) (w:=(-7588)) p52267x0_2 p52267x2_4
private theorem r52267 : Mixed 52267 52268 := rect_one (certify (K:=181) (blocks:=103) (s:=380) (t:=(-4180)) (by decide +kernel) s52267x0_1 p52267x0_4 (by decide +kernel))
private theorem g52267 : Mixed 52268 52289 := from_sparse (skip_interval (n:=21) (w:=0x40018080a041880812080b8087a04018081a10538080604) (by decide +kernel))
private theorem s52289x0_1 : Sum (candidate 52289) 1 181 414 := checked (by decide +kernel)
private theorem p52289x0_1 : Sum (page 52289) 0 32 17651 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52289x1_2 : Sum (page 52289) 32 32 (-14196) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52289x0_2 : Sum (page 52289) 0 64 3455 := join (a:=0) (n:=32) (m:=32) (z:=17651) (w:=(-14196)) p52289x0_1 p52289x1_2
private theorem p52289x2_3 : Sum (page 52289) 64 32 (-18160) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52289x3_4 : Sum (page 52289) 96 7 10491 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52289x2_4 : Sum (page 52289) 64 39 (-7669) := join (a:=64) (n:=32) (m:=7) (z:=(-18160)) (w:=10491) p52289x2_3 p52289x3_4
private theorem p52289x0_4 : Sum (page 52289) 0 103 (-4214) := join (a:=0) (n:=64) (m:=39) (z:=3455) (w:=(-7669)) p52289x0_2 p52289x2_4
private theorem r52289 : Mixed 52289 52290 := rect_one (certify (K:=181) (blocks:=103) (s:=414) (t:=(-4214)) (by decide +kernel) s52289x0_1 p52289x0_4 (by decide +kernel))
private theorem g52289 : Mixed 52290 52291 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s52291x0_1 : Sum (candidate 52291) 1 181 418 := checked (by decide +kernel)
private theorem p52291x0_1 : Sum (page 52291) 0 32 17638 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52291x1_2 : Sum (page 52291) 32 32 (-14201) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52291x0_2 : Sum (page 52291) 0 64 3437 := join (a:=0) (n:=32) (m:=32) (z:=17638) (w:=(-14201)) p52291x0_1 p52291x1_2
private theorem p52291x2_3 : Sum (page 52291) 64 32 (-18150) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52291x3_4 : Sum (page 52291) 96 7 10495 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52291x2_4 : Sum (page 52291) 64 39 (-7655) := join (a:=64) (n:=32) (m:=7) (z:=(-18150)) (w:=10495) p52291x2_3 p52291x3_4
private theorem p52291x0_4 : Sum (page 52291) 0 103 (-4218) := join (a:=0) (n:=64) (m:=39) (z:=3437) (w:=(-7655)) p52291x0_2 p52291x2_4
private theorem r52291 : Mixed 52291 52292 := rect_one (certify (K:=181) (blocks:=103) (s:=418) (t:=(-4218)) (by decide +kernel) s52291x0_1 p52291x0_4 (by decide +kernel))
private theorem g52291 : Mixed 52292 52301 := from_sparse (skip_interval (n:=9) (w:=0x40d8080e08028080604) (by decide +kernel))
private theorem s52301x0_1 : Sum (candidate 52301) 1 181 478 := checked (by decide +kernel)
private theorem p52301x0_1 : Sum (page 52301) 0 32 17617 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52301x1_2 : Sum (page 52301) 32 32 (-14203) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52301x0_2 : Sum (page 52301) 0 64 3414 := join (a:=0) (n:=32) (m:=32) (z:=17617) (w:=(-14203)) p52301x0_1 p52301x1_2
private theorem p52301x2_3 : Sum (page 52301) 64 32 (-18177) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52301x3_4 : Sum (page 52301) 96 7 10485 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52301x2_4 : Sum (page 52301) 64 39 (-7692) := join (a:=64) (n:=32) (m:=7) (z:=(-18177)) (w:=10485) p52301x2_3 p52301x3_4
private theorem p52301x0_4 : Sum (page 52301) 0 103 (-4278) := join (a:=0) (n:=64) (m:=39) (z:=3414) (w:=(-7692)) p52301x0_2 p52301x2_4
private theorem r52301 : Mixed 52301 52302 := rect_one (certify (K:=181) (blocks:=103) (s:=478) (t:=(-4278)) (by decide +kernel) s52301x0_1 p52301x0_4 (by decide +kernel))
private theorem g52301 : Mixed 52302 52313 := from_sparse (skip_interval (n:=11) (w:=0x2006025a8102602018418202) (by decide +kernel))
private theorem s52313x0_1 : Sum (candidate 52313) 1 181 476 := checked (by decide +kernel)
private theorem p52313x0_1 : Sum (page 52313) 0 32 17551 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52313x1_2 : Sum (page 52313) 32 32 (-14139) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52313x0_2 : Sum (page 52313) 0 64 3412 := join (a:=0) (n:=32) (m:=32) (z:=17551) (w:=(-14139)) p52313x0_1 p52313x1_2
private theorem p52313x2_3 : Sum (page 52313) 64 32 (-18170) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52313x3_4 : Sum (page 52313) 96 7 10482 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52313x2_4 : Sum (page 52313) 64 39 (-7688) := join (a:=64) (n:=32) (m:=7) (z:=(-18170)) (w:=10482) p52313x2_3 p52313x3_4
private theorem p52313x0_4 : Sum (page 52313) 0 103 (-4276) := join (a:=0) (n:=64) (m:=39) (z:=3412) (w:=(-7688)) p52313x0_2 p52313x2_4
private theorem r52313 : Mixed 52313 52314 := rect_one (certify (K:=181) (blocks:=103) (s:=476) (t:=(-4276)) (by decide +kernel) s52313x0_1 p52313x0_4 (by decide +kernel))
private theorem g52313 : Mixed 52314 52321 := from_sparse (skip_interval (n:=7) (w:=0x80e202048100a02) (by decide +kernel))
private theorem s52321x0_1 : Sum (candidate 52321) 1 181 483 := checked (by decide +kernel)
private theorem p52321x0_1 : Sum (page 52321) 0 32 17567 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52321x1_2 : Sum (page 52321) 32 32 (-14153) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52321x0_2 : Sum (page 52321) 0 64 3414 := join (a:=0) (n:=32) (m:=32) (z:=17567) (w:=(-14153)) p52321x0_1 p52321x1_2
private theorem p52321x2_3 : Sum (page 52321) 64 32 (-18161) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52321x3_4 : Sum (page 52321) 96 7 10464 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52321x2_4 : Sum (page 52321) 64 39 (-7697) := join (a:=64) (n:=32) (m:=7) (z:=(-18161)) (w:=10464) p52321x2_3 p52321x3_4
private theorem p52321x0_4 : Sum (page 52321) 0 103 (-4283) := join (a:=0) (n:=64) (m:=39) (z:=3414) (w:=(-7697)) p52321x0_2 p52321x2_4
private theorem r52321 : Mixed 52321 52322 := rect_one (certify (K:=181) (blocks:=103) (s:=483) (t:=(-4283)) (by decide +kernel) s52321x0_1 p52321x0_4 (by decide +kernel))
private theorem g52321 : Mixed 52322 52361 := from_sparse (skip_interval (n:=39) (w:=0x200602148100a020da001a02058100602028202202018100e026384012021d81056020182016020c8100602) (by decide +kernel))
private theorem s52361x0_1 : Sum (candidate 52361) 1 181 484 := checked (by decide +kernel)
private theorem p52361x0_1 : Sum (page 52361) 0 32 17519 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52361x1_2 : Sum (page 52361) 32 32 (-14174) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52361x0_2 : Sum (page 52361) 0 64 3345 := join (a:=0) (n:=32) (m:=32) (z:=17519) (w:=(-14174)) p52361x0_1 p52361x1_2
private theorem p52361x2_3 : Sum (page 52361) 64 32 (-18104) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52361x3_4 : Sum (page 52361) 96 7 10475 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52361x2_4 : Sum (page 52361) 64 39 (-7629) := join (a:=64) (n:=32) (m:=7) (z:=(-18104)) (w:=10475) p52361x2_3 p52361x3_4
private theorem p52361x0_4 : Sum (page 52361) 0 103 (-4284) := join (a:=0) (n:=64) (m:=39) (z:=3345) (w:=(-7629)) p52361x0_2 p52361x2_4
private theorem r52361 : Mixed 52361 52362 := rect_one (certify (K:=181) (blocks:=103) (s:=484) (t:=(-4284)) (by decide +kernel) s52361x0_1 p52361x0_4 (by decide +kernel))
private theorem g52361 : Mixed 52362 52363 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s52363x0_1 : Sum (candidate 52363) 1 181 454 := checked (by decide +kernel)
private theorem p52363x0_1 : Sum (page 52363) 0 32 17514 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52363x1_2 : Sum (page 52363) 32 32 (-14169) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52363x0_2 : Sum (page 52363) 0 64 3345 := join (a:=0) (n:=32) (m:=32) (z:=17514) (w:=(-14169)) p52363x0_1 p52363x1_2
private theorem p52363x2_3 : Sum (page 52363) 64 32 (-18087) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52363x3_4 : Sum (page 52363) 96 7 10488 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52363x2_4 : Sum (page 52363) 64 39 (-7599) := join (a:=64) (n:=32) (m:=7) (z:=(-18087)) (w:=10488) p52363x2_3 p52363x3_4
private theorem p52363x0_4 : Sum (page 52363) 0 103 (-4254) := join (a:=0) (n:=64) (m:=39) (z:=3345) (w:=(-7599)) p52363x0_2 p52363x2_4
private theorem r52363 : Mixed 52363 52364 := rect_one (certify (K:=181) (blocks:=103) (s:=454) (t:=(-4254)) (by decide +kernel) s52363x0_1 p52363x0_4 (by decide +kernel))
private theorem g52363 : Mixed 52364 52369 := from_sparse (skip_interval (n:=5) (w:=0x10038080604) (by decide +kernel))
private theorem s52369x0_1 : Sum (candidate 52369) 1 181 408 := checked (by decide +kernel)
private theorem p52369x0_1 : Sum (page 52369) 0 32 17534 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52369x1_2 : Sum (page 52369) 32 32 (-14138) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52369x0_2 : Sum (page 52369) 0 64 3396 := join (a:=0) (n:=32) (m:=32) (z:=17534) (w:=(-14138)) p52369x0_1 p52369x1_2
private theorem p52369x2_3 : Sum (page 52369) 64 32 (-18068) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52369x3_4 : Sum (page 52369) 96 7 10464 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52369x2_4 : Sum (page 52369) 64 39 (-7604) := join (a:=64) (n:=32) (m:=7) (z:=(-18068)) (w:=10464) p52369x2_3 p52369x3_4
private theorem p52369x0_4 : Sum (page 52369) 0 103 (-4208) := join (a:=0) (n:=64) (m:=39) (z:=3396) (w:=(-7604)) p52369x0_2 p52369x2_4
private theorem r52369 : Mixed 52369 52370 := rect_one (certify (K:=181) (blocks:=103) (s:=408) (t:=(-4208)) (by decide +kernel) s52369x0_1 p52369x0_4 (by decide +kernel))
private theorem g52369 : Mixed 52370 52379 := from_sparse (skip_interval (n:=9) (w:=0x201820fa02298101202) (by decide +kernel))
private theorem s52379x0_1 : Sum (candidate 52379) 1 181 376 := checked (by decide +kernel)
private theorem p52379x0_1 : Sum (page 52379) 0 32 17576 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52379x1_2 : Sum (page 52379) 32 32 (-14228) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52379x0_2 : Sum (page 52379) 0 64 3348 := join (a:=0) (n:=32) (m:=32) (z:=17576) (w:=(-14228)) p52379x0_1 p52379x1_2
private theorem p52379x2_3 : Sum (page 52379) 64 32 (-17993) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52379x3_4 : Sum (page 52379) 96 7 10469 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52379x2_4 : Sum (page 52379) 64 39 (-7524) := join (a:=64) (n:=32) (m:=7) (z:=(-17993)) (w:=10469) p52379x2_3 p52379x3_4
private theorem p52379x0_4 : Sum (page 52379) 0 103 (-4176) := join (a:=0) (n:=64) (m:=39) (z:=3348) (w:=(-7524)) p52379x0_2 p52379x2_4
private theorem r52379 : Mixed 52379 52380 := rect_one (certify (K:=181) (blocks:=103) (s:=376) (t:=(-4176)) (by decide +kernel) s52379x0_1 p52379x0_4 (by decide +kernel))
private theorem g52379 : Mixed 52380 52387 := from_sparse (skip_interval (n:=7) (w:=0x80a20018086204) (by decide +kernel))
private theorem s52387x0_1 : Sum (candidate 52387) 1 180 364 := checked (by decide +kernel)
private theorem p52387x0_1 : Sum (page 52387) 0 32 17567 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52387x1_2 : Sum (page 52387) 32 32 (-14146) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52387x0_2 : Sum (page 52387) 0 64 3421 := join (a:=0) (n:=32) (m:=32) (z:=17567) (w:=(-14146)) p52387x0_1 p52387x1_2
private theorem p52387x2_3 : Sum (page 52387) 64 32 (-18020) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52387x3_4 : Sum (page 52387) 96 7 10456 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52387x2_4 : Sum (page 52387) 64 39 (-7564) := join (a:=64) (n:=32) (m:=7) (z:=(-18020)) (w:=10456) p52387x2_3 p52387x3_4
private theorem p52387x0_4 : Sum (page 52387) 0 103 (-4143) := join (a:=0) (n:=64) (m:=39) (z:=3421) (w:=(-7564)) p52387x0_2 p52387x2_4
private theorem r52387 : Mixed 52387 52388 := rect_one (certify (K:=180) (blocks:=103) (s:=364) (t:=(-4143)) (by decide +kernel) s52387x0_1 p52387x0_4 (by decide +kernel))
private theorem g52387 : Mixed 52388 52391 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s52391x0_1 : Sum (candidate 52391) 1 180 356 := checked (by decide +kernel)
private theorem p52391x0_1 : Sum (page 52391) 0 32 17565 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52391x1_2 : Sum (page 52391) 32 32 (-14162) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52391x0_2 : Sum (page 52391) 0 64 3403 := join (a:=0) (n:=32) (m:=32) (z:=17565) (w:=(-14162)) p52391x0_1 p52391x1_2
private theorem p52391x2_3 : Sum (page 52391) 64 32 (-17996) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52391x3_4 : Sum (page 52391) 96 7 10458 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52391x2_4 : Sum (page 52391) 64 39 (-7538) := join (a:=64) (n:=32) (m:=7) (z:=(-17996)) (w:=10458) p52391x2_3 p52391x3_4
private theorem p52391x0_4 : Sum (page 52391) 0 103 (-4135) := join (a:=0) (n:=64) (m:=39) (z:=3403) (w:=(-7538)) p52391x0_2 p52391x2_4
private theorem r52391 : Mixed 52391 52392 := rect_one (certify (K:=180) (blocks:=103) (s:=356) (t:=(-4135)) (by decide +kernel) s52391x0_1 p52391x0_4 (by decide +kernel))
private theorem g52391 : Mixed 52392 52433 := from_sparse (skip_interval (n:=41) (w:=0x10018081a04338081208038082604018082e40028080604088080e08288080a040680806101e8092e0401808f208) (by decide +kernel))
private theorem s52433x0_1 : Sum (candidate 52433) 1 180 330 := checked (by decide +kernel)
private theorem p52433x0_1 : Sum (page 52433) 0 32 17556 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52433x1_2 : Sum (page 52433) 32 32 (-14123) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52433x0_2 : Sum (page 52433) 0 64 3433 := join (a:=0) (n:=32) (m:=32) (z:=17556) (w:=(-14123)) p52433x0_1 p52433x1_2
private theorem p52433x2_3 : Sum (page 52433) 64 32 (-18034) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52433x3_4 : Sum (page 52433) 96 7 10492 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52433x2_4 : Sum (page 52433) 64 39 (-7542) := join (a:=64) (n:=32) (m:=7) (z:=(-18034)) (w:=10492) p52433x2_3 p52433x3_4
private theorem p52433x0_4 : Sum (page 52433) 0 103 (-4109) := join (a:=0) (n:=64) (m:=39) (z:=3433) (w:=(-7542)) p52433x0_2 p52433x2_4
private theorem r52433 : Mixed 52433 52434 := rect_one (certify (K:=180) (blocks:=103) (s:=330) (t:=(-4109)) (by decide +kernel) s52433x0_1 p52433x0_4 (by decide +kernel))
private theorem g52433 : Mixed 52434 52441 := from_sparse (skip_interval (n:=7) (w:=0x205202018100a02) (by decide +kernel))
private theorem s52441x0_1 : Sum (candidate 52441) 1 180 339 := checked (by decide +kernel)
private theorem p52441x0_1 : Sum (page 52441) 0 32 17520 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52441x1_2 : Sum (page 52441) 32 32 (-14109) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52441x0_2 : Sum (page 52441) 0 64 3411 := join (a:=0) (n:=32) (m:=32) (z:=17520) (w:=(-14109)) p52441x0_1 p52441x1_2
private theorem p52441x2_3 : Sum (page 52441) 64 32 (-18024) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52441x3_4 : Sum (page 52441) 96 7 10495 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52441x2_4 : Sum (page 52441) 64 39 (-7529) := join (a:=64) (n:=32) (m:=7) (z:=(-18024)) (w:=10495) p52441x2_3 p52441x3_4
private theorem p52441x0_4 : Sum (page 52441) 0 103 (-4118) := join (a:=0) (n:=64) (m:=39) (z:=3411) (w:=(-7529)) p52441x0_2 p52441x2_4
private theorem r52441 : Mixed 52441 52442 := rect_one (certify (K:=180) (blocks:=103) (s:=339) (t:=(-4118)) (by decide +kernel) s52441x0_1 p52441x0_4 (by decide +kernel))
private theorem g52441 : Mixed 52442 52453 := from_sparse (skip_interval (n:=11) (w:=0x100e02018816602028101202) (by decide +kernel))
private theorem s52453x0_1 : Sum (candidate 52453) 1 180 411 := checked (by decide +kernel)
private theorem p52453x0_1 : Sum (page 52453) 0 32 17539 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52453x1_2 : Sum (page 52453) 32 32 (-14142) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52453x0_2 : Sum (page 52453) 0 64 3397 := join (a:=0) (n:=32) (m:=32) (z:=17539) (w:=(-14142)) p52453x0_1 p52453x1_2
private theorem p52453x2_3 : Sum (page 52453) 64 32 (-18066) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52453x3_4 : Sum (page 52453) 96 7 10479 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52453x2_4 : Sum (page 52453) 64 39 (-7587) := join (a:=64) (n:=32) (m:=7) (z:=(-18066)) (w:=10479) p52453x2_3 p52453x3_4
private theorem p52453x0_4 : Sum (page 52453) 0 103 (-4190) := join (a:=0) (n:=64) (m:=39) (z:=3397) (w:=(-7587)) p52453x0_2 p52453x2_4
private theorem r52453 : Mixed 52453 52454 := rect_one (certify (K:=180) (blocks:=103) (s:=411) (t:=(-4190)) (by decide +kernel) s52453x0_1 p52453x0_4 (by decide +kernel))
private theorem g52453 : Mixed 52454 52457 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s52457x0_1 : Sum (candidate 52457) 1 180 365 := checked (by decide +kernel)
private theorem p52457x0_1 : Sum (page 52457) 0 32 17502 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52457x1_2 : Sum (page 52457) 32 32 (-14087) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52457x0_2 : Sum (page 52457) 0 64 3415 := join (a:=0) (n:=32) (m:=32) (z:=17502) (w:=(-14087)) p52457x0_1 p52457x1_2
private theorem p52457x2_3 : Sum (page 52457) 64 32 (-18039) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52457x3_4 : Sum (page 52457) 96 7 10480 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52457x2_4 : Sum (page 52457) 64 39 (-7559) := join (a:=64) (n:=32) (m:=7) (z:=(-18039)) (w:=10480) p52457x2_3 p52457x3_4
private theorem p52457x0_4 : Sum (page 52457) 0 103 (-4144) := join (a:=0) (n:=64) (m:=39) (z:=3415) (w:=(-7559)) p52457x0_2 p52457x2_4
private theorem r52457 : Mixed 52457 52458 := rect_one (certify (K:=180) (blocks:=103) (s:=365) (t:=(-4144)) (by decide +kernel) s52457x0_1 p52457x0_4 (by decide +kernel))
private theorem g52457 : Mixed 52458 52489 := from_sparse (skip_interval (n:=31) (w:=0x209202018103e0205b341202308103202018211202238100602028402e020d8101602) (by decide +kernel))
private theorem s52489x0_1 : Sum (candidate 52489) 1 180 362 := checked (by decide +kernel)
private theorem p52489x0_1 : Sum (page 52489) 0 32 17569 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52489x1_2 : Sum (page 52489) 32 32 (-14161) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52489x0_2 : Sum (page 52489) 0 64 3408 := join (a:=0) (n:=32) (m:=32) (z:=17569) (w:=(-14161)) p52489x0_1 p52489x1_2
private theorem p52489x2_3 : Sum (page 52489) 64 32 (-18017) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52489x3_4 : Sum (page 52489) 96 7 10468 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52489x2_4 : Sum (page 52489) 64 39 (-7549) := join (a:=64) (n:=32) (m:=7) (z:=(-18017)) (w:=10468) p52489x2_3 p52489x3_4
private theorem p52489x0_4 : Sum (page 52489) 0 103 (-4141) := join (a:=0) (n:=64) (m:=39) (z:=3408) (w:=(-7549)) p52489x0_2 p52489x2_4
private theorem r52489 : Mixed 52489 52490 := rect_one (certify (K:=180) (blocks:=103) (s:=362) (t:=(-4141)) (by decide +kernel) s52489x0_1 p52489x0_4 (by decide +kernel))
private theorem g52489 : Mixed 52490 52501 := from_sparse (skip_interval (n:=11) (w:=0x105e02048400a02038100602) (by decide +kernel))
private theorem s52501x0_1 : Sum (candidate 52501) 1 180 392 := checked (by decide +kernel)
private theorem p52501x0_1 : Sum (page 52501) 0 32 17542 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52501x1_2 : Sum (page 52501) 32 32 (-14212) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52501x0_2 : Sum (page 52501) 0 64 3330 := join (a:=0) (n:=32) (m:=32) (z:=17542) (w:=(-14212)) p52501x0_1 p52501x1_2
private theorem p52501x2_3 : Sum (page 52501) 64 32 (-17979) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52501x3_4 : Sum (page 52501) 96 7 10478 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52501x2_4 : Sum (page 52501) 64 39 (-7501) := join (a:=64) (n:=32) (m:=7) (z:=(-17979)) (w:=10478) p52501x2_3 p52501x3_4
private theorem p52501x0_4 : Sum (page 52501) 0 103 (-4171) := join (a:=0) (n:=64) (m:=39) (z:=3330) (w:=(-7501)) p52501x0_2 p52501x2_4
private theorem r52501 : Mixed 52501 52502 := rect_one (certify (K:=180) (blocks:=103) (s:=392) (t:=(-4171)) (by decide +kernel) s52501x0_1 p52501x0_4 (by decide +kernel))
private theorem g52501 : Mixed 52502 52511 := from_sparse (skip_interval (n:=9) (w:=0x2018100e02028200602) (by decide +kernel))
private theorem s52511x0_1 : Sum (candidate 52511) 1 180 379 := checked (by decide +kernel)
private theorem p52511x0_1 : Sum (page 52511) 0 32 17469 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52511x1_2 : Sum (page 52511) 32 32 (-14097) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52511x0_2 : Sum (page 52511) 0 64 3372 := join (a:=0) (n:=32) (m:=32) (z:=17469) (w:=(-14097)) p52511x0_1 p52511x1_2
private theorem p52511x2_3 : Sum (page 52511) 64 32 (-18000) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52511x3_4 : Sum (page 52511) 96 7 10470 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52511x2_4 : Sum (page 52511) 64 39 (-7530) := join (a:=64) (n:=32) (m:=7) (z:=(-18000)) (w:=10470) p52511x2_3 p52511x3_4
private theorem p52511x0_4 : Sum (page 52511) 0 103 (-4158) := join (a:=0) (n:=64) (m:=39) (z:=3372) (w:=(-7530)) p52511x0_2 p52511x2_4
private theorem r52511 : Mixed 52511 52512 := rect_one (certify (K:=180) (blocks:=103) (s:=379) (t:=(-4158)) (by decide +kernel) s52511x0_1 p52511x0_4 (by decide +kernel))
private theorem g52511 : Mixed 52512 52517 := from_sparse (skip_interval (n:=5) (w:=0x40d8082220) (by decide +kernel))
private theorem s52517x0_1 : Sum (candidate 52517) 1 180 448 := checked (by decide +kernel)
private theorem p52517x0_1 : Sum (page 52517) 0 32 17484 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52517x1_2 : Sum (page 52517) 32 32 (-14104) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52517x0_2 : Sum (page 52517) 0 64 3380 := join (a:=0) (n:=32) (m:=32) (z:=17484) (w:=(-14104)) p52517x0_1 p52517x1_2
private theorem p52517x2_3 : Sum (page 52517) 64 32 (-18071) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52517x3_4 : Sum (page 52517) 96 7 10464 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52517x2_4 : Sum (page 52517) 64 39 (-7607) := join (a:=64) (n:=32) (m:=7) (z:=(-18071)) (w:=10464) p52517x2_3 p52517x3_4
private theorem p52517x0_4 : Sum (page 52517) 0 103 (-4227) := join (a:=0) (n:=64) (m:=39) (z:=3380) (w:=(-7607)) p52517x0_2 p52517x2_4
private theorem r52517 : Mixed 52517 52518 := rect_one (certify (K:=180) (blocks:=103) (s:=448) (t:=(-4227)) (by decide +kernel) s52517x0_1 p52517x0_4 (by decide +kernel))
private theorem g52517 : Mixed 52518 52529 := from_sparse (skip_interval (n:=11) (w:=0x4006020c8106a02018203a02) (by decide +kernel))
private theorem s52529x0_1 : Sum (candidate 52529) 1 180 438 := checked (by decide +kernel)
private theorem p52529x0_1 : Sum (page 52529) 0 32 17555 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52529x1_2 : Sum (page 52529) 32 32 (-14159) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52529x0_2 : Sum (page 52529) 0 64 3396 := join (a:=0) (n:=32) (m:=32) (z:=17555) (w:=(-14159)) p52529x0_1 p52529x1_2
private theorem p52529x2_3 : Sum (page 52529) 64 32 (-18066) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52529x3_4 : Sum (page 52529) 96 7 10453 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52529x2_4 : Sum (page 52529) 64 39 (-7613) := join (a:=64) (n:=32) (m:=7) (z:=(-18066)) (w:=10453) p52529x2_3 p52529x3_4
private theorem p52529x0_4 : Sum (page 52529) 0 103 (-4217) := join (a:=0) (n:=64) (m:=39) (z:=3396) (w:=(-7613)) p52529x0_2 p52529x2_4
private theorem r52529 : Mixed 52529 52530 := rect_one (certify (K:=180) (blocks:=103) (s:=438) (t:=(-4217)) (by decide +kernel) s52529x0_1 p52529x0_4 (by decide +kernel))
private theorem g52529 : Mixed 52530 52541 := from_sparse (skip_interval (n:=11) (w:=0x100602358200a02048110602) (by decide +kernel))
private theorem s52541x0_1 : Sum (candidate 52541) 1 180 419 := checked (by decide +kernel)
private theorem p52541x0_1 : Sum (page 52541) 0 32 17474 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52541x1_2 : Sum (page 52541) 32 32 (-14092) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52541x0_2 : Sum (page 52541) 0 64 3382 := join (a:=0) (n:=32) (m:=32) (z:=17474) (w:=(-14092)) p52541x0_1 p52541x1_2
private theorem p52541x2_3 : Sum (page 52541) 64 32 (-18032) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52541x3_4 : Sum (page 52541) 96 7 10452 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52541x2_4 : Sum (page 52541) 64 39 (-7580) := join (a:=64) (n:=32) (m:=7) (z:=(-18032)) (w:=10452) p52541x2_3 p52541x3_4
private theorem p52541x0_4 : Sum (page 52541) 0 103 (-4198) := join (a:=0) (n:=64) (m:=39) (z:=3382) (w:=(-7580)) p52541x0_2 p52541x2_4
private theorem r52541 : Mixed 52541 52542 := rect_one (certify (K:=180) (blocks:=103) (s:=419) (t:=(-4198)) (by decide +kernel) s52541x0_1 p52541x0_4 (by decide +kernel))
private theorem g52541 : Mixed 52542 52543 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s52543x0_1 : Sum (candidate 52543) 1 180 413 := checked (by decide +kernel)
private theorem p52543x0_1 : Sum (page 52543) 0 32 17458 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52543x1_2 : Sum (page 52543) 32 32 (-14080) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52543x0_2 : Sum (page 52543) 0 64 3378 := join (a:=0) (n:=32) (m:=32) (z:=17458) (w:=(-14080)) p52543x0_1 p52543x1_2
private theorem p52543x2_3 : Sum (page 52543) 64 32 (-18017) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52543x3_4 : Sum (page 52543) 96 7 10447 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52543x2_4 : Sum (page 52543) 64 39 (-7570) := join (a:=64) (n:=32) (m:=7) (z:=(-18017)) (w:=10447) p52543x2_3 p52543x3_4
private theorem p52543x0_4 : Sum (page 52543) 0 103 (-4192) := join (a:=0) (n:=64) (m:=39) (z:=3378) (w:=(-7570)) p52543x0_2 p52543x2_4
private theorem r52543 : Mixed 52543 52544 := rect_one (certify (K:=180) (blocks:=103) (s:=413) (t:=(-4192)) (by decide +kernel) s52543x0_1 p52543x0_4 (by decide +kernel))
private theorem g52543 : Mixed 52544 52553 := from_sparse (skip_interval (n:=9) (w:=0x8048080e04058080640) (by decide +kernel))
private theorem s52553x0_1 : Sum (candidate 52553) 1 180 407 := checked (by decide +kernel)
private theorem p52553x0_1 : Sum (page 52553) 0 32 17484 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52553x1_2 : Sum (page 52553) 32 32 (-14098) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52553x0_2 : Sum (page 52553) 0 64 3386 := join (a:=0) (n:=32) (m:=32) (z:=17484) (w:=(-14098)) p52553x0_1 p52553x1_2
private theorem p52553x2_3 : Sum (page 52553) 64 32 (-18023) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52553x3_4 : Sum (page 52553) 96 7 10451 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52553x2_4 : Sum (page 52553) 64 39 (-7572) := join (a:=64) (n:=32) (m:=7) (z:=(-18023)) (w:=10451) p52553x2_3 p52553x3_4
private theorem p52553x0_4 : Sum (page 52553) 0 103 (-4186) := join (a:=0) (n:=64) (m:=39) (z:=3386) (w:=(-7572)) p52553x0_2 p52553x2_4
private theorem r52553 : Mixed 52553 52554 := rect_one (certify (K:=180) (blocks:=103) (s:=407) (t:=(-4186)) (by decide +kernel) s52553x0_1 p52553x0_4 (by decide +kernel))
private theorem g52553 : Mixed 52554 52561 := from_sparse (skip_interval (n:=7) (w:=0x415202018100a02) (by decide +kernel))
private theorem s52561x0_1 : Sum (candidate 52561) 1 180 388 := checked (by decide +kernel)
private theorem p52561x0_1 : Sum (page 52561) 0 32 17489 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52561x1_2 : Sum (page 52561) 32 32 (-14111) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52561x0_2 : Sum (page 52561) 0 64 3378 := join (a:=0) (n:=32) (m:=32) (z:=17489) (w:=(-14111)) p52561x0_1 p52561x1_2
private theorem p52561x2_3 : Sum (page 52561) 64 32 (-18003) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52561x3_4 : Sum (page 52561) 96 7 10458 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52561x2_4 : Sum (page 52561) 64 39 (-7545) := join (a:=64) (n:=32) (m:=7) (z:=(-18003)) (w:=10458) p52561x2_3 p52561x3_4
private theorem p52561x0_4 : Sum (page 52561) 0 103 (-4167) := join (a:=0) (n:=64) (m:=39) (z:=3378) (w:=(-7545)) p52561x0_2 p52561x2_4
private theorem r52561 : Mixed 52561 52562 := rect_one (certify (K:=180) (blocks:=103) (s:=388) (t:=(-4167)) (by decide +kernel) s52561x0_1 p52561x0_4 (by decide +kernel))
private theorem g52561 : Mixed 52562 52567 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s52567x0_1 : Sum (candidate 52567) 1 180 366 := checked (by decide +kernel)
private theorem p52567x0_1 : Sum (page 52567) 0 32 17530 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52567x1_2 : Sum (page 52567) 32 32 (-14097) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52567x0_2 : Sum (page 52567) 0 64 3433 := join (a:=0) (n:=32) (m:=32) (z:=17530) (w:=(-14097)) p52567x0_1 p52567x1_2
private theorem p52567x2_3 : Sum (page 52567) 64 32 (-18025) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52567x3_4 : Sum (page 52567) 96 7 10447 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52567x2_4 : Sum (page 52567) 64 39 (-7578) := join (a:=64) (n:=32) (m:=7) (z:=(-18025)) (w:=10447) p52567x2_3 p52567x3_4
private theorem p52567x0_4 : Sum (page 52567) 0 103 (-4145) := join (a:=0) (n:=64) (m:=39) (z:=3433) (w:=(-7578)) p52567x0_2 p52567x2_4
private theorem r52567 : Mixed 52567 52568 := rect_one (certify (K:=180) (blocks:=103) (s:=366) (t:=(-4145)) (by decide +kernel) s52567x0_1 p52567x0_4 (by decide +kernel))
private theorem g52567 : Mixed 52568 52571 := from_sparse (skip_interval (n:=3) (w:=0x8a208) (by decide +kernel))
private theorem s52571x0_1 : Sum (candidate 52571) 1 180 400 := checked (by decide +kernel)
private theorem p52571x0_1 : Sum (page 52571) 0 32 17562 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52571x1_2 : Sum (page 52571) 32 32 (-14171) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52571x0_2 : Sum (page 52571) 0 64 3391 := join (a:=0) (n:=32) (m:=32) (z:=17562) (w:=(-14171)) p52571x0_1 p52571x1_2
private theorem p52571x2_3 : Sum (page 52571) 64 32 (-18013) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52571x3_4 : Sum (page 52571) 96 7 10443 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52571x2_4 : Sum (page 52571) 64 39 (-7570) := join (a:=64) (n:=32) (m:=7) (z:=(-18013)) (w:=10443) p52571x2_3 p52571x3_4
private theorem p52571x0_4 : Sum (page 52571) 0 103 (-4179) := join (a:=0) (n:=64) (m:=39) (z:=3391) (w:=(-7570)) p52571x0_2 p52571x2_4
private theorem r52571 : Mixed 52571 52572 := rect_one (certify (K:=180) (blocks:=103) (s:=400) (t:=(-4179)) (by decide +kernel) s52571x0_1 p52571x0_4 (by decide +kernel))
private theorem g52571 : Mixed 52572 52579 := from_sparse (skip_interval (n:=7) (w:=0x86220018082604) (by decide +kernel))
private theorem s52579x0_1 : Sum (candidate 52579) 1 180 359 := checked (by decide +kernel)
private theorem p52579x0_1 : Sum (page 52579) 0 32 17578 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52579x1_2 : Sum (page 52579) 32 32 (-14135) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52579x0_2 : Sum (page 52579) 0 64 3443 := join (a:=0) (n:=32) (m:=32) (z:=17578) (w:=(-14135)) p52579x0_1 p52579x1_2
private theorem p52579x2_3 : Sum (page 52579) 64 32 (-18009) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52579x3_4 : Sum (page 52579) 96 7 10428 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52579x2_4 : Sum (page 52579) 64 39 (-7581) := join (a:=64) (n:=32) (m:=7) (z:=(-18009)) (w:=10428) p52579x2_3 p52579x3_4
private theorem p52579x0_4 : Sum (page 52579) 0 103 (-4138) := join (a:=0) (n:=64) (m:=39) (z:=3443) (w:=(-7581)) p52579x0_2 p52579x2_4
private theorem r52579 : Mixed 52579 52580 := rect_one (certify (K:=180) (blocks:=103) (s:=359) (t:=(-4138)) (by decide +kernel) s52579x0_1 p52579x0_4 (by decide +kernel))
private theorem g52579 : Mixed 52580 52583 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s52583x0_1 : Sum (candidate 52583) 1 180 428 := checked (by decide +kernel)
private theorem p52583x0_1 : Sum (page 52583) 0 32 17545 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52583x1_2 : Sum (page 52583) 32 32 (-14155) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52583x0_2 : Sum (page 52583) 0 64 3390 := join (a:=0) (n:=32) (m:=32) (z:=17545) (w:=(-14155)) p52583x0_1 p52583x1_2
private theorem p52583x2_3 : Sum (page 52583) 64 32 (-18021) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52583x3_4 : Sum (page 52583) 96 7 10424 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52583x2_4 : Sum (page 52583) 64 39 (-7597) := join (a:=64) (n:=32) (m:=7) (z:=(-18021)) (w:=10424) p52583x2_3 p52583x3_4
private theorem p52583x0_4 : Sum (page 52583) 0 103 (-4207) := join (a:=0) (n:=64) (m:=39) (z:=3390) (w:=(-7597)) p52583x0_2 p52583x2_4
private theorem r52583 : Mixed 52583 52584 := rect_one (certify (K:=180) (blocks:=103) (s:=428) (t:=(-4207)) (by decide +kernel) s52583x0_1 p52583x0_4 (by decide +kernel))
private theorem g52583 : Mixed 52584 52609 := from_sparse (skip_interval (n:=25) (w:=0x800f8081204148082e08018092a04028080610038085604048080a08) (by decide +kernel))
private theorem s52609x0_1 : Sum (candidate 52609) 1 180 425 := checked (by decide +kernel)
private theorem p52609x0_1 : Sum (page 52609) 0 32 17460 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52609x1_2 : Sum (page 52609) 32 32 (-14083) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52609x0_2 : Sum (page 52609) 0 64 3377 := join (a:=0) (n:=32) (m:=32) (z:=17460) (w:=(-14083)) p52609x0_1 p52609x1_2
private theorem p52609x2_3 : Sum (page 52609) 64 32 (-17996) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52609x3_4 : Sum (page 52609) 96 7 10415 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52609x2_4 : Sum (page 52609) 64 39 (-7581) := join (a:=64) (n:=32) (m:=7) (z:=(-17996)) (w:=10415) p52609x2_3 p52609x3_4
private theorem p52609x0_4 : Sum (page 52609) 0 103 (-4204) := join (a:=0) (n:=64) (m:=39) (z:=3377) (w:=(-7581)) p52609x0_2 p52609x2_4
private theorem r52609 : Mixed 52609 52610 := rect_one (certify (K:=180) (blocks:=103) (s:=425) (t:=(-4204)) (by decide +kernel) s52609x0_1 p52609x0_4 (by decide +kernel))
private theorem g52609 : Mixed 52610 52627 := from_sparse (skip_interval (n:=17) (w:=0x23e8403602328100e02018200a02058100602) (by decide +kernel))
private theorem s52627x0_1 : Sum (candidate 52627) 1 180 431 := checked (by decide +kernel)
private theorem p52627x0_1 : Sum (page 52627) 0 32 17436 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52627x1_2 : Sum (page 52627) 32 32 (-14099) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52627x0_2 : Sum (page 52627) 0 64 3337 := join (a:=0) (n:=32) (m:=32) (z:=17436) (w:=(-14099)) p52627x0_1 p52627x1_2
private theorem p52627x2_3 : Sum (page 52627) 64 32 (-17972) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52627x3_4 : Sum (page 52627) 96 7 10425 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52627x2_4 : Sum (page 52627) 64 39 (-7547) := join (a:=64) (n:=32) (m:=7) (z:=(-17972)) (w:=10425) p52627x2_3 p52627x3_4
private theorem p52627x0_4 : Sum (page 52627) 0 103 (-4210) := join (a:=0) (n:=64) (m:=39) (z:=3337) (w:=(-7547)) p52627x0_2 p52627x2_4
private theorem r52627 : Mixed 52627 52628 := rect_one (certify (K:=180) (blocks:=103) (s:=431) (t:=(-4210)) (by decide +kernel) s52627x0_1 p52627x0_4 (by decide +kernel))
private theorem g52627 : Mixed 52628 52631 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s52631x0_1 : Sum (candidate 52631) 1 180 410 := checked (by decide +kernel)
private theorem p52631x0_1 : Sum (page 52631) 0 32 17444 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52631x1_2 : Sum (page 52631) 32 32 (-14081) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52631x0_2 : Sum (page 52631) 0 64 3363 := join (a:=0) (n:=32) (m:=32) (z:=17444) (w:=(-14081)) p52631x0_1 p52631x1_2
private theorem p52631x2_3 : Sum (page 52631) 64 32 (-17968) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52631x3_4 : Sum (page 52631) 96 7 10416 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52631x2_4 : Sum (page 52631) 64 39 (-7552) := join (a:=64) (n:=32) (m:=7) (z:=(-17968)) (w:=10416) p52631x2_3 p52631x3_4
private theorem p52631x0_4 : Sum (page 52631) 0 103 (-4189) := join (a:=0) (n:=64) (m:=39) (z:=3363) (w:=(-7552)) p52631x0_2 p52631x2_4
private theorem r52631 : Mixed 52631 52632 := rect_one (certify (K:=180) (blocks:=103) (s:=410) (t:=(-4189)) (by decide +kernel) s52631x0_1 p52631x0_4 (by decide +kernel))
private theorem g52631 : Mixed 52632 52639 := from_sparse (skip_interval (n:=7) (w:=0x81a04018080e08) (by decide +kernel))
private theorem s52639x0_1 : Sum (candidate 52639) 1 180 377 := checked (by decide +kernel)
private theorem p52639x0_1 : Sum (page 52639) 0 32 17456 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52639x1_2 : Sum (page 52639) 32 32 (-14063) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52639x0_2 : Sum (page 52639) 0 64 3393 := join (a:=0) (n:=32) (m:=32) (z:=17456) (w:=(-14063)) p52639x0_1 p52639x1_2
private theorem p52639x2_3 : Sum (page 52639) 64 32 (-17962) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52639x3_4 : Sum (page 52639) 96 7 10413 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52639x2_4 : Sum (page 52639) 64 39 (-7549) := join (a:=64) (n:=32) (m:=7) (z:=(-17962)) (w:=10413) p52639x2_3 p52639x3_4
private theorem p52639x0_4 : Sum (page 52639) 0 103 (-4156) := join (a:=0) (n:=64) (m:=39) (z:=3393) (w:=(-7549)) p52639x0_2 p52639x2_4
private theorem r52639 : Mixed 52639 52640 := rect_one (certify (K:=180) (blocks:=103) (s:=377) (t:=(-4156)) (by decide +kernel) s52639x0_1 p52639x0_4 (by decide +kernel))
private theorem g52639 : Mixed 52640 52667 := from_sparse (skip_interval (n:=27) (w:=0x80608068080e04048081610028080604128082208018080a041e8081220) (by decide +kernel))
private theorem s52667x0_1 : Sum (candidate 52667) 1 180 369 := checked (by decide +kernel)
private theorem p52667x0_1 : Sum (page 52667) 0 32 17521 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52667x1_2 : Sum (page 52667) 32 32 (-14066) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52667x0_2 : Sum (page 52667) 0 64 3455 := join (a:=0) (n:=32) (m:=32) (z:=17521) (w:=(-14066)) p52667x0_1 p52667x1_2
private theorem p52667x2_3 : Sum (page 52667) 64 32 (-18014) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52667x3_4 : Sum (page 52667) 96 7 10411 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52667x2_4 : Sum (page 52667) 64 39 (-7603) := join (a:=64) (n:=32) (m:=7) (z:=(-18014)) (w:=10411) p52667x2_3 p52667x3_4
private theorem p52667x0_4 : Sum (page 52667) 0 103 (-4148) := join (a:=0) (n:=64) (m:=39) (z:=3455) (w:=(-7603)) p52667x0_2 p52667x2_4
private theorem r52667 : Mixed 52667 52668 := rect_one (certify (K:=180) (blocks:=103) (s:=369) (t:=(-4148)) (by decide +kernel) s52667x0_1 p52667x0_4 (by decide +kernel))
private theorem g52667 : Mixed 52668 52673 := from_sparse (skip_interval (n:=5) (w:=0x40018083e04) (by decide +kernel))
private theorem s52673x0_1 : Sum (candidate 52673) 1 180 345 := checked (by decide +kernel)
private theorem p52673x0_1 : Sum (page 52673) 0 32 17505 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52673x1_2 : Sum (page 52673) 32 32 (-14093) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52673x0_2 : Sum (page 52673) 0 64 3412 := join (a:=0) (n:=32) (m:=32) (z:=17505) (w:=(-14093)) p52673x0_1 p52673x1_2
private theorem p52673x2_3 : Sum (page 52673) 64 32 (-17959) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52673x3_4 : Sum (page 52673) 96 7 10423 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52673x2_4 : Sum (page 52673) 64 39 (-7536) := join (a:=64) (n:=32) (m:=7) (z:=(-17959)) (w:=10423) p52673x2_3 p52673x3_4
private theorem p52673x0_4 : Sum (page 52673) 0 103 (-4124) := join (a:=0) (n:=64) (m:=39) (z:=3412) (w:=(-7536)) p52673x0_2 p52673x2_4
private theorem r52673 : Mixed 52673 52674 := rect_one (certify (K:=180) (blocks:=103) (s:=345) (t:=(-4124)) (by decide +kernel) s52673x0_1 p52673x0_4 (by decide +kernel))
private theorem g52673 : Mixed 52674 52691 := from_sparse (skip_interval (n:=17) (w:=0x20184026020281006024582016020d8103202) (by decide +kernel))
private theorem s52691x0_1 : Sum (candidate 52691) 1 179 474 := checked (by decide +kernel)
private theorem p52691x0_1 : Sum (page 52691) 0 32 17422 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52691x1_2 : Sum (page 52691) 32 32 (-14139) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52691x0_2 : Sum (page 52691) 0 64 3283 := join (a:=0) (n:=32) (m:=32) (z:=17422) (w:=(-14139)) p52691x0_1 p52691x1_2
private theorem p52691x2_3 : Sum (page 52691) 64 32 (-17953) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52691x3_4 : Sum (page 52691) 96 7 10438 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52691x2_4 : Sum (page 52691) 64 39 (-7515) := join (a:=64) (n:=32) (m:=7) (z:=(-17953)) (w:=10438) p52691x2_3 p52691x3_4
private theorem p52691x0_4 : Sum (page 52691) 0 103 (-4232) := join (a:=0) (n:=64) (m:=39) (z:=3283) (w:=(-7515)) p52691x0_2 p52691x2_4
private theorem r52691 : Mixed 52691 52692 := rect_one (certify (K:=179) (blocks:=103) (s:=474) (t:=(-4232)) (by decide +kernel) s52691x0_1 p52691x0_4 (by decide +kernel))
private theorem g52691 : Mixed 52692 52697 := from_sparse (skip_interval (n:=5) (w:=0x8048082e04) (by decide +kernel))
private theorem s52697x0_1 : Sum (candidate 52697) 1 179 474 := checked (by decide +kernel)
private theorem p52697x0_1 : Sum (page 52697) 0 32 17453 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52697x1_2 : Sum (page 52697) 32 32 (-14168) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52697x0_2 : Sum (page 52697) 0 64 3285 := join (a:=0) (n:=32) (m:=32) (z:=17453) (w:=(-14168)) p52697x0_1 p52697x1_2
private theorem p52697x2_3 : Sum (page 52697) 64 32 (-17960) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52697x3_4 : Sum (page 52697) 96 7 10443 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52697x2_4 : Sum (page 52697) 64 39 (-7517) := join (a:=64) (n:=32) (m:=7) (z:=(-17960)) (w:=10443) p52697x2_3 p52697x3_4
private theorem p52697x0_4 : Sum (page 52697) 0 103 (-4232) := join (a:=0) (n:=64) (m:=39) (z:=3285) (w:=(-7517)) p52697x0_2 p52697x2_4
private theorem r52697 : Mixed 52697 52698 := rect_one (certify (K:=179) (blocks:=103) (s:=474) (t:=(-4232)) (by decide +kernel) s52697x0_1 p52697x0_4 (by decide +kernel))
private theorem g52697 : Mixed 52698 52709 := from_sparse (skip_interval (n:=11) (w:=0x100602028800e02018112e02) (by decide +kernel))
private theorem s52709x0_1 : Sum (candidate 52709) 1 179 419 := checked (by decide +kernel)
private theorem p52709x0_1 : Sum (page 52709) 0 32 17460 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52709x1_2 : Sum (page 52709) 32 32 (-14115) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52709x0_2 : Sum (page 52709) 0 64 3345 := join (a:=0) (n:=32) (m:=32) (z:=17460) (w:=(-14115)) p52709x0_1 p52709x1_2
private theorem p52709x2_3 : Sum (page 52709) 64 32 (-17957) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52709x3_4 : Sum (page 52709) 96 7 10435 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52709x2_4 : Sum (page 52709) 64 39 (-7522) := join (a:=64) (n:=32) (m:=7) (z:=(-17957)) (w:=10435) p52709x2_3 p52709x3_4
private theorem p52709x0_4 : Sum (page 52709) 0 103 (-4177) := join (a:=0) (n:=64) (m:=39) (z:=3345) (w:=(-7522)) p52709x0_2 p52709x2_4
private theorem r52709 : Mixed 52709 52710 := rect_one (certify (K:=179) (blocks:=103) (s:=419) (t:=(-4177)) (by decide +kernel) s52709x0_1 p52709x0_4 (by decide +kernel))
private theorem g52709 : Mixed 52710 52711 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s52711x0_1 : Sum (candidate 52711) 1 179 414 := checked (by decide +kernel)
private theorem p52711x0_1 : Sum (page 52711) 0 32 17442 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52711x1_2 : Sum (page 52711) 32 32 (-14098) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52711x0_2 : Sum (page 52711) 0 64 3344 := join (a:=0) (n:=32) (m:=32) (z:=17442) (w:=(-14098)) p52711x0_1 p52711x1_2
private theorem p52711x2_3 : Sum (page 52711) 64 32 (-17950) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52711x3_4 : Sum (page 52711) 96 7 10434 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52711x2_4 : Sum (page 52711) 64 39 (-7516) := join (a:=64) (n:=32) (m:=7) (z:=(-17950)) (w:=10434) p52711x2_3 p52711x3_4
private theorem p52711x0_4 : Sum (page 52711) 0 103 (-4172) := join (a:=0) (n:=64) (m:=39) (z:=3344) (w:=(-7516)) p52711x0_2 p52711x2_4
private theorem r52711 : Mixed 52711 52712 := rect_one (certify (K:=179) (blocks:=103) (s:=414) (t:=(-4172)) (by decide +kernel) s52711x0_1 p52711x0_4 (by decide +kernel))
private theorem g52711 : Mixed 52712 52721 := from_sparse (skip_interval (n:=9) (w:=0x10018080e04028081208) (by decide +kernel))
private theorem s52721x0_1 : Sum (candidate 52721) 1 179 347 := checked (by decide +kernel)
private theorem p52721x0_1 : Sum (page 52721) 0 32 17427 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52721x1_2 : Sum (page 52721) 32 32 (-14057) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52721x0_2 : Sum (page 52721) 0 64 3370 := join (a:=0) (n:=32) (m:=32) (z:=17427) (w:=(-14057)) p52721x0_1 p52721x1_2
private theorem p52721x2_3 : Sum (page 52721) 64 32 (-17918) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52721x3_4 : Sum (page 52721) 96 7 10443 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52721x2_4 : Sum (page 52721) 64 39 (-7475) := join (a:=64) (n:=32) (m:=7) (z:=(-17918)) (w:=10443) p52721x2_3 p52721x3_4
private theorem p52721x0_4 : Sum (page 52721) 0 103 (-4105) := join (a:=0) (n:=64) (m:=39) (z:=3370) (w:=(-7475)) p52721x0_2 p52721x2_4
private theorem r52721 : Mixed 52721 52722 := rect_one (certify (K:=179) (blocks:=103) (s:=347) (t:=(-4105)) (by decide +kernel) s52721x0_1 p52721x0_4 (by decide +kernel))
private theorem g52721 : Mixed 52722 52727 := from_sparse (skip_interval (n:=5) (w:=0x2018101602) (by decide +kernel))
private theorem s52727x0_1 : Sum (candidate 52727) 1 179 352 := checked (by decide +kernel)
private theorem p52727x0_1 : Sum (page 52727) 0 32 17481 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52727x1_2 : Sum (page 52727) 32 32 (-14058) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52727x0_2 : Sum (page 52727) 0 64 3423 := join (a:=0) (n:=32) (m:=32) (z:=17481) (w:=(-14058)) p52727x0_1 p52727x1_2
private theorem p52727x2_3 : Sum (page 52727) 64 32 (-17959) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52727x3_4 : Sum (page 52727) 96 7 10426 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52727x2_4 : Sum (page 52727) 64 39 (-7533) := join (a:=64) (n:=32) (m:=7) (z:=(-17959)) (w:=10426) p52727x2_3 p52727x3_4
private theorem p52727x0_4 : Sum (page 52727) 0 103 (-4110) := join (a:=0) (n:=64) (m:=39) (z:=3423) (w:=(-7533)) p52727x0_2 p52727x2_4
private theorem r52727 : Mixed 52727 52728 := rect_one (certify (K:=179) (blocks:=103) (s:=352) (t:=(-4110)) (by decide +kernel) s52727x0_1 p52727x0_4 (by decide +kernel))
private theorem g52727 : Mixed 52728 52733 := from_sparse (skip_interval (n:=5) (w:=0x46c8088608) (by decide +kernel))
private theorem s52733x0_1 : Sum (candidate 52733) 1 179 336 := checked (by decide +kernel)
private theorem p52733x0_1 : Sum (page 52733) 0 32 17512 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52733x1_2 : Sum (page 52733) 32 32 (-14082) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52733x0_2 : Sum (page 52733) 0 64 3430 := join (a:=0) (n:=32) (m:=32) (z:=17512) (w:=(-14082)) p52733x0_1 p52733x1_2
private theorem p52733x2_3 : Sum (page 52733) 64 32 (-17945) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52733x3_4 : Sum (page 52733) 96 7 10421 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52733x2_4 : Sum (page 52733) 64 39 (-7524) := join (a:=64) (n:=32) (m:=7) (z:=(-17945)) (w:=10421) p52733x2_3 p52733x3_4
private theorem p52733x0_4 : Sum (page 52733) 0 103 (-4094) := join (a:=0) (n:=64) (m:=39) (z:=3430) (w:=(-7524)) p52733x0_2 p52733x2_4
private theorem r52733 : Mixed 52733 52734 := rect_one (certify (K:=179) (blocks:=103) (s:=336) (t:=(-4094)) (by decide +kernel) s52733x0_1 p52733x0_4 (by decide +kernel))
private theorem g52733 : Mixed 52734 52747 := from_sparse (skip_interval (n:=13) (w:=0x2028200602068102e020199c0a02) (by decide +kernel))
private theorem s52747x0_1 : Sum (candidate 52747) 1 179 327 := checked (by decide +kernel)
private theorem p52747x0_1 : Sum (page 52747) 0 32 17468 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52747x1_2 : Sum (page 52747) 32 32 (-14022) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52747x0_2 : Sum (page 52747) 0 64 3446 := join (a:=0) (n:=32) (m:=32) (z:=17468) (w:=(-14022)) p52747x0_1 p52747x1_2
private theorem p52747x2_3 : Sum (page 52747) 64 32 (-17942) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52747x3_4 : Sum (page 52747) 96 7 10411 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52747x2_4 : Sum (page 52747) 64 39 (-7531) := join (a:=64) (n:=32) (m:=7) (z:=(-17942)) (w:=10411) p52747x2_3 p52747x3_4
private theorem p52747x0_4 : Sum (page 52747) 0 103 (-4085) := join (a:=0) (n:=64) (m:=39) (z:=3446) (w:=(-7531)) p52747x0_2 p52747x2_4
private theorem r52747 : Mixed 52747 52748 := rect_one (certify (K:=179) (blocks:=103) (s:=327) (t:=(-4085)) (by decide +kernel) s52747x0_1 p52747x0_4 (by decide +kernel))
private theorem g52747 : Mixed 52748 52757 := from_sparse (skip_interval (n:=9) (w:=0x4018088e10088081204) (by decide +kernel))
private theorem h0_1 : Mixed 52223 52224 := r52223
private theorem h1_2 : Mixed 52224 52237 := g52223
private theorem h2_3 : Mixed 52237 52238 := r52237
private theorem h1_3 : Mixed 52224 52238 := mixed_join (b:=52237) h1_2 h2_3
private theorem h0_3 : Mixed 52223 52238 := mixed_join (b:=52224) h0_1 h1_3
private theorem h3_4 : Mixed 52238 52249 := g52237
private theorem h4_5 : Mixed 52249 52250 := r52249
private theorem h5_6 : Mixed 52250 52253 := g52249
private theorem h4_6 : Mixed 52249 52253 := mixed_join (b:=52250) h4_5 h5_6
private theorem h3_6 : Mixed 52238 52253 := mixed_join (b:=52249) h3_4 h4_6
private theorem h0_6 : Mixed 52223 52253 := mixed_join (b:=52238) h0_3 h3_6
private theorem h6_7 : Mixed 52253 52254 := r52253
private theorem h7_8 : Mixed 52254 52259 := g52253
private theorem h8_9 : Mixed 52259 52260 := r52259
private theorem h7_9 : Mixed 52254 52260 := mixed_join (b:=52259) h7_8 h8_9
private theorem h6_9 : Mixed 52253 52260 := mixed_join (b:=52254) h6_7 h7_9
private theorem h9_10 : Mixed 52260 52267 := g52259
private theorem h10_11 : Mixed 52267 52268 := r52267
private theorem h11_12 : Mixed 52268 52289 := g52267
private theorem h10_12 : Mixed 52267 52289 := mixed_join (b:=52268) h10_11 h11_12
private theorem h9_12 : Mixed 52260 52289 := mixed_join (b:=52267) h9_10 h10_12
private theorem h6_12 : Mixed 52253 52289 := mixed_join (b:=52260) h6_9 h9_12
private theorem h0_12 : Mixed 52223 52289 := mixed_join (b:=52253) h0_6 h6_12
private theorem h12_13 : Mixed 52289 52290 := r52289
private theorem h13_14 : Mixed 52290 52291 := g52289
private theorem h14_15 : Mixed 52291 52292 := r52291
private theorem h13_15 : Mixed 52290 52292 := mixed_join (b:=52291) h13_14 h14_15
private theorem h12_15 : Mixed 52289 52292 := mixed_join (b:=52290) h12_13 h13_15
private theorem h15_16 : Mixed 52292 52301 := g52291
private theorem h16_17 : Mixed 52301 52302 := r52301
private theorem h17_18 : Mixed 52302 52313 := g52301
private theorem h16_18 : Mixed 52301 52313 := mixed_join (b:=52302) h16_17 h17_18
private theorem h15_18 : Mixed 52292 52313 := mixed_join (b:=52301) h15_16 h16_18
private theorem h12_18 : Mixed 52289 52313 := mixed_join (b:=52292) h12_15 h15_18
private theorem h18_19 : Mixed 52313 52314 := r52313
private theorem h19_20 : Mixed 52314 52321 := g52313
private theorem h20_21 : Mixed 52321 52322 := r52321
private theorem h19_21 : Mixed 52314 52322 := mixed_join (b:=52321) h19_20 h20_21
private theorem h18_21 : Mixed 52313 52322 := mixed_join (b:=52314) h18_19 h19_21
private theorem h21_22 : Mixed 52322 52361 := g52321
private theorem h22_23 : Mixed 52361 52362 := r52361
private theorem h23_24 : Mixed 52362 52363 := g52361
private theorem h22_24 : Mixed 52361 52363 := mixed_join (b:=52362) h22_23 h23_24
private theorem h21_24 : Mixed 52322 52363 := mixed_join (b:=52361) h21_22 h22_24
private theorem h18_24 : Mixed 52313 52363 := mixed_join (b:=52322) h18_21 h21_24
private theorem h12_24 : Mixed 52289 52363 := mixed_join (b:=52313) h12_18 h18_24
private theorem h0_24 : Mixed 52223 52363 := mixed_join (b:=52289) h0_12 h12_24
private theorem h24_25 : Mixed 52363 52364 := r52363
private theorem h25_26 : Mixed 52364 52369 := g52363
private theorem h26_27 : Mixed 52369 52370 := r52369
private theorem h25_27 : Mixed 52364 52370 := mixed_join (b:=52369) h25_26 h26_27
private theorem h24_27 : Mixed 52363 52370 := mixed_join (b:=52364) h24_25 h25_27
private theorem h27_28 : Mixed 52370 52379 := g52369
private theorem h28_29 : Mixed 52379 52380 := r52379
private theorem h29_30 : Mixed 52380 52387 := g52379
private theorem h28_30 : Mixed 52379 52387 := mixed_join (b:=52380) h28_29 h29_30
private theorem h27_30 : Mixed 52370 52387 := mixed_join (b:=52379) h27_28 h28_30
private theorem h24_30 : Mixed 52363 52387 := mixed_join (b:=52370) h24_27 h27_30
private theorem h30_31 : Mixed 52387 52388 := r52387
private theorem h31_32 : Mixed 52388 52391 := g52387
private theorem h32_33 : Mixed 52391 52392 := r52391
private theorem h31_33 : Mixed 52388 52392 := mixed_join (b:=52391) h31_32 h32_33
private theorem h30_33 : Mixed 52387 52392 := mixed_join (b:=52388) h30_31 h31_33
private theorem h33_34 : Mixed 52392 52433 := g52391
private theorem h34_35 : Mixed 52433 52434 := r52433
private theorem h35_36 : Mixed 52434 52441 := g52433
private theorem h34_36 : Mixed 52433 52441 := mixed_join (b:=52434) h34_35 h35_36
private theorem h33_36 : Mixed 52392 52441 := mixed_join (b:=52433) h33_34 h34_36
private theorem h30_36 : Mixed 52387 52441 := mixed_join (b:=52392) h30_33 h33_36
private theorem h24_36 : Mixed 52363 52441 := mixed_join (b:=52387) h24_30 h30_36
private theorem h36_37 : Mixed 52441 52442 := r52441
private theorem h37_38 : Mixed 52442 52453 := g52441
private theorem h38_39 : Mixed 52453 52454 := r52453
private theorem h37_39 : Mixed 52442 52454 := mixed_join (b:=52453) h37_38 h38_39
private theorem h36_39 : Mixed 52441 52454 := mixed_join (b:=52442) h36_37 h37_39
private theorem h39_40 : Mixed 52454 52457 := g52453
private theorem h40_41 : Mixed 52457 52458 := r52457
private theorem h41_42 : Mixed 52458 52489 := g52457
private theorem h40_42 : Mixed 52457 52489 := mixed_join (b:=52458) h40_41 h41_42
private theorem h39_42 : Mixed 52454 52489 := mixed_join (b:=52457) h39_40 h40_42
private theorem h36_42 : Mixed 52441 52489 := mixed_join (b:=52454) h36_39 h39_42
private theorem h42_43 : Mixed 52489 52490 := r52489
private theorem h43_44 : Mixed 52490 52501 := g52489
private theorem h44_45 : Mixed 52501 52502 := r52501
private theorem h43_45 : Mixed 52490 52502 := mixed_join (b:=52501) h43_44 h44_45
private theorem h42_45 : Mixed 52489 52502 := mixed_join (b:=52490) h42_43 h43_45
private theorem h45_46 : Mixed 52502 52511 := g52501
private theorem h46_47 : Mixed 52511 52512 := r52511
private theorem h47_48 : Mixed 52512 52517 := g52511
private theorem h46_48 : Mixed 52511 52517 := mixed_join (b:=52512) h46_47 h47_48
private theorem h45_48 : Mixed 52502 52517 := mixed_join (b:=52511) h45_46 h46_48
private theorem h42_48 : Mixed 52489 52517 := mixed_join (b:=52502) h42_45 h45_48
private theorem h36_48 : Mixed 52441 52517 := mixed_join (b:=52489) h36_42 h42_48
private theorem h24_48 : Mixed 52363 52517 := mixed_join (b:=52441) h24_36 h36_48
private theorem h0_48 : Mixed 52223 52517 := mixed_join (b:=52363) h0_24 h24_48
private theorem h48_49 : Mixed 52517 52518 := r52517
private theorem h49_50 : Mixed 52518 52529 := g52517
private theorem h50_51 : Mixed 52529 52530 := r52529
private theorem h49_51 : Mixed 52518 52530 := mixed_join (b:=52529) h49_50 h50_51
private theorem h48_51 : Mixed 52517 52530 := mixed_join (b:=52518) h48_49 h49_51
private theorem h51_52 : Mixed 52530 52541 := g52529
private theorem h52_53 : Mixed 52541 52542 := r52541
private theorem h53_54 : Mixed 52542 52543 := g52541
private theorem h52_54 : Mixed 52541 52543 := mixed_join (b:=52542) h52_53 h53_54
private theorem h51_54 : Mixed 52530 52543 := mixed_join (b:=52541) h51_52 h52_54
private theorem h48_54 : Mixed 52517 52543 := mixed_join (b:=52530) h48_51 h51_54
private theorem h54_55 : Mixed 52543 52544 := r52543
private theorem h55_56 : Mixed 52544 52553 := g52543
private theorem h56_57 : Mixed 52553 52554 := r52553
private theorem h55_57 : Mixed 52544 52554 := mixed_join (b:=52553) h55_56 h56_57
private theorem h54_57 : Mixed 52543 52554 := mixed_join (b:=52544) h54_55 h55_57
private theorem h57_58 : Mixed 52554 52561 := g52553
private theorem h58_59 : Mixed 52561 52562 := r52561
private theorem h59_60 : Mixed 52562 52567 := g52561
private theorem h58_60 : Mixed 52561 52567 := mixed_join (b:=52562) h58_59 h59_60
private theorem h57_60 : Mixed 52554 52567 := mixed_join (b:=52561) h57_58 h58_60
private theorem h54_60 : Mixed 52543 52567 := mixed_join (b:=52554) h54_57 h57_60
private theorem h48_60 : Mixed 52517 52567 := mixed_join (b:=52543) h48_54 h54_60
private theorem h60_61 : Mixed 52567 52568 := r52567
private theorem h61_62 : Mixed 52568 52571 := g52567
private theorem h62_63 : Mixed 52571 52572 := r52571
private theorem h61_63 : Mixed 52568 52572 := mixed_join (b:=52571) h61_62 h62_63
private theorem h60_63 : Mixed 52567 52572 := mixed_join (b:=52568) h60_61 h61_63
private theorem h63_64 : Mixed 52572 52579 := g52571
private theorem h64_65 : Mixed 52579 52580 := r52579
private theorem h65_66 : Mixed 52580 52583 := g52579
private theorem h64_66 : Mixed 52579 52583 := mixed_join (b:=52580) h64_65 h65_66
private theorem h63_66 : Mixed 52572 52583 := mixed_join (b:=52579) h63_64 h64_66
private theorem h60_66 : Mixed 52567 52583 := mixed_join (b:=52572) h60_63 h63_66
private theorem h66_67 : Mixed 52583 52584 := r52583
private theorem h67_68 : Mixed 52584 52609 := g52583
private theorem h68_69 : Mixed 52609 52610 := r52609
private theorem h67_69 : Mixed 52584 52610 := mixed_join (b:=52609) h67_68 h68_69
private theorem h66_69 : Mixed 52583 52610 := mixed_join (b:=52584) h66_67 h67_69
private theorem h69_70 : Mixed 52610 52627 := g52609
private theorem h70_71 : Mixed 52627 52628 := r52627
private theorem h71_72 : Mixed 52628 52631 := g52627
private theorem h70_72 : Mixed 52627 52631 := mixed_join (b:=52628) h70_71 h71_72
private theorem h69_72 : Mixed 52610 52631 := mixed_join (b:=52627) h69_70 h70_72
private theorem h66_72 : Mixed 52583 52631 := mixed_join (b:=52610) h66_69 h69_72
private theorem h60_72 : Mixed 52567 52631 := mixed_join (b:=52583) h60_66 h66_72
private theorem h48_72 : Mixed 52517 52631 := mixed_join (b:=52567) h48_60 h60_72
private theorem h72_73 : Mixed 52631 52632 := r52631
private theorem h73_74 : Mixed 52632 52639 := g52631
private theorem h74_75 : Mixed 52639 52640 := r52639
private theorem h73_75 : Mixed 52632 52640 := mixed_join (b:=52639) h73_74 h74_75
private theorem h72_75 : Mixed 52631 52640 := mixed_join (b:=52632) h72_73 h73_75
private theorem h75_76 : Mixed 52640 52667 := g52639
private theorem h76_77 : Mixed 52667 52668 := r52667
private theorem h77_78 : Mixed 52668 52673 := g52667
private theorem h76_78 : Mixed 52667 52673 := mixed_join (b:=52668) h76_77 h77_78
private theorem h75_78 : Mixed 52640 52673 := mixed_join (b:=52667) h75_76 h76_78
private theorem h72_78 : Mixed 52631 52673 := mixed_join (b:=52640) h72_75 h75_78
private theorem h78_79 : Mixed 52673 52674 := r52673
private theorem h79_80 : Mixed 52674 52691 := g52673
private theorem h80_81 : Mixed 52691 52692 := r52691
private theorem h79_81 : Mixed 52674 52692 := mixed_join (b:=52691) h79_80 h80_81
private theorem h78_81 : Mixed 52673 52692 := mixed_join (b:=52674) h78_79 h79_81
private theorem h81_82 : Mixed 52692 52697 := g52691
private theorem h82_83 : Mixed 52697 52698 := r52697
private theorem h83_84 : Mixed 52698 52709 := g52697
private theorem h82_84 : Mixed 52697 52709 := mixed_join (b:=52698) h82_83 h83_84
private theorem h81_84 : Mixed 52692 52709 := mixed_join (b:=52697) h81_82 h82_84
private theorem h78_84 : Mixed 52673 52709 := mixed_join (b:=52692) h78_81 h81_84
private theorem h72_84 : Mixed 52631 52709 := mixed_join (b:=52673) h72_78 h78_84
private theorem h84_85 : Mixed 52709 52710 := r52709
private theorem h85_86 : Mixed 52710 52711 := g52709
private theorem h86_87 : Mixed 52711 52712 := r52711
private theorem h85_87 : Mixed 52710 52712 := mixed_join (b:=52711) h85_86 h86_87
private theorem h84_87 : Mixed 52709 52712 := mixed_join (b:=52710) h84_85 h85_87
private theorem h87_88 : Mixed 52712 52721 := g52711
private theorem h88_89 : Mixed 52721 52722 := r52721
private theorem h89_90 : Mixed 52722 52727 := g52721
private theorem h88_90 : Mixed 52721 52727 := mixed_join (b:=52722) h88_89 h89_90
private theorem h87_90 : Mixed 52712 52727 := mixed_join (b:=52721) h87_88 h88_90
private theorem h84_90 : Mixed 52709 52727 := mixed_join (b:=52712) h84_87 h87_90
private theorem h90_91 : Mixed 52727 52728 := r52727
private theorem h91_92 : Mixed 52728 52733 := g52727
private theorem h92_93 : Mixed 52733 52734 := r52733
private theorem h91_93 : Mixed 52728 52734 := mixed_join (b:=52733) h91_92 h92_93
private theorem h90_93 : Mixed 52727 52734 := mixed_join (b:=52728) h90_91 h91_93
private theorem h93_94 : Mixed 52734 52747 := g52733
private theorem h94_95 : Mixed 52747 52748 := r52747
private theorem h95_96 : Mixed 52748 52757 := g52747
private theorem h94_96 : Mixed 52747 52757 := mixed_join (b:=52748) h94_95 h95_96
private theorem h93_96 : Mixed 52734 52757 := mixed_join (b:=52747) h93_94 h94_96
private theorem h90_96 : Mixed 52727 52757 := mixed_join (b:=52734) h90_93 h93_96
private theorem h84_96 : Mixed 52709 52757 := mixed_join (b:=52727) h84_90 h90_96
private theorem h72_96 : Mixed 52631 52757 := mixed_join (b:=52709) h72_84 h84_96
private theorem h48_96 : Mixed 52517 52757 := mixed_join (b:=52631) h48_72 h72_96
private theorem h0_96 : Mixed 52223 52757 := mixed_join (b:=52517) h0_48 h48_96
public theorem rows : Mixed 52223 52757 := h0_96
end ButheNumeric.Rect.RectGroup113
